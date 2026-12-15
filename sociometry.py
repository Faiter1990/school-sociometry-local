# -*- coding: utf-8 -*-
import base64, csv, html, io, json, os, secrets, socket, sqlite3, threading, hashlib, hmac, time, shutil, re, zipfile, tempfile
from email.parser import BytesParser
from email.policy import default as email_policy
from contextlib import contextmanager, closing
from datetime import datetime
from http.server import BaseHTTPRequestHandler, HTTPServer
from urllib.parse import parse_qs, urlparse, quote

HOST = "0.0.0.0"
PORT = int(os.environ.get("PORT", os.environ.get("SOCIOMETRY_PORT", "8000")))
DATA_DIR = os.path.abspath(os.environ.get("SOCIOMETRY_DATA_DIR", "."))
SESSION_SECRET = os.environ.get("SOCIOMETRY_SESSION_SECRET") or secrets.token_hex(32)
COOKIE_SECURE = os.environ.get("SOCIOMETRY_COOKIE_SECURE", "").casefold() in ("1", "true", "yes")
ADMIN_DB = "admin.sqlite3"
DATA_FILE = "responses.sqlite3"
STUDENTS_FILE = "students.json"
DEFAULT_STUDENTS = [
    "Афонин Юрий", "Ахмедов Платон", "Баранова Софья", "Биркина Ксения",
    "Герасимов Родион", "Гиёсов Алиджон", "Дудкина Таисия", "Егорушкина Мария",
    "Елизарова Елизавета", "Епифанова София", "Еремеева Ульяна", "Иванова Вероника",
    "Корнилов Степан", "Кузнецова София", "Лакаева Валентина", "Лакаева Яна",
    "Маноли Даниил", "Насридинов Юнус", "Никитин Артём", "Полудкин Егор",
    "Саримова Елизавета", "Тохирова Нозия", "Федотов Василий", "Филимонов Кирилл",
    "Филиппова Василиса", "Цисар Никита", "Шатрук Алиса", "Яковлева Елизавета"
]
DEFAULT_QUESTIONS = ["С кем бы ты хотел(а) сидеть за партой?", "Кого бы ты пригласил(а) на День рождения?", "Кого бы ты взял(а) в поход (на экскурсию)?"]
QUESTIONS_FILE = "questions.json"
CHOICE_SEPARATOR = " | "
CHOICES_PER_QUESTION = 3
DEFAULT_CHOICES_PER_QUESTION = 3
MAX_UPLOAD_BYTES = 128 * 1024 * 1024
TEMP_PASSWORD_WORDS = ("пельмень","карапуз","бегемот","чебурек","крокодил","хомяк","каракатица","лопоух","пузырёк","кренделёк","шлёпок","пингвин","космонавт","бурундук","плюшкин","кочерыжка","мармелад","кулебяка","барабулька","попугай","чудик","носорог","кабачок","вермишель","пузанчик","кексик","бобрёнок","сарделька","лягушонок","батончик","фунтик","кашаед","жирафик","тыквёнок","крендель","плюшевик","кочерыжкин","мумитроль","блинчик","хрумзик")
QUESTION_MODES = []
QUESTION_OPTIONS = []
QUESTION_COUNTS = []
LOCK = threading.RLock()

def load_questions():
    if not os.path.exists(QUESTIONS_FILE):
        with open(QUESTIONS_FILE,"w",encoding="utf-8") as f:json.dump(DEFAULT_QUESTIONS,f,ensure_ascii=False,indent=2)
    try:
        with open(QUESTIONS_FILE,encoding="utf-8") as f: data=json.load(f)
        if not isinstance(data,list) or not data or any(not isinstance(x,str) or not x.strip() for x in data):
            raise ValueError("questions.json должен содержать непустой список вопросов")
        cleaned=[x.strip() for x in data]
        if len(cleaned)!=len(set(cleaned)):raise ValueError("Формулировки вопросов должны быть уникальными")
        return cleaned
    except (OSError,json.JSONDecodeError,ValueError) as exc:
        raise RuntimeError(f"Не удалось прочитать {QUESTIONS_FILE}: {exc}") from exc

QUESTIONS=load_questions()

def local_ip():
    sock=socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
    try:
        sock.connect(("192.0.2.1",80)); return sock.getsockname()[0]
    except OSError: return "127.0.0.1"
    finally: sock.close()

def load_students():
    """Список класса хранится отдельно в students.json и легко редактируется."""
    if not os.path.exists(STUDENTS_FILE):
        with open(STUDENTS_FILE, "w", encoding="utf-8") as f:
            json.dump(DEFAULT_STUDENTS, f, ensure_ascii=False, indent=2)
    try:
        with open(STUDENTS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, list) or any(not isinstance(x, str) or not x.strip() for x in data):
            raise ValueError("students.json должен содержать список ФИО")
        cleaned = [x.strip() for x in data]
        normalized=[" ".join(name.split()).casefold() for name in cleaned]
        if len(normalized) != len(set(normalized)):
            raise ValueError("В students.json есть повторяющиеся ФИО")
        return cleaned
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        raise RuntimeError(f"Не удалось прочитать {STUDENTS_FILE}: {exc}") from exc

STUDENTS = load_students()
CLASSES_FILE = "classes.json"
ACTIVE_CLASS = "7В"
POLLS_FILE = "polls.json"
ACTIVE_POLL_FILE = "active_poll.json"
ACTIVE_POLL_ID = "main"
ACTIVE_POLL = {"id":"main","name":"Первый опрос","class":"7В","questions":list(QUESTIONS)}

def load_classes():
    if not os.path.exists(CLASSES_FILE):
        with open(CLASSES_FILE, "w", encoding="utf-8") as f:
            json.dump(["7В"], f, ensure_ascii=False, indent=2)
    with open(CLASSES_FILE, encoding="utf-8") as f:
        classes = json.load(f)
    if not isinstance(classes, list) or not classes or any(not isinstance(x, str) or not x.strip() for x in classes):
        raise RuntimeError("classes.json должен содержать список названий классов")
    return list(dict.fromkeys(x.strip() for x in classes))

def choose_class(name):
    """Activate a class. Each class keeps its own roster and response database."""
    global ACTIVE_CLASS, STUDENTS, DATA_FILE, STUDENTS_FILE
    if name not in load_classes():
        raise ValueError("Класс не найден")
    ACTIVE_CLASS = name
    safe = hashlib.sha256(name.encode("utf-8")).hexdigest()[:16]
    DATA_FILE = poll_db_path(ACTIVE_POLL_ID,name)
    STUDENTS_FILE = f"students_{safe}.json"
    if not os.path.exists(STUDENTS_FILE) and name == "7В" and os.path.exists("students.json"):
        shutil.copy2("students.json", STUDENTS_FILE)
    if not os.path.exists(DATA_FILE) and name == "7В" and ACTIVE_POLL_ID=="main":
        previous=f"responses_{safe}.sqlite3"
        if os.path.exists(previous):shutil.copy2(previous,DATA_FILE)
        elif os.path.exists("responses.sqlite3"):shutil.copy2("responses.sqlite3",DATA_FILE)
    STUDENTS = load_students()
    ensure_db()

def save_classes(classes):
    with open(CLASSES_FILE, "w", encoding="utf-8") as f:
        json.dump(classes, f, ensure_ascii=False, indent=2)

def load_polls():
    if not os.path.exists(POLLS_FILE):
        with open(POLLS_FILE,"w",encoding="utf-8") as f:
            json.dump([{"id":"main","name":"Первый опрос","class":"7В","questions":list(QUESTIONS)}],f,ensure_ascii=False,indent=2)
    with open(POLLS_FILE,encoding="utf-8") as f:polls=json.load(f)
    if not isinstance(polls,list) or not polls:raise RuntimeError("polls.json должен содержать список опросов")
    ids=set()
    for poll in polls:
        if not isinstance(poll,dict) or not all(isinstance(poll.get(k),str) and poll[k].strip() for k in ("id","name","class")) or not isinstance(poll.get("questions"),list) or not poll["questions"]:
            raise RuntimeError("Некорректная запись в polls.json")
        if poll["id"] in ids:raise RuntimeError("В polls.json повторяются ID опросов")
        choices=poll.setdefault("choices_per_question",DEFAULT_CHOICES_PER_QUESTION)
        if not isinstance(choices,int) or isinstance(choices,bool) or not 1<=choices<=10:
            raise RuntimeError("choices_per_question должен быть целым числом от 1 до 10")
        n=len(poll["questions"])
        poll.setdefault("question_modes",["students"]*n)
        poll.setdefault("question_options",[[] for _ in range(n)])
        poll.setdefault("question_counts",[choices]*n)
        if len(poll["question_modes"])!=n or len(poll["question_options"])!=n or len(poll["question_counts"])!=n:
            raise RuntimeError("Настройки вариантов ответов не соответствуют числу вопросов")
        if any(mode not in ("students","custom") for mode in poll["question_modes"]):raise RuntimeError("Неизвестный тип вариантов ответа")
        if any(not isinstance(count,int) or isinstance(count,bool) or not 1<=count<=10 for count in poll["question_counts"]):raise RuntimeError("Число выбираемых вариантов должно быть от 1 до 10")
        ids.add(poll["id"])
    return polls

def save_polls(polls):
    with open(POLLS_FILE,"w",encoding="utf-8") as f:json.dump(polls,f,ensure_ascii=False,indent=2)

def poll_db_path(poll_id,class_name):
    key=hashlib.sha256(f"{poll_id}:{class_name}".encode("utf-8")).hexdigest()[:16]
    return f"poll_responses_{key}.sqlite3"

def load_active_poll():
    polls=load_polls()
    try:
        with open(ACTIVE_POLL_FILE,encoding="utf-8") as f:active_id=json.load(f).get("id")
    except (OSError,json.JSONDecodeError,AttributeError):active_id=None
    active=next((poll for poll in polls if poll["id"]==active_id),polls[0])
    with open(ACTIVE_POLL_FILE,"w",encoding="utf-8") as f:json.dump({"id":active["id"]},f)
    return active

def activate_poll(poll_id,persist=True):
    global ACTIVE_POLL_ID,ACTIVE_POLL,ACTIVE_CLASS,CHOICES_PER_QUESTION,QUESTION_MODES,QUESTION_OPTIONS,QUESTION_COUNTS
    polls=load_polls();poll=next((item for item in polls if item["id"]==poll_id),None)
    if not poll:raise ValueError("Опрос не найден")
    ACTIVE_POLL_ID=poll["id"];ACTIVE_POLL=poll;ACTIVE_CLASS=poll["class"]
    CHOICES_PER_QUESTION=poll.get("choices_per_question",DEFAULT_CHOICES_PER_QUESTION)
    QUESTIONS[:]=[q.strip() for q in poll["questions"]]
    QUESTION_MODES=list(poll.get("question_modes",["students"]*len(QUESTIONS)))
    QUESTION_OPTIONS=[list(x) for x in poll.get("question_options",[[] for _ in QUESTIONS])]
    QUESTION_COUNTS=list(poll.get("question_counts",[CHOICES_PER_QUESTION for _ in QUESTIONS]))
    if persist:
        with open(ACTIVE_POLL_FILE,"w",encoding="utf-8") as f:json.dump({"id":ACTIVE_POLL_ID},f)
    choose_class(ACTIVE_CLASS)

def get_poll(poll_id):return next((poll for poll in load_polls() if poll["id"]==poll_id),None)

def normalized_name(name):return " ".join(name.split()).casefold()

def find_student(name):
    key=normalized_name(name)
    matches=[student for student in STUDENTS if normalized_name(student)==key]
    return matches[0] if len(matches)==1 else None

def session_token():
    stamp = str(int(time.time()))
    sig = hmac.new(SESSION_SECRET.encode(), stamp.encode(), hashlib.sha256).hexdigest()
    return stamp + "." + sig

def cookie_attrs(max_age=None):
    age=f"; Max-Age={max_age}" if max_age is not None else ""
    secure="; Secure" if COOKIE_SECURE else ""
    return f"{age}; Path=/; HttpOnly; SameSite=Lax{secure}"

@contextmanager
def admin_db():
    conn = sqlite3.connect(ADMIN_DB, timeout=20)
    conn.execute("CREATE TABLE IF NOT EXISTS administrator (id INTEGER PRIMARY KEY CHECK(id=1), username TEXT NOT NULL UNIQUE, salt BLOB NOT NULL, password_hash BLOB NOT NULL)")
    conn.execute("CREATE TABLE IF NOT EXISTS class_access (class_name TEXT PRIMARY KEY, salt BLOB NOT NULL, code_hash BLOB NOT NULL)")
    conn.execute("""CREATE TABLE IF NOT EXISTS student_accounts (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        class_name TEXT NOT NULL,
        student TEXT NOT NULL,
        username TEXT NOT NULL UNIQUE,
        salt BLOB NOT NULL,
        password_hash BLOB NOT NULL,
        blocked INTEGER NOT NULL DEFAULT 0,
        must_change INTEGER NOT NULL DEFAULT 1,
        created_at TEXT NOT NULL,
        updated_at TEXT NOT NULL,
        UNIQUE(class_name,student))""")
    try:
        yield conn
    finally:
        conn.close()

def admin_exists():
    with admin_db() as conn:
        return conn.execute("SELECT 1 FROM administrator WHERE id=1").fetchone() is not None

def verify_admin(username, password):
    with admin_db() as conn:
        row = conn.execute("SELECT username,salt,password_hash FROM administrator WHERE id=1").fetchone()
    if not row or not secrets.compare_digest(username.encode("utf-8"), row[0].encode("utf-8")): return False
    actual = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), row[1], 310000)
    return secrets.compare_digest(actual, row[2])

def store_admin(username, password):
    salt = secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, 310000)
    with admin_db() as conn:
        conn.execute("INSERT OR REPLACE INTO administrator(id,username,salt,password_hash) VALUES(1,?,?,?)", (username, salt, digest))
        conn.commit()

def set_class_code(class_name,code):
    salt=secrets.token_bytes(16);digest=hashlib.pbkdf2_hmac("sha256",code.encode("utf-8"),salt,310000)
    with admin_db() as conn:
        conn.execute("INSERT OR REPLACE INTO class_access(class_name,salt,code_hash) VALUES(?,?,?)",(class_name,salt,digest));conn.commit()

def class_code_ready(class_name):
    with admin_db() as conn:return conn.execute("SELECT 1 FROM class_access WHERE class_name=?",(class_name,)).fetchone() is not None

def verify_class_code(class_name,code):
    with admin_db() as conn:row=conn.execute("SELECT salt,code_hash FROM class_access WHERE class_name=?",(class_name,)).fetchone()
    if not row:return False
    digest=hashlib.pbkdf2_hmac("sha256",code.encode("utf-8"),row[0],310000)
    return secrets.compare_digest(digest,row[1])

def student_account(class_name,student):
    with admin_db() as conn:
        row=conn.execute("SELECT username,salt,password_hash,blocked,must_change FROM student_accounts WHERE class_name=? AND student=?",(class_name,student)).fetchone()
    if not row:return None
    return {"username":row[0],"salt":row[1],"password_hash":row[2],"blocked":bool(row[3]),"must_change":bool(row[4])}

def account_for_login(username):
    with admin_db() as conn:
        row=conn.execute("SELECT class_name,student,username,salt,password_hash,blocked,must_change FROM student_accounts WHERE username=?",(username.strip().casefold(),)).fetchone()
    if not row:return None
    return {"class":row[0],"student":row[1],"username":row[2],"salt":row[3],"password_hash":row[4],"blocked":bool(row[5]),"must_change":bool(row[6])}

def generate_student_username(class_name,student):
    parts=normalized_name(student).split();candidate=(parts[0]+(parts[1][:1] if len(parts)>1 else "")) if parts else "uchenik"
    base="".join(char for char in candidate if char.isalpha())[:10] or "uchenik"
    with admin_db() as conn:
        if not conn.execute("SELECT 1 FROM student_accounts WHERE username=?",(base,)).fetchone():return base
        while True:
            suffix="".join(secrets.choice("abcdefghijklmnopqrstuvwxyz") for _ in range(2))
            username=(base[:10-len(suffix)]+suffix)
            if not conn.execute("SELECT 1 FROM student_accounts WHERE username=?",(username,)).fetchone():return username

def generate_temporary_password():
    first,second=secrets.SystemRandom().sample(TEMP_PASSWORD_WORDS,2)
    return f"{first}-{second}"

def migrate_student_usernames():
    with admin_db() as conn:
        rows=conn.execute("SELECT id,class_name,student,username FROM student_accounts ORDER BY id").fetchall()
        used={row[3].casefold() for row in rows}
        for account_id,class_name,student,username in rows:
            if username.isalpha() and len(username)<=12:continue
            used.discard(username.casefold())
            parts=normalized_name(student).split();base="".join(char for char in ((parts[0]+(parts[1][:1] if len(parts)>1 else "")) if parts else "uchenik") if char.isalpha())[:10] or "uchenik"
            candidate=base
            while candidate.casefold() in used:
                suffix="".join(secrets.choice("abcdefghijklmnopqrstuvwxyz") for _ in range(2));candidate=base[:10-len(suffix)]+suffix
            conn.execute("UPDATE student_accounts SET username=?,updated_at=? WHERE id=?",(candidate,datetime.now().strftime("%Y-%m-%d %H:%M:%S"),account_id));used.add(candidate.casefold())
        conn.commit()

def create_student_account(class_name,student,password=None):
    username=generate_student_username(class_name,student);password=password or generate_temporary_password()
    salt=secrets.token_bytes(16);digest=hashlib.pbkdf2_hmac("sha256",password.encode("utf-8"),salt,310000);now=datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    with admin_db() as conn:
        conn.execute("INSERT INTO student_accounts(class_name,student,username,salt,password_hash,blocked,must_change,created_at,updated_at) VALUES(?,?,?,?,?,0,1,?,?)",(class_name,student,username,salt,digest,now,now));conn.commit()
    return username,password

def verify_student_password(account,password):
    if not account or account["blocked"]:return False
    digest=hashlib.pbkdf2_hmac("sha256",password.encode("utf-8"),account["salt"],310000)
    return secrets.compare_digest(digest,account["password_hash"])

def reset_student_password(class_name,student):
    account=student_account(class_name,student)
    if not account:return None
    password=generate_temporary_password();salt=secrets.token_bytes(16);digest=hashlib.pbkdf2_hmac("sha256",password.encode("utf-8"),salt,310000)
    with admin_db() as conn:
        conn.execute("UPDATE student_accounts SET salt=?,password_hash=?,must_change=1,updated_at=? WHERE class_name=? AND student=?",(salt,digest,datetime.now().strftime("%Y-%m-%d %H:%M:%S"),class_name,student));conn.commit()
    return account["username"],password

def set_student_blocked(class_name,student,blocked):
    with admin_db() as conn:
        conn.execute("UPDATE student_accounts SET blocked=?,updated_at=? WHERE class_name=? AND student=?",(int(blocked),datetime.now().strftime("%Y-%m-%d %H:%M:%S"),class_name,student));conn.commit()

def change_student_password(class_name,student,password):
    salt=secrets.token_bytes(16);digest=hashlib.pbkdf2_hmac("sha256",password.encode("utf-8"),salt,310000)
    with admin_db() as conn:
        conn.execute("UPDATE student_accounts SET salt=?,password_hash=?,must_change=0,updated_at=? WHERE class_name=? AND student=?",(salt,digest,datetime.now().strftime("%Y-%m-%d %H:%M:%S"),class_name,student));conn.commit()

def student_token(username,student):
    payload=json.dumps([str(int(time.time())),ACTIVE_CLASS,student,username],ensure_ascii=False,separators=(",",":")).encode("utf-8")
    data=base64.urlsafe_b64encode(payload).decode("ascii").rstrip("=")
    sig=hmac.new(SESSION_SECRET.encode(),data.encode("ascii"),hashlib.sha256).hexdigest()
    return data+"."+sig

def student_identity(handler):
    cookies=handler.headers.get("Cookie","")
    cookie_name="sociometry_student="
    token=next((x.split("=",1)[1] for x in cookies.split(";") if x.strip().startswith(cookie_name)),"")
    try:
        data,sig=token.split(".",1);expected=hmac.new(SESSION_SECRET.encode(),data.encode("ascii"),hashlib.sha256).hexdigest()
        if not secrets.compare_digest(sig,expected):return None
        payload=base64.urlsafe_b64decode(data+"="*((-len(data))%4));stamp,class_name,student,username=json.loads(payload.decode("utf-8"))
        if abs(int(time.time())-int(stamp))>=8*60*60 or class_name!=ACTIVE_CLASS or student not in STUDENTS:return None
        account=student_account(class_name,student)
        if not account or account["blocked"] or account["username"]!=username:return None
        return student
    except (ValueError,TypeError,json.JSONDecodeError):return None

def require_auth(handler):
    if valid_session(handler): return True
    handler.send_response(303)
    handler.send_header("Location", "/admin/login" if admin_exists() else "/admin/setup")
    handler.end_headers()
    return False

def valid_session(handler):
    token = handler.headers.get("Cookie", "")
    token = next((x.split("=", 1)[1] for x in token.split(";") if x.strip().startswith("sociometry_admin=")), "")
    try:
        stamp, sig = token.split(".", 1)
        expected = hmac.new(SESSION_SECRET.encode(), stamp.encode(), hashlib.sha256).hexdigest()
        return abs(int(time.time()) - int(stamp)) < 8 * 60 * 60 and hmac.compare_digest(sig, expected)
    except (ValueError, TypeError):
        return False

@contextmanager
def db_connection():
    conn = sqlite3.connect(DATA_FILE, timeout=20)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA foreign_keys=ON")
    try:
        yield conn
    finally:
        conn.close()

def ensure_db():
    with LOCK, db_connection() as conn:
        conn.execute("""CREATE TABLE IF NOT EXISTS responses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            submitted_at TEXT NOT NULL,
            student TEXT NOT NULL UNIQUE,
            q1 TEXT NOT NULL,
            q2 TEXT NOT NULL,
            q3 TEXT NOT NULL,
            ip TEXT NOT NULL DEFAULT ''
        )""")
        conn.execute("CREATE TABLE IF NOT EXISTS survey_drafts (student TEXT PRIMARY KEY, answers_json TEXT NOT NULL, updated_at TEXT NOT NULL)")
        conn.execute("CREATE TABLE IF NOT EXISTS poll_class (id INTEGER PRIMARY KEY CHECK(id=1), class_name TEXT NOT NULL)")
        conn.execute("CREATE TABLE IF NOT EXISTS class_roster (student TEXT PRIMARY KEY, class_id INTEGER NOT NULL DEFAULT 1 REFERENCES poll_class(id))")
        conn.execute("CREATE TABLE IF NOT EXISTS surveys (id INTEGER PRIMARY KEY AUTOINCREMENT, student TEXT NOT NULL UNIQUE REFERENCES class_roster(student), submitted_at TEXT NOT NULL, ip TEXT NOT NULL DEFAULT '')")
        conn.execute("CREATE TABLE IF NOT EXISTS poll_questions (id INTEGER PRIMARY KEY AUTOINCREMENT, position INTEGER NOT NULL UNIQUE, prompt TEXT NOT NULL, mode TEXT NOT NULL, choice_count INTEGER NOT NULL)")
        conn.execute("CREATE TABLE IF NOT EXISTS answers (id INTEGER PRIMARY KEY AUTOINCREMENT, survey_id INTEGER NOT NULL REFERENCES surveys(id) ON DELETE CASCADE, question_id INTEGER NOT NULL REFERENCES poll_questions(id), value TEXT NOT NULL, UNIQUE(survey_id,question_id,value))")
        conn.execute("CREATE TABLE IF NOT EXISTS selected_students (answer_id INTEGER NOT NULL REFERENCES answers(id) ON DELETE CASCADE, student TEXT NOT NULL REFERENCES class_roster(student), PRIMARY KEY(answer_id,student))")
        conn.execute("INSERT INTO poll_class(id,class_name) VALUES(1,?) ON CONFLICT(id) DO UPDATE SET class_name=excluded.class_name",(ACTIVE_CLASS,))
        existing={row[1] for row in conn.execute("PRAGMA table_info(responses)")}
        for number in range(4,len(QUESTIONS)+1):
            column=f"q{number}"
            if column not in existing:conn.execute(f"ALTER TABLE responses ADD COLUMN {column} TEXT NOT NULL DEFAULT ''")
        conn.commit()
        sync_relational(conn)
        # Однократный перенос старого CSV, если он лежит рядом с программой.
        legacy = "responses.csv"
        if os.path.exists(legacy) and conn.execute("SELECT COUNT(*) FROM responses").fetchone()[0] == 0:
            with open(legacy, newline="", encoding="utf-8-sig") as f:
                for row in csv.reader(f, delimiter=";"):
                    if len(row) >= 6 and row[1] in STUDENTS:
                        conn.execute("INSERT OR IGNORE INTO responses(submitted_at,student,q1,q2,q3,ip) VALUES(?,?,?,?,?,?)", row[:6])
            conn.commit()
            sync_relational(conn)
        conn.commit()

def load_rows():
    ensure_db()
    with LOCK, db_connection() as conn:
        columns=",".join(f"q{i}" for i in range(1,len(QUESTIONS)+1))
        records = conn.execute(f"SELECT submitted_at,student,{columns},ip FROM responses ORDER BY id").fetchall()
        return [list(r) for r in records if r[1] in STUDENTS]

def save_rows(rows):
    ensure_db()
    with LOCK, db_connection() as conn:
        conn.execute("DELETE FROM responses")
        columns=",".join(f"q{i}" for i in range(1,len(QUESTIONS)+1))
        marks=",".join("?" for _ in range(len(QUESTIONS)+3))
        conn.executemany(f"INSERT INTO responses(submitted_at,student,{columns},ip) VALUES({marks})", rows)
        conn.execute("DELETE FROM surveys")
        sync_relational(conn, rows=rows, rebuild=False)
        conn.commit()

def sync_relational(conn,rows=None,rebuild=False):
    for student in STUDENTS:conn.execute("INSERT OR IGNORE INTO class_roster(student,class_id) VALUES(?,1)",(student,))
    for index,question in enumerate(QUESTIONS):
        conn.execute("INSERT INTO poll_questions(position,prompt,mode,choice_count) VALUES(?,?,?,?) ON CONFLICT(position) DO UPDATE SET prompt=excluded.prompt,mode=excluded.mode,choice_count=excluded.choice_count",(index+1,question,QUESTION_MODES[index],QUESTION_COUNTS[index]))
    rows=load_rows_no_ensure(conn) if rows is None else rows
    for row in rows:
        if row[1] not in STUDENTS:continue
        cursor=conn.execute("INSERT OR IGNORE INTO surveys(student,submitted_at,ip) VALUES(?,?,?)",(row[1],row[0],row[-1]))
        survey=conn.execute("SELECT id FROM surveys WHERE student=?",(row[1],)).fetchone()
        if not survey:continue
        survey_id=survey[0]
        if cursor.rowcount==0:continue
        for index,cell in enumerate(row[2:-1]):
            question=conn.execute("SELECT id FROM poll_questions WHERE position=?",(index+1,)).fetchone()
            if not question:continue
            values=[value.strip() for value in cell.split(CHOICE_SEPARATOR) if value.strip()]
            for value in values:
                answer_id=conn.execute("INSERT INTO answers(survey_id,question_id,value) VALUES(?,?,?)",(survey_id,question[0],value)).lastrowid
                if QUESTION_MODES[index]=="students" and value in STUDENTS:conn.execute("INSERT INTO selected_students(answer_id,student) VALUES(?,?)",(answer_id,value))

def load_rows_no_ensure(conn):
    columns=",".join(f"q{i}" for i in range(1,len(QUESTIONS)+1))
    return [list(row) for row in conn.execute(f"SELECT submitted_at,student,{columns},ip FROM responses ORDER BY id") if row[1] in STUDENTS]

def insert_submission(student,answers,submitted_at,ip):
    ensure_db();stored=[CHOICE_SEPARATOR.join(group) for group in answers]
    with LOCK,db_connection() as conn:
        conn.execute("BEGIN IMMEDIATE")
        columns=",".join(f"q{i}" for i in range(1,len(QUESTIONS)+1));marks=",".join("?" for _ in range(len(QUESTIONS)+3))
        cursor=conn.execute(f"INSERT INTO responses(submitted_at,student,{columns},ip) VALUES({marks})",[submitted_at,student,*stored,ip])
        conn.execute("INSERT INTO surveys(student,submitted_at,ip) VALUES(?,?,?)",(student,submitted_at,ip));survey_id=conn.execute("SELECT id FROM surveys WHERE student=?",(student,)).fetchone()[0]
        for index,group in enumerate(answers):
            question_id=conn.execute("SELECT id FROM poll_questions WHERE position=?",(index+1,)).fetchone()[0]
            for value in group:
                answer_id=conn.execute("INSERT INTO answers(survey_id,question_id,value) VALUES(?,?,?)",(survey_id,question_id,value)).lastrowid
                if QUESTION_MODES[index]=="students":conn.execute("INSERT INTO selected_students(answer_id,student) VALUES(?,?)",(answer_id,value))
        conn.execute("DELETE FROM survey_drafts WHERE student=?",(student,));conn.commit()
        return cursor.lastrowid

def _backup_names():
    databases=[name for name in os.listdir(".") if name==ADMIN_DB or name==DATA_FILE or (name.startswith("poll_responses_") and name.endswith(".sqlite3"))]
    settings=[name for name in os.listdir(".") if name in ("polls.json","active_poll.json","classes.json","questions.json","students.json") or (name.startswith("students_") and name.endswith(".json"))]
    return sorted(set(databases+settings))

def create_database_backup():
    ensure_db();admin_exists()
    output=io.BytesIO()
    with tempfile.TemporaryDirectory(prefix="sociometry-backup-") as temp,zipfile.ZipFile(output,"w",zipfile.ZIP_DEFLATED) as archive:
        names=_backup_names()
        archive.writestr("manifest.json",json.dumps({"format":"sociometry-backup-v1","files":names},ensure_ascii=False))
        for name in names:
            if name.endswith(".sqlite3") and os.path.exists(name):
                snapshot=os.path.join(temp,name)
                source=sqlite3.connect(name,timeout=20);target=sqlite3.connect(snapshot)
                try:source.backup(target)
                finally:target.close();source.close()
                archive.write(snapshot,name)
            elif os.path.isfile(name):archive.write(name,name)
    return output.getvalue()

def _allowed_backup_name(name):
    return name==ADMIN_DB or name==DATA_FILE or (name.startswith("poll_responses_") and name.endswith(".sqlite3")) or name in ("polls.json","active_poll.json","classes.json","questions.json","students.json") or (name.startswith("students_") and name.endswith(".json"))

def restore_database_backup(data):
    if len(data)>MAX_UPLOAD_BYTES:raise ValueError("Архив резервной копии слишком большой.")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        entries=archive.namelist()
        if len(entries)>500 or len(set(entries))!=len(entries) or any(name!="manifest.json" and ("/" in name or "\\" in name or not _allowed_backup_name(name)) for name in entries):raise ValueError("В архиве есть недопустимые имена файлов.")
        if sum(info.file_size for info in archive.infolist())>MAX_UPLOAD_BYTES:raise ValueError("Распакованный архив слишком велик.")
        manifest=json.loads(archive.read("manifest.json"))
        if not isinstance(manifest,dict):raise ValueError("Манифест резервной копии некорректен.")
        names=manifest.get("files")
        if manifest.get("format")!="sociometry-backup-v1" or not isinstance(names,list) or set(names)!=set(entries)-{"manifest.json"} or not {"admin.sqlite3","polls.json","active_poll.json","classes.json"}.issubset(names) or not any(name.startswith("poll_responses_") and name.endswith(".sqlite3") for name in names):raise ValueError("Архив не является полной резервной копией этого приложения.")
        content={name:archive.read(name) for name in names}
    try:
        classes=json.loads(content["classes.json"].decode("utf-8"));polls=json.loads(content["polls.json"].decode("utf-8"));active=json.loads(content["active_poll.json"].decode("utf-8"))
        if not isinstance(classes,list) or not classes or any(not isinstance(name,str) or not name.strip() for name in classes) or len(classes)!=len(set(classes)):raise ValueError("Список классов в архиве некорректен.")
        if not isinstance(polls,list) or not polls or any(not isinstance(poll,dict) or not isinstance(poll.get("id"),str) or poll.get("class") not in classes or not isinstance(poll.get("questions"),list) or not poll["questions"] for poll in polls):raise ValueError("Список опросов в архиве некорректен.")
        if active.get("id") not in {poll["id"] for poll in polls}:raise ValueError("В архиве не выбран существующий активный опрос.")
        for name,raw in content.items():
            if name=="students.json" or (name.startswith("students_") and name.endswith(".json")):
                roster=json.loads(raw.decode("utf-8"))
                if not isinstance(roster,list) or any(not isinstance(student,str) or not student.strip() for student in roster) or len({normalized_name(student) for student in roster})!=len(roster):raise ValueError(f"Список учеников {name} некорректен.")
    except (UnicodeDecodeError,json.JSONDecodeError,AttributeError,TypeError) as exc:raise ValueError("Файлы настроек в архиве некорректны.") from exc
    for name,raw in content.items():
        if name.endswith(".json"):
            try:json.loads(raw.decode("utf-8"))
            except (UnicodeDecodeError,json.JSONDecodeError) as exc:raise ValueError(f"Повреждён файл {name}.") from exc
        elif name.endswith(".sqlite3"):
            with tempfile.NamedTemporaryFile(suffix=".sqlite3",delete=False) as temp_file:temp_file.write(raw);temp_path=temp_file.name
            try:
                with closing(sqlite3.connect(temp_path)) as conn:
                    if conn.execute("PRAGMA integrity_check").fetchone()[0]!="ok":raise ValueError(f"База {name} повреждена.")
                    if conn.execute("PRAGMA foreign_key_check").fetchone():raise ValueError(f"В базе {name} нарушены связи между таблицами.")
            finally:os.remove(temp_path)
    with tempfile.TemporaryDirectory(prefix="sociometry-restore-") as stage:
        for name,raw in content.items():
            path=os.path.join(stage,name)
            with open(path,"wb") as target:target.write(raw)
        current=set(_backup_names());incoming=set(content)
        sidecars={name+suffix for name in current if name.endswith(".sqlite3") for suffix in ("-wal","-shm") if os.path.isfile(name+suffix)}
        rollback=os.path.join(stage,"rollback");os.mkdir(rollback)
        for name in current|sidecars:
            if os.path.isfile(name):shutil.copy2(name,os.path.join(rollback,name))
        try:
            for name in sidecars:os.remove(name)
            for name in current-incoming:
                if os.path.isfile(name):os.remove(name)
            for name in incoming:os.replace(os.path.join(stage,name),name)
        except Exception:
            for name in incoming:
                if os.path.isfile(name):os.remove(name)
            for name in current|sidecars:
                saved=os.path.join(rollback,name)
                if os.path.isfile(saved):shutil.copy2(saved,name)
            raise
    return len([name for name in content if name.endswith(".sqlite3")])

def load_draft(student):
    ensure_db()
    with LOCK,db_connection() as conn:
        row=conn.execute("SELECT answers_json FROM survey_drafts WHERE student=?",(student,)).fetchone()
    return json.loads(row[0]) if row else [[] for _ in QUESTIONS]

def has_draft(student):
    ensure_db()
    with LOCK,db_connection() as conn:return conn.execute("SELECT 1 FROM survey_drafts WHERE student=?",(student,)).fetchone() is not None

def save_draft(student,answers):
    ensure_db()
    with LOCK,db_connection() as conn:
        conn.execute("INSERT INTO survey_drafts(student,answers_json,updated_at) VALUES(?,?,?) ON CONFLICT(student) DO UPDATE SET answers_json=excluded.answers_json,updated_at=excluded.updated_at",(student,json.dumps(answers,ensure_ascii=False,separators=(",",":")),datetime.now().strftime("%Y-%m-%d %H:%M:%S")))
        conn.commit()

def delete_draft(student):
    ensure_db()
    with LOCK,db_connection() as conn:conn.execute("DELETE FROM survey_drafts WHERE student=?",(student,));conn.commit()

def clear_drafts():
    ensure_db()
    with LOCK,db_connection() as conn:conn.execute("DELETE FROM survey_drafts");conn.commit()

def csv_export_bytes():
    out = io.StringIO(newline="")
    writer = csv.writer(out, delimiter=";",lineterminator="\r\n")
    writer.writerow(["Дата и время","Ученик",*[f"{question} ({QUESTION_COUNTS[i]} выбора)" for i,question in enumerate(QUESTIONS)],"IP"])
    writer.writerows(load_rows())
    return out.getvalue().encode("utf-8-sig")

def analytics_data(rows=None):
    rows=load_rows() if rows is None else rows
    by_student={student:[0]*len(QUESTIONS) for student in STUDENTS}
    selections=[{} for _ in QUESTIONS]
    option_counts=[{} for _ in QUESTIONS]
    for index,mode in enumerate(QUESTION_MODES):
        if mode=="custom":option_counts[index]={option:0 for option in QUESTION_OPTIONS[index]}
    done={row[1] for row in rows}
    for row in rows:
        respondent=row[1]
        for index,cell in enumerate(row[2:-1]):
            for option in {name.strip() for name in cell.split(CHOICE_SEPARATOR) if name.strip()}:
                option_counts[index][option]=option_counts[index].get(option,0)+1
            if QUESTION_MODES[index]!="students":continue
            selected={name.strip() for name in cell.split(CHOICE_SEPARATOR) if name.strip() in by_student}
            selections[index][respondent]=selected
            for name in selected:by_student[name][index]+=1
    totals={student:sum(values) for student,values in by_student.items()}
    mutual=[]
    order={student:i for i,student in enumerate(STUDENTS)}
    for index,question_selections in enumerate(selections):
        for first,chosen in question_selections.items():
            for second in chosen:
                if order[first]<order[second] and first in question_selections.get(second,set()):
                    mutual.append((index,first,second))
    per_question=[]
    for index,question in enumerate(QUESTIONS):
        ranked=sorted(STUDENTS,key=lambda student:(-by_student[student][index],order[student]))
        ranked_options=sorted(option_counts[index],key=lambda option:(-option_counts[index][option],option.casefold()))
        per_question.append({"question":question,"mode":QUESTION_MODES[index],"counts":{student:by_student[student][index] for student in STUDENTS},"ranked":ranked,"option_counts":option_counts[index],"ranked_options":ranked_options})
    all_zero=[student for student in STUDENTS if totals[student]==0]
    max_total=max(totals.values(),default=0)
    most_selected=[student for student in STUDENTS if max_total and totals[student]==max_total]
    return {"rows":rows,"done":done,"missing":[student for student in STUDENTS if student not in done],"completion":round(100*len(done)/len(STUDENTS)) if STUDENTS else 0,"counts":by_student,"totals":totals,"per_question":per_question,"mutual":mutual,"zero":all_zero,"most_selected":most_selected,"max_total":max_total}

def export_date():return datetime.now().strftime("%Y-%m-%d")

def export_stem(prefix="Результаты"):
    safe_class=re.sub(r'[\\/:*?"<>|]+',"_",ACTIVE_CLASS).strip(" ._") or "Класс"
    return f"{prefix}_{safe_class}_{export_date()}"

def question_csv_bytes():
    stats=analytics_data();out=io.StringIO(newline="");writer=csv.writer(out,delimiter=";",lineterminator="\r\n")
    writer.writerow(["Вопрос","Место","Ученик","Получено выборов","Тип вариантов"])
    for index,item in enumerate(stats["per_question"]):
        names=item["ranked"] if item["mode"]=="students" else item["ranked_options"]
        counts=item["counts"] if item["mode"]=="students" else item["option_counts"]
        for rank,name in enumerate(names,1):writer.writerow([item["question"],rank,name,counts[name],"Ученики класса" if item["mode"]=="students" else "Свои варианты"])
    return out.getvalue().encode("utf-8-sig")

def summary_csv_bytes():
    stats=analytics_data();out=io.StringIO(newline="");writer=csv.writer(out,delimiter=";",lineterminator="\r\n")
    writer.writerow(["Показатель","Значение"]);writer.writerow(["Класс",ACTIVE_CLASS]);writer.writerow(["Опрос",ACTIVE_POLL["name"]]);writer.writerow(["Дата формирования",export_date()]);writer.writerow(["Всего учеников",len(STUDENTS)]);writer.writerow(["Прошли опрос",len(stats["done"])]);writer.writerow(["Не прошли опрос",len(stats["missing"])]);writer.writerow(["Завершение, %",stats["completion"]]);writer.writerow(["Собрано анкет",len(stats["rows"])]);writer.writerow(["Всего получено выборов",sum(stats["totals"].values())]);writer.writerow(["Максимум выборов у одного ученика",stats["max_total"]]);writer.writerow(["Ученик(и) с максимумом",", ".join(stats["most_selected"])]);writer.writerow(["Не получили выборов",", ".join(stats["zero"])]);writer.writerow(["Взаимных пар",len(stats["mutual"])]);writer.writerow(["Примечание","Количество выборов не является оценкой личных качеств ученика."])
    return out.getvalue().encode("utf-8-sig")

def mutual_csv_bytes():
    stats=analytics_data();out=io.StringIO(newline="");writer=csv.writer(out,delimiter=";",lineterminator="\r\n");writer.writerow(["Вопрос","Ученик 1","Ученик 2"])
    for index,first,second in stats["mutual"]:writer.writerow([QUESTIONS[index],first,second])
    return out.getvalue().encode("utf-8-sig")

def participants_csv_bytes():
    stats=analytics_data();by={row[1]:row for row in stats["rows"]};out=io.StringIO(newline="");writer=csv.writer(out,delimiter=";",lineterminator="\r\n");writer.writerow(["№","Ученик","Статус","Дата прохождения"])
    for index,student in enumerate(STUDENTS,1):writer.writerow([index,student,"Прошёл" if student in stats["done"] else "Не прошёл",by.get(student,[""])[0]])
    return out.getvalue().encode("utf-8-sig")

def validate(student, answers):
    if student not in STUDENTS:
        return "Выберите свою фамилию из списка."
    if len(answers) != len(QUESTIONS):
        return f"Ответьте на все вопросы ({len(QUESTIONS)})."
    student_choices=[]
    for index, choices in enumerate(answers):
        question_number=index+1;count=QUESTION_COUNTS[index]
        if len(choices) != count:
            return f"В вопросе №{question_number} нужно выбрать ровно {count} вариант(а/ов)."
        allowed=STUDENTS if QUESTION_MODES[index]=="students" else QUESTION_OPTIONS[index]
        if any(value not in allowed for value in choices):return f"В вопросе №{question_number} есть некорректный выбор."
        if QUESTION_MODES[index]=="students":
            if student in choices:return f"В вопросе №{question_number} нельзя выбрать самого себя."
            student_choices.extend(choices)
        if len(set(choices))!=count:return f"В вопросе №{question_number} нельзя повторять варианты."
    if len(set(student_choices))!=len(student_choices):
        return "В вопросах со списком учеников нельзя повторять выбор между вопросами."
    return None

def validate_draft(student,answers):
    if student not in STUDENTS:return "Учётная запись не связана с учеником этого класса."
    if not isinstance(answers,list) or len(answers)!=len(QUESTIONS):return "Черновик не соответствует вопросам этого опроса."
    selected_students=[]
    for index,choices in enumerate(answers):
        if not isinstance(choices,list) or len(choices)>QUESTION_COUNTS[index]:return f"В вопросе №{index+1} слишком много выборов."
        allowed=STUDENTS if QUESTION_MODES[index]=="students" else QUESTION_OPTIONS[index]
        if any(not isinstance(value,str) or value not in allowed for value in choices):return f"В вопросе №{index+1} есть некорректный выбор."
        if len(set(choices))!=len(choices):return f"В вопросе №{index+1} нельзя повторять варианты."
        if QUESTION_MODES[index]=="students":
            if student in choices:return f"В вопросе №{index+1} нельзя выбрать себя."
            selected_students.extend(choices)
    if len(set(selected_students))!=len(selected_students):return "Нельзя повторять учеников в разных вопросах."
    return None

def e(x): return html.escape(str(x),quote=True)

def page(title,body):
    flakes = []
    symbols = ["❄", "❅", "❆", "✧"]
    for i in range(34):
        left = (i * 37 + 7) % 100
        delay = -((i * 13) % 19)
        duration = 12 + (i % 9)
        size = 12 + (i % 5) * 4
        symbol = symbols[i % len(symbols)]
        flakes.append(
            f'<span class="snowflake" style="left:{left}%;animation-delay:{delay}s;'
            f'animation-duration:{duration}s;font-size:{size}px">{symbol}</span>'
        )
    snow = "".join(flakes)
    return f"""<!doctype html><html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{e(title)}</title><style>
*{{box-sizing:border-box}}
html{{min-height:100%;background:#071b38}}
body{{position:relative;isolation:isolate;min-height:100vh;margin:0;padding:28px 18px 36px;overflow-x:hidden;
background:
radial-gradient(ellipse at 12% 8%,rgba(34,197,94,.24),transparent 28%),
radial-gradient(ellipse at 88% 18%,rgba(239,68,68,.22),transparent 27%),
radial-gradient(ellipse at 50% 100%,rgba(56,189,248,.22),transparent 38%),
linear-gradient(145deg,#06152e 0%,#102b50 48%,#09203b 100%);
color:#172536;font:16px/1.5 system-ui,Segoe UI,sans-serif}}
body:before{{content:"";position:fixed;z-index:-1;inset:0;pointer-events:none;opacity:.55;
background:
radial-gradient(circle at 5% 5%,#fbbf24 0 2px,transparent 3px),
radial-gradient(circle at 15% 5%,#ef4444 0 2px,transparent 3px),
radial-gradient(circle at 25% 5%,#22c55e 0 2px,transparent 3px),
radial-gradient(circle at 35% 5%,#60a5fa 0 2px,transparent 3px),
radial-gradient(circle at 45% 5%,#fbbf24 0 2px,transparent 3px),
radial-gradient(circle at 55% 5%,#ef4444 0 2px,transparent 3px),
radial-gradient(circle at 65% 5%,#22c55e 0 2px,transparent 3px),
radial-gradient(circle at 75% 5%,#60a5fa 0 2px,transparent 3px),
radial-gradient(circle at 85% 5%,#fbbf24 0 2px,transparent 3px),
radial-gradient(circle at 95% 5%,#ef4444 0 2px,transparent 3px);
filter:drop-shadow(0 0 7px rgba(255,255,255,.55))}}
.snow-layer{{position:fixed;z-index:20;inset:0;overflow:hidden;pointer-events:none}}
.snowflake{{position:absolute;top:-8vh;color:#fff;text-shadow:0 0 8px rgba(255,255,255,.8);opacity:.85;
user-select:none;animation-name:snowfall;animation-timing-function:linear;animation-iteration-count:infinite}}
@keyframes snowfall{{0%{{transform:translate3d(0,-10vh,0) rotate(0deg)}}50%{{transform:translate3d(28px,50vh,0) rotate(180deg)}}100%{{transform:translate3d(-18px,110vh,0) rotate(360deg)}}}}
.wrap{{position:relative;z-index:1;max-width:1000px;margin:auto}}.narrow{{max-width:680px}}
.card{{position:relative;overflow:hidden;background:rgba(255,255,255,.96);border:1px solid rgba(255,255,255,.75);
border-radius:22px;padding:26px;margin-bottom:20px;box-shadow:0 22px 65px rgba(0,0,0,.28),inset 0 1px 0 white;
animation:card-arrive .65s ease-out both}}
.card:before{{content:"";position:absolute;left:0;right:0;top:0;height:7px;background:linear-gradient(90deg,#dc2626,#f59e0b,#16a34a,#0ea5e9,#dc2626);background-size:200% 100%;animation:garland 7s linear infinite}}
@keyframes garland{{to{{background-position:200% 0}}}}
@keyframes card-arrive{{from{{opacity:0;transform:translateY(18px) scale(.985)}}to{{opacity:1;transform:translateY(0) scale(1)}}}}
h1{{font-size:28px;margin:0 0 8px;color:#12345a;text-shadow:0 1px 0 white}}
h2{{font-size:20px;margin:0 0 14px;color:#17416b}}
.hint,.muted{{color:#627286}}.hint{{margin:0 0 20px}}
.field,.stat{{background:linear-gradient(145deg,#f7fbff,#edf6ff);border:1px solid #d8e8f6;border-radius:13px;padding:15px;margin:14px 0}}
label{{display:block;font-weight:650;margin-bottom:8px}}
select{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;background:white;font:inherit;box-shadow:0 2px 8px rgba(15,50,80,.05)}}
button,.btn{{display:inline-block;border:0;border-radius:11px;padding:11px 18px;
background:linear-gradient(115deg,#16834a,#0e9f6e);color:white;font:inherit;font-weight:750;text-decoration:none;cursor:pointer;
box-shadow:0 5px 13px rgba(10,110,70,.2);transition:transform .18s ease,filter .18s ease,box-shadow .18s ease}}
button:hover,.btn:hover{{transform:translateY(-2px);filter:brightness(1.06);box-shadow:0 8px 18px rgba(10,110,70,.25)}}
.full{{width:100%}}.banner{{padding:12px 14px;border-radius:10px;margin:14px 0}}
.err{{background:#fff0f0;color:#a32222}}.ok{{background:#eaf8ef;color:#176536}}
.nav,.grid{{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin:14px 0}}.stat{{flex:1;min-width:150px}}
.table-wrap{{overflow-x:auto}}table{{width:100%;border-collapse:collapse;font-size:14px}}
td,th{{border:1px solid #d9e2ec;padding:9px;text-align:left}}th{{background:#eaf4ee;color:#164a32}}
.small{{padding:6px 9px;background:linear-gradient(120deg,#b91c1c,#ef4444);font-size:13px}}
.holiday-tag{{display:inline-block;margin:0 auto 12px;padding:6px 14px;border-radius:30px;
background:linear-gradient(100deg,#fff1c2,#e1f8e9,#e0f2fe);color:#17603c;font-size:12px;font-weight:850;letter-spacing:.09em}}
.holiday-glow{{color:#c62828;text-shadow:0 1px 0 #fff,0 0 15px rgba(248,190,60,.35)}}
.step{{animation:step-arrive .35s ease-out both}}
@keyframes step-arrive{{from{{opacity:0;transform:translateX(16px)}}to{{opacity:1;transform:translateX(0)}}}}
@media(max-width:600px){{body{{padding:12px 9px 24px}}.card{{padding:19px 15px;border-radius:17px}}h1{{font-size:23px}}}}
@media(prefers-reduced-motion:reduce){{*,*:before,*:after{{animation-duration:.01ms!important;animation-iteration-count:1!important;scroll-behavior:auto!important;transition:none!important}}}}
</style></head><body><div class="snow-layer" aria-hidden="true">{snow}</div>{body}</body></html>"""

def student_start_page(student):
    if len(QUESTIONS)==3 and QUESTION_MODES==["students"]*3 and QUESTION_COUNTS==[3]*3:
        description="В каждом из трёх вопросов выбери ровно три фамилии. Всего будет девять разных выборов: себя и повторяющихся учеников выбирать нельзя."
    else:
        description=f"В этом опросе {len(QUESTIONS)} вопросов. Для каждого вопроса выбери указанное число ответов и проверь анкету перед отправкой."
    body=f'''<main class="wrap narrow"><section class="card"><div style="text-align:center"><div class="holiday-tag">🎄 НОВОГОДНИЙ ОПРОС 2027 ✨</div><h1>{e(ACTIVE_POLL['name'])}</h1></div>
<div class="field"><b>Класс</b><div>{e(ACTIVE_CLASS)}</div></div><div class="field"><b>Ученик</b><div>{e(student)}</div></div><p class="hint">{e(description)}</p>
<form method="post" action="/student/start"><input type="hidden" name="poll_id" value="{e(ACTIVE_POLL_ID)}"><button class="full">Начать опрос</button></form><div class="nav"><a class="btn" href="/student/logout">Выйти</a><a class="btn" href="/">Другой опрос</a></div></section></main>'''
    return page("Начало опроса",body)

def survey_page(message="",kind="",student="",draft=None):
    done={r[1] for r in load_rows()}
    alert=f'<div class="banner {kind}">{e(message)}</div>' if message else ""
    draft=draft if isinstance(draft,list) and len(draft)==len(QUESTIONS) else [[] for _ in QUESTIONS]
    question_blocks = []
    for i, question in enumerate(QUESTIONS, 1):
        choices=STUDENTS if QUESTION_MODES[i-1]=="students" else QUESTION_OPTIONS[i-1]
        input_type="radio" if QUESTION_COUNTS[i-1]==1 else "checkbox"
        items = "".join(
            f'<label class="choice-item"><input type="{input_type}" name="q{i}" value="{e(n)}" {"checked" if n in draft[i-1] else ""}> {e(n)}</label>'
            for n in choices
        )
        hidden = "" if i == 1 else " hidden"
        progress=round(i*100/len(QUESTIONS))
        question_blocks.append(
            f'<section class="step field" data-step="{i}"{hidden}>'
            f'<div class="step-top"><span class="step-label">ВОПРОС {i} ИЗ {len(QUESTIONS)}</span><span class="step-progress">{i}/{len(QUESTIONS)}</span></div>'
            f'<div class="progress-track"><span style="width:{progress}%"></span></div>'
            f'<div class="question-title">{e(question)}</div>'
            f'<p class="muted">Выбери ровно {QUESTION_COUNTS[i-1]} вариант(а/ов). Выборы учеников не повторяй в других вопросах со списком класса.</p>'
            f'<div class="choices" data-question="{i}" data-mode="{QUESTION_MODES[i-1]}" data-count="{QUESTION_COUNTS[i-1]}">{items}</div>'
            f'<div class="counter" id="counter{i}">Выбрано: 0 из {QUESTION_COUNTS[i-1]}</div>'
            f'<div class="step-nav">'
            f'<button type="button" class="secondary back" {"disabled" if i == 1 else ""}>Назад</button>'
            f'<button type="button" class="next">{"Проверить ответы" if i==len(QUESTIONS) else "Далее"}</button>'
            f'</div></section>'
        )
    body=f"""<main class="wrap narrow"><section class="card">
<div style="text-align:center"><div class="holiday-tag">🎄 {e(ACTIVE_POLL['name'])} ✨</div><div style="color:#16834a;font-weight:850;letter-spacing:.12em">КЛАСС {e(ACTIVE_CLASS)}</div><h1 class="holiday-glow">Социометрический опрос</h1>
<p class="hint">🎁 Ответь на вопросы по очереди. Выбирай варианты ответов, указанные в каждом вопросе. Пусть новогоднее настроение будет с тобой!</p></div>{alert}
<form method="post" action="/submit" id="survey"><input type="hidden" name="poll_id" value="{e(ACTIVE_POLL_ID)}">
<div class="field"><label for="respondent">Ученик</label><div id="respondent">{e(student)}</div><input type="hidden" name="respondent" value="{e(student)}"></div>
{''.join(question_blocks)}
<section id="final-step" class="field" hidden><div class="step-top"><span class="step-label">ПРОВЕРКА АНКЕТЫ</span><span class="step-progress">{len(QUESTIONS)+1}/{len(QUESTIONS)+1}</span></div><div class="progress-track"><span style="width:100%"></span></div><h2>Проверь ответы</h2><p class="muted">Перед отправкой проверь все выбранные фамилии. После отправки изменить ответы сможет только учитель.</p><div id="answer-review"></div><div class="step-nav"><button type="button" class="secondary" id="review-back">Назад</button><button class="full" id="submitBtn">Подтвердить и отправить</button></div></section>
</form>
<p class="muted" id="draft-state" aria-live="polite">Черновик сохранится автоматически после выбора ответа.</p>
<p class="muted" style="text-align:center">Результаты доступны только учителю.</p></section></main>
<style>
.question-title{{font-size:19px;font-weight:750;margin:12px 0 4px}}
.step-top{{display:flex;justify-content:space-between;align-items:center;color:#2563a6;font-weight:750}}
.step-label{{font-size:12px;letter-spacing:.08em}}
.step-progress{{background:#e8f1fb;border-radius:30px;padding:4px 10px}}
.progress-track{{height:8px;margin:10px 0 4px;border-radius:8px;background:#dce8f3;overflow:hidden}}.progress-track span{{display:block;height:100%;border-radius:8px;background:linear-gradient(90deg,#16a34a,#0ea5e9);transition:width .25s ease}}
.choices{{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:7px;margin-top:12px}}
.choice-item{{display:flex;align-items:center;gap:8px;background:#fff;border:1px solid #d9e2ec;border-radius:8px;padding:8px;font-weight:500;margin:0}}
.choice-item input{{width:18px;height:18px;accent-color:#2563a6;flex:none}}
.choice-item.disabled{{opacity:.38;background:#edf1f5}}
.counter{{font-weight:750;color:#2563a6;margin-top:12px}}
.step-nav{{display:flex;justify-content:space-between;gap:10px;margin-top:20px}}
.step-nav button{{min-width:110px}}
button.secondary{{background:#e8eef5;color:#24364a}}
button:disabled{{opacity:.45;cursor:not-allowed}}
[hidden]{{display:none!important}}
@media(max-width:520px){{.choices{{grid-template-columns:1fr}}}}
</style>
<script>
const form=document.getElementById('survey');
const me=form.querySelector('input[name="respondent"]');
const pollId=form.querySelector('input[name="poll_id"]').value;
const steps=[...document.querySelectorAll('.step')];
const finalStep=document.getElementById('final-step');
const reviewBack=document.getElementById('review-back');
const review=document.getElementById('answer-review');
const draftState=document.getElementById('draft-state');
let current=0;
let draftQueue=Promise.resolve(true);
function selectedNames(){{
  return new Set(steps.flatMap(s=>[...s.querySelectorAll('input:checked')].map(b=>b.value)));
}}
function updateAll(){{
  const globallySelected=selectedNames();
  steps.forEach((step,index)=>{{
    const boxes=[...step.querySelectorAll('input[type=checkbox],input[type=radio]')];
    const selected=boxes.filter(b=>b.checked);
    const q=index+1;
    const config=step.querySelector('.choices');
    const count=Number(config.dataset.count);
    const mode=config.dataset.mode;
    document.getElementById('counter'+q).textContent='Выбрано: '+selected.length+' из '+count;
    boxes.forEach(b=>{{
      const chosenInOtherQuestion=mode==='students'&&steps.some((other,j)=>j!==index&&other.querySelector('.choices').dataset.mode==='students'&&[...other.querySelectorAll('input:checked')].some(x=>x.value===b.value));
      const self=mode==='students'&&b.value===me.value;
      const limitReached=selected.length>=count&&!b.checked;
      const unavailable=self||chosenInOtherQuestion||limitReached;
      b.disabled=unavailable;
      b.closest('label').classList.toggle('disabled',unavailable);
    }});
  }});
}}
function selectedGroups(){{return steps.map(s=>[...s.querySelectorAll('input:checked')].map(b=>b.value));}}
function queueDraftSave(){{
  const answers=selectedGroups();
  draftQueue=draftQueue.catch(()=>false).then(async()=>{{
    draftState.textContent='Сохраняю черновик…';
    try{{const response=await fetch('/student/draft',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{poll_id:pollId,answers}})}});
      if(!response.ok)throw new Error('save');draftState.textContent='Черновик сохранён';return true;
    }}catch(error){{draftState.textContent='Не удалось сохранить черновик. Проверь подключение к сети.';return false;}}
  }});
}}
function renderReview(){{
  review.replaceChildren();
  selectedGroups().forEach((group,index)=>{{
    const block=document.createElement('div');block.className='review-question';
    const title=document.createElement('b');title.textContent=(index+1)+'. '+steps[index].querySelector('.question-title').textContent;
    const answer=document.createElement('p');answer.textContent=group.length?group.join(', '):'Ответ не выбран';
    block.append(title,answer);review.append(block);
  }});
}}
function showStep(index){{
  current=index;
  steps.forEach((s,i)=>s.hidden=i!==index);
  finalStep.hidden=true;
  steps[index].querySelector('.progress-track span').style.width=Math.round((index+1)*100/steps.length)+'%';
  updateAll();
}}
steps.forEach((step,index)=>{{
  step.querySelector('.back').addEventListener('click',()=>showStep(Math.max(0,index-1)));
  step.querySelector('.next').addEventListener('click',()=>{{
    const count=step.querySelectorAll('input:checked').length;
    const required=Number(step.querySelector('.choices').dataset.count);
    if(count!==required){{
      alert('В этом вопросе нужно выбрать ровно '+required+' вариант(а/ов).');
      return;
    }}
    if(index<steps.length-1) showStep(index+1);
    else {{
      renderReview();
      steps.forEach(s=>s.hidden=true);
      finalStep.hidden=false;
      current=steps.length;
    }}
  }});
  step.querySelector('.choices').addEventListener('change',()=>{{updateAll();queueDraftSave()}});
}});
reviewBack.addEventListener('click',()=>showStep(steps.length-1));
form.addEventListener('submit',ev=>{{
  ev.preventDefault();
  const groups=selectedGroups();
  const studentGroups=groups.filter((g,i)=>steps[i].querySelector('.choices').dataset.mode==='students').flat();
  if(groups.some((g,i)=>g.length!==Number(steps[i].querySelector('.choices').dataset.count))||new Set(studentGroups).size!==studentGroups.length){{
    alert('Проверьте обязательное число вариантов в каждом вопросе и не повторяйте учеников в вопросах со списком класса.');return;
  }}
  renderReview();
  if(!confirm('Отправить анкету? После отправки изменить ответы будет нельзя.'))return;
  draftQueue.then(()=>form.submit());
}});
updateAll();
renderReview();
</script>"""
    body=body.replace('<form method="post" action="/submit" id="survey">','<div class="nav"><a class="btn" href="/">К выбору опроса</a><a class="btn" href="/student/logout">Выйти</a></div><form method="post" action="/submit" id="survey">')
    return page(f"{ACTIVE_POLL['name']} — {ACTIVE_CLASS}",body)

def home_page(message=""):
    classes=load_classes();polls=load_polls()
    selected_class=next((name for name in classes if any(p["class"]==name for p in polls)),classes[0])
    class_options="".join(f'<option value="{e(name)}" {"selected" if name==selected_class else ""}>{e(name)}</option>' for name in classes)
    poll_options="".join(f'<option value="{e(p["id"])}" data-class="{e(p["class"])}">{e(p["name"])}</option>' for p in polls)
    alert=f'<div class="banner err">{e(message)}</div>' if message else ""
    body=f'''<main class="wrap narrow"><section class="card"><div style="text-align:center"><div class="holiday-tag">🎄 НОВОГОДНИЙ ОПРОС 2027 ✨</div><h1>Выберите класс</h1><p class="hint">Выберите свой класс и нужный опрос, чтобы перейти ко входу.</p></div>{alert}
<form method="get" action="/open-poll"><div class="field"><label for="class-select">Класс</label><select id="class-select" name="class">{class_options}</select></div><div class="field"><label for="poll-select">Опрос</label><select id="poll-select" name="poll_id" required>{poll_options}</select><p class="muted" id="empty-polls" hidden>Для выбранного класса пока нет опросов. Попросите учителя создать опрос.</p></div><button class="full" id="open-poll">Перейти к опросу</button></form><div class="nav"><a class="btn" href="/admin">Вход учителя</a></div></section></main>
<style>select{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;background:white;font:inherit}}</style>
<script>(()=>{{const classes=document.getElementById('class-select'),polls=document.getElementById('poll-select'),empty=document.getElementById('empty-polls'),button=document.getElementById('open-poll');const update=()=>{{const wanted=classes.value;let first=null;for(const option of polls.options){{option.hidden=option.dataset.class!==wanted;option.disabled=option.hidden;if(!option.hidden&&!first)first=option}}if(first&&!([...polls.options].some(option=>!option.hidden&&option.selected)))first.selected=true;polls.disabled=!first;button.disabled=!first;empty.hidden=!!first}};classes.addEventListener('change',update);update()}})();</script>'''
    return page("Выбор класса и опроса",body)

def student_login_page(error=""):
    alert=f'<div class="banner err">{e(error)}</div>' if error else ""
    body=f'''<main class="wrap narrow"><section class="card"><div style="text-align:center"><div class="holiday-tag">🎄 НОВОГОДНИЙ ОПРОС 2027 ✨</div><h1>Вход в опрос</h1><p class="hint">{e(ACTIVE_POLL['name'])} · класс {e(ACTIVE_CLASS)}</p></div>{alert}
<form method="post" action="/student/login"><input type="hidden" name="poll_id" value="{e(ACTIVE_POLL_ID)}"><div class="field"><label for="username">Логин ученика</label><input id="username" name="username" autocomplete="username" required></div><div class="field"><label for="password">Пароль</label><input id="password" name="password" type="password" autocomplete="current-password" required></div><button class="full">Войти</button></form><p class="muted">Нет логина или забыли пароль? Обратитесь к учителю.</p>
<div class="nav"><a class="btn" href="/">Выбрать другой класс или опрос</a></div></section></main><style>input{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;font:inherit}}</style>'''
    return page("Вход ученика",body)

def student_password_page(student,error=""):
    alert=f'<div class="banner err">{e(error)}</div>' if error else ""
    body=f'''<main class="wrap narrow"><section class="card"><h1>Задайте личный пароль</h1><p class="hint">Временный пароль больше не будет действовать после сохранения нового. Учётная запись: {e(ACTIVE_CLASS)} — {e(student)}.</p>{alert}
<form method="post" action="/student/password"><input type="hidden" name="poll_id" value="{e(ACTIVE_POLL_ID)}"><div class="field"><label for="password">Новый пароль (не менее 12 символов)</label><input id="password" name="password" type="password" minlength="12" autocomplete="new-password" required></div><div class="field"><label for="confirm">Повторите пароль</label><input id="confirm" name="confirm" type="password" minlength="12" autocomplete="new-password" required></div><button class="full">Сохранить пароль</button></form><a class="btn" href="/student/logout">Выйти</a></section></main><style>input{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;font:inherit}}</style>'''
    return page("Смена временного пароля",body)

def student_done_page(student):
    body=f'''<main class="wrap narrow"><section class="card" style="text-align:center"><div class="holiday-tag">🎄 {e(ACTIVE_POLL['name'])} 🎄</div><h1>Спасибо, {e(student)}!</h1><p>Класс: {e(ACTIVE_CLASS)}</p><div class="banner ok">Ваша анкета уже сохранена. Повторное заполнение запрещено.</div><a class="btn" href="/student/logout">Выйти</a><a class="btn" href="/">К выбору опроса</a></section></main>'''
    return page("Опрос завершён",body)

def results_page(message="",selected_question="all"):
    stats=analytics_data();polls=load_polls();classes=[name for name in load_classes() if any(poll["class"]==name for poll in polls)]
    class_options="".join(f'<option value="{e(name)}" {"selected" if name==ACTIVE_CLASS else ""}>{e(name)}</option>' for name in classes)
    poll_options="".join(f'<option value="{e(poll["id"])}" data-class="{e(poll["class"])}" {"selected" if poll["id"]==ACTIVE_POLL_ID else ""}>{e(poll["name"])} — {e(poll["class"])}</option>' for poll in polls)
    question_options='<option value="all">Все вопросы</option>'+"".join(f'<option value="{i}" {"selected" if selected_question==str(i) else ""}>Вопрос {i}: {e(question)}</option>' for i,question in enumerate(QUESTIONS,1))
    exports=f"class={quote(ACTIVE_CLASS)}&poll_id={quote(ACTIVE_POLL_ID)}"
    answer_map={row[1]:row for row in stats["rows"]}
    total_votes=sum(stats["totals"].values())
    sections=[]
    question_indices=range(len(QUESTIONS)) if selected_question=="all" else [int(selected_question)-1]
    for index in question_indices:
        if not 0<=index<len(QUESTIONS):continue
        item=stats["per_question"][index]
        names=item["ranked"] if item["mode"]=="students" else item["ranked_options"]
        counts=item["counts"] if item["mode"]=="students" else item["option_counts"]
        maximum=max(counts.values(),default=0);noun="Ученик" if item["mode"]=="students" else "Вариант ответа"
        bars="".join(f'<div class="bar-row"><span>{e(name)}</span><div class="bar-track"><span style="width:{round(100*counts[name]/max(1,maximum))}%"></span></div><b>{counts[name]}</b></div>' for name in names)
        table="".join(f'<tr><td>{rank}</td><td>{e(name)}</td><td><b>{counts[name]}</b></td></tr>' for rank,name in enumerate(names,1))
        sections.append(f'''<section class="card"><h2>Вопрос {index+1}. {e(item["question"])}</h2><p class="muted">{("Количество полученных выборов по каждому ученику." if item["mode"]=="students" else "Частота выбранных вариантов ответа.")}</p><div class="chart">{bars}</div><div class="table-wrap"><table><tr><th>Место</th><th>{noun}</th><th>{"Получено выборов" if item["mode"]=="students" else "Количество ответов"}</th></tr>{table}</table></div></section>''')
    all_ranked=sorted(STUDENTS,key=lambda student:(-stats["totals"][student],STUDENTS.index(student)))
    total_rows=[]
    for rank,student in enumerate(all_ranked,1):
        cells="".join(f'<td>{stats["counts"][student][i]}</td>' for i in range(len(QUESTIONS)) if QUESTION_MODES[i]=="students")
        total_rows.append(f'<tr><td>{rank}</td><td>{e(student)}</td><td>{stats["totals"][student]}</td>{cells}</tr>')
    total_table="".join(total_rows)
    total_heads="".join(f"<th>{e(question)}</th>" for i,question in enumerate(QUESTIONS) if QUESTION_MODES[i]=="students")
    mutual_rows="".join(f'<tr><td>{e(QUESTIONS[index])}</td><td>{e(first)}</td><td>{e(second)}</td></tr>' for index,first,second in stats["mutual"])
    answer_rows="".join(f'<tr><td>{e(row[0])}</td><td>{e(row[1])}</td>{"".join(f"<td>{e(answer)}</td>" for answer in row[2:-1])}<td><form method="post" action="/delete" onsubmit="return confirm(\'Удалить анкету?\')"><input type="hidden" name="student" value="{e(row[1])}"><button class="small">Удалить</button></form></td></tr>' for row in stats["rows"])
    response_heads="".join(f"<th>{e(question)}</th>" for question in QUESTIONS)
    alert=f'<div class="banner ok">{e(message)}</div>' if message else ""
    most="; ".join(stats["most_selected"]) if stats["most_selected"] else "Пока нет полученных выборов."
    zeros=", ".join(stats["zero"]) if stats["zero"] else "Все ученики получили хотя бы один выбор."
    body=f'''<main class="wrap"><section class="card"><div class="nav" style="justify-content:space-between"><h1>Статистика социометрии</h1><a class="btn" href="/admin">К панели</a></div><p class="hint">Класс: {e(ACTIVE_CLASS)} · Опрос: {e(ACTIVE_POLL["name"])}</p>{alert}
<div class="grid"><div class="stat"><b>Учеников</b><h2>{len(STUDENTS)}</h2></div><div class="stat"><b>Прошли опрос</b><h2>{len(stats["done"])}</h2></div><div class="stat"><b>Не прошли</b><h2>{len(stats["missing"])}</h2></div><div class="stat"><b>Завершение</b><h2>{stats["completion"]}%</h2></div><div class="stat"><b>Анкет в базе</b><h2>{len(stats["rows"])}</h2></div></div>
<form method="get" action="/results" id="result-filter" class="filter"><label>Класс<select name="class" id="filter-class">{class_options}</select></label><label>Опрос<select name="poll_id" id="filter-poll">{poll_options}</select></label><label>Вопрос<select name="question" id="filter-question">{question_options}</select></label><button>Показать</button></form>
<div class="nav"><a class="btn" href="/download.xlsx?{exports}">Скачать Excel</a><a class="btn" href="/download.csv?{exports}">Скачать CSV</a><a class="btn" href="/download.zip?{exports}">Скачать архив результатов</a></div>
<p><b>Не прошли опрос:</b> {", ".join(map(e,stats["missing"])) if stats["missing"] else "Все ученики прошли опрос."}</p></section>
{''.join(sections)}
<section class="card"><h2>Сводная статистика</h2><div class="grid"><div class="stat"><b>Всего получено выборов</b><h2>{total_votes}</h2></div><div class="stat"><b>Взаимных пар</b><h2>{len(stats["mutual"])}</h2></div><div class="stat"><b>Максимум у ученика</b><h2>{stats["max_total"]}</h2></div></div><p><b>Больше всего выборов получили:</b> {e(most)}</p><p><b>Не получили выборов:</b> {e(zeros)}</p><p class="muted">Количество выборов — только статистическая частота. Оно не позволяет делать выводы о личных качествах учеников.</p>
<div class="table-wrap"><table><tr><th>Место</th><th>Ученик</th><th>Всего</th>{total_heads}</tr>{total_table}</table></div></section>
<section class="card"><h2>Взаимные выборы</h2><div class="table-wrap"><table><tr><th>Вопрос</th><th>Ученик 1</th><th>Ученик 2</th></tr>{mutual_rows or '<tr><td colspan="3">Взаимных выборов пока нет.</td></tr>'}</table></div></section>
<section class="card"><h2>Анкеты</h2><div class="table-wrap"><table><tr><th>Дата и время</th><th>Ученик</th>{response_heads}<th></th></tr>{answer_rows or f'<tr><td colspan="{3+len(QUESTIONS)}">Ответов пока нет.</td></tr>'}</table></div></section><p class="muted">Не публикуйте результаты за пределами доверенной школьной сети.</p></main>
<style>.filter{{display:flex;align-items:end;gap:12px;flex-wrap:wrap;margin:18px 0}}.filter label{{flex:1;min-width:180px}}.filter select{{display:block;width:100%;padding:10px;border:1px solid #bdcbd9;border-radius:9px;font:inherit}}.chart{{margin:14px 0 22px;display:grid;gap:7px}}.bar-row{{display:grid;grid-template-columns:minmax(110px,1fr) minmax(120px,3fr) 38px;align-items:center;gap:10px;font-size:14px}}.bar-row>span{{overflow-wrap:anywhere}}.bar-track{{height:15px;background:#e5edf5;border-radius:10px;overflow:hidden}}.bar-track span{{display:block;height:100%;background:linear-gradient(90deg,#16a34a,#0ea5e9);border-radius:10px}}@media(max-width:560px){{.bar-row{{grid-template-columns:1fr 1fr 30px}}}}
</style><script>(()=>{{const form=document.getElementById('result-filter'),classes=document.getElementById('filter-class'),polls=document.getElementById('filter-poll');function filterPolls(){{let first=null;for(const item of polls.options){{item.hidden=item.dataset.class!==classes.value;item.disabled=item.hidden;if(!item.hidden&&!item.selected&&!first)first=item}}if(polls.selectedOptions.length&&polls.selectedOptions[0].disabled){{if(first)first.selected=true}}if(![...polls.options].some(item=>!item.hidden))polls.disabled=true}}classes.addEventListener('change',()=>{{filterPolls();form.submit()}});filterPolls()}})();</script>'''
    return page(f"Статистика {ACTIVE_CLASS}",body)

def activate_results_selection(query):
    class_name=query.get("class",[ACTIVE_CLASS])[0]
    if class_name not in load_classes():return False
    related=[poll for poll in load_polls() if poll["class"]==class_name]
    if not related:return False
    poll_id=query.get("poll_id",[""])[0]
    poll=next((item for item in related if item["id"]==poll_id),None)
    if not poll:
        poll=next((item for item in related if item["id"]==ACTIVE_POLL_ID),related[0])
    activate_poll(poll["id"],persist=False)
    return True

def xlsx_data():
    from openpyxl import Workbook
    from openpyxl.styles import Font,PatternFill,Border,Side,Alignment
    from openpyxl.utils import get_column_letter
    from openpyxl.worksheet.table import Table,TableStyleInfo
    stats=analytics_data();rows=stats["rows"];by={r[1]:r for r in rows};wb=Workbook();ws=wb.active;ws.title="Ответы"
    total_cols=3+len(QUESTIONS)
    ws.merge_cells(start_row=1,start_column=1,end_row=1,end_column=total_cols);ws.cell(1,1,f"{ACTIVE_POLL['name']} — {ACTIVE_CLASS} — {export_date()}");ws.cell(1,1).font=Font(bold=True,color="FFFFFF",size=14);ws.cell(1,1).fill=PatternFill("solid",fgColor="164E86");ws.cell(1,1).alignment=Alignment(horizontal="center")
    heads=["№","ФИО ученика",*[f"{i}. {q} ({QUESTION_COUNTS[i-1]} ответа)" for i,q in enumerate(QUESTIONS,1)],"Всего выборов учеников"]
    for j,v in enumerate(heads,1):
        c=ws.cell(3,j,v);c.font=Font(bold=True,color="FFFFFF");c.fill=PatternFill("solid",fgColor="2563A6");c.alignment=Alignment(horizontal="center",wrap_text=True)
    for i,n in enumerate(STUDENTS,1):
        r=by.get(n);selected=[]
        if r:
            for qi,cell in enumerate(r[2:-1]):
                if QUESTION_MODES[qi]=="students":selected.extend(x.strip().split()[0] for x in cell.split(CHOICE_SEPARATOR) if x.strip())
        vals=[i,n,*([*r[2:-1]] if r else [""]*len(QUESTIONS)),len(set(selected)) if r else 0]
        for j,v in enumerate(vals,1):
            c=ws.cell(i+3,j,v);c.alignment=Alignment(wrap_text=True,vertical="center")
            if i%2==0:c.fill=PatternFill("solid",fgColor="F1F6FB")
    for col in range(1,total_cols+1):ws.column_dimensions[get_column_letter(col)].width=27 if col not in (1,2,total_cols) else (7 if col==1 else (27 if col==2 else 16))
    ws.freeze_panes="C4";ws.auto_filter.ref=f"A3:{get_column_letter(total_cols)}{len(STUDENTS)+3}"
    thin=Side(style="thin",color="D9E2EC")
    for row in ws.iter_rows(min_row=3,max_row=len(STUDENTS)+3,min_col=1,max_col=total_cols):
        for c in row:c.border=Border(left=thin,right=thin,top=thin,bottom=thin)
    for index,item in enumerate(stats["per_question"],1):
        sheet=wb.create_sheet(f"Вопрос {index}");sheet.append([f"{item['question']} — {ACTIVE_CLASS}"]);sheet.append(["Место","Ученик" if item["mode"]=="students" else "Вариант ответа","Получено выборов" if item["mode"]=="students" else "Количество ответов"])
        names=item["ranked"] if item["mode"]=="students" else item["ranked_options"]
        counts=item["counts"] if item["mode"]=="students" else item["option_counts"]
        for rank,name in enumerate(names,1):sheet.append([rank,name,counts[name]])
        sheet.freeze_panes="A3";sheet.auto_filter.ref=f"A2:C{len(STUDENTS)+2}";sheet.column_dimensions["A"].width=12;sheet.column_dimensions["B"].width=30;sheet.column_dimensions["C"].width=24
    common=wb.create_sheet("Общие результаты");common.append([f"Общие результаты — {ACTIVE_CLASS} — {ACTIVE_POLL['name']}"]);common.append(["Дата формирования",export_date()]);common.append(["Всего учеников",len(STUDENTS)]);common.append(["Прошли опрос",len(stats["done"])]);common.append(["Не прошли",len(stats["missing"])]);common.append(["Завершение, %",stats["completion"]]);common.append(["Анкет",len(rows)]);common.append(["Получено выборов",sum(stats["totals"].values())]);common.append(["Взаимных пар",len(stats["mutual"])]);common.append([])
    common.append(["№","Ученик","Всего получено",*[f"Выборов по вопросу {i+1}" for i,m in enumerate(QUESTION_MODES) if m=="students"]])
    for rank,student in enumerate(sorted(STUDENTS,key=lambda value:(-stats["totals"][value],STUDENTS.index(value))),1):common.append([rank,student,stats["totals"][student],*[stats["counts"][student][i] for i,m in enumerate(QUESTION_MODES) if m=="students"]])
    common.freeze_panes="A12";student_question_count=sum(mode=="students" for mode in QUESTION_MODES);common.auto_filter.ref=f"A11:{get_column_letter(3+student_question_count)}{11+len(STUDENTS)}"
    participants=wb.create_sheet("Участники");participants.append(["№","Ученик","Статус","Дата прохождения"])
    for index,student in enumerate(STUDENTS,1):participants.append([index,student,"Прошёл" if student in stats["done"] else "Не прошёл",by.get(student,[""])[0]])
    participants.freeze_panes="A2";participants.auto_filter.ref=f"A1:D{len(STUDENTS)+1}"
    summary=wb.create_sheet("Сводка");summary.append(["Показатель","Значение"]);summary.append(["Класс",ACTIVE_CLASS]);summary.append(["Опрос",ACTIVE_POLL["name"]]);summary.append(["Дата формирования",export_date()]);summary.append(["Всего учеников",len(STUDENTS)]);summary.append(["Прошли",len(stats["done"])]);summary.append(["Не прошли",len(stats["missing"])]);summary.append(["Завершение, %",stats["completion"]]);summary.append(["Анкет",len(rows)]);summary.append(["Всего получено выборов",sum(stats["totals"].values())]);summary.append(["Максимум у ученика",stats["max_total"]]);summary.append(["Ученик(и) с максимумом",", ".join(stats["most_selected"])]);summary.append(["Не получили выборов",", ".join(stats["zero"])]);summary.append(["Взаимных пар",len(stats["mutual"])]);summary.append(["Примечание","Количество выборов не является оценкой личных качеств ученика."]);summary.append([]);summary.append(["Вопрос","Ученик 1","Ученик 2"])
    for index,first,second in stats["mutual"]:summary.append([QUESTIONS[index],first,second])
    for sheet in wb.worksheets:
        for cell in sheet[1]:cell.font=Font(bold=True,color="FFFFFF",size=13);cell.fill=PatternFill("solid",fgColor="164E86");cell.alignment=Alignment(wrap_text=True)
        header_row=3 if sheet.title=="Ответы" else (2 if sheet.title.startswith("Вопрос ") else (10 if sheet.title=="Общие результаты" else (1 if sheet.title in ("Участники","Сводка") else 1)))
        if sheet.title=="Сводка":header_row=1
        if sheet.title=="Общие результаты":header_row=11
        for cell in sheet[header_row]:cell.font=Font(bold=True,color="FFFFFF");cell.fill=PatternFill("solid",fgColor="2563A6");cell.alignment=Alignment(wrap_text=True)
        for row_cells in sheet.iter_rows():
            for cell in row_cells:cell.alignment=Alignment(wrap_text=True,vertical="top")
    out=io.BytesIO();wb.save(out);return out.getvalue()

def zip_export_data():
    out=io.BytesIO();stem=export_stem()
    with zipfile.ZipFile(out,"w",zipfile.ZIP_DEFLATED) as archive:
        archive.writestr(f"{stem}_Ответы.csv",csv_export_bytes())
        archive.writestr(f"{stem}_Статистика.csv",summary_csv_bytes())
        archive.writestr(f"{stem}_Рейтинги_вопросы.csv",question_csv_bytes())
        archive.writestr(f"{stem}_Участники.csv",participants_csv_bytes())
        archive.writestr(f"{stem}_Взаимные_выборы.csv",mutual_csv_bytes())
        archive.writestr(f"{stem}.xlsx",xlsx_data())
    return out.getvalue()

def students_template_csv():
    out=io.StringIO(newline="");writer=csv.writer(out,delimiter=";",lineterminator="\r\n");writer.writerow(["Фамилия","Имя"])
    return out.getvalue().encode("utf-8-sig")

def read_csv_rows(data):
    text=data.decode("utf-8-sig")
    try:delimiter=csv.Sniffer().sniff(text.splitlines()[0],delimiters=";,\t").delimiter
    except csv.Error:delimiter=";"
    return list(csv.reader(io.StringIO(text),delimiter=delimiter))

def parse_students_csv(data,current=None):
    rows=read_csv_rows(data)
    if not rows:raise ValueError("CSV-файл пуст.")
    headers=[normalized_name(value) for value in rows[0]]
    if "фамилия" not in headers or "имя" not in headers:raise ValueError("В CSV должны быть столбцы «Фамилия» и «Имя» из шаблона.")
    surname_col=headers.index("фамилия");name_col=headers.index("имя");names=[];seen=set()
    for line,row in enumerate(rows[1:],2):
        if not row or not any(value.strip() for value in row):continue
        if max(surname_col,name_col)>=len(row):raise ValueError(f"В строке {line} не хватает данных.")
        surname=row[surname_col].strip();first=row[name_col].strip()
        if not surname or not first:raise ValueError(f"Заполните фамилию и имя в строке {line}.")
        full=f"{surname} {first}".strip()
        if len(full)>120:raise ValueError(f"Имя в строке {line} слишком длинное.")
        key=normalized_name(full)
        if key in seen:raise ValueError(f"В CSV повторяется ученик в строке {line}.")
        seen.add(key);names.append(full)
    if not names:raise ValueError("В CSV нет ни одного ученика.")
    existing=list(current or []);existing_keys={normalized_name(value) for value in existing}
    added=[name for name in names if normalized_name(name) not in existing_keys]
    skipped=len(names)-len(added)
    return existing+added,len(added),skipped

def parse_results_upload(data,filename):
    suffix=os.path.splitext(filename)[1].casefold()
    if suffix==".csv":
        rows=read_csv_rows(data)
        expected=["Дата и время","Ученик",*[f"{question} ({QUESTION_COUNTS[i]} выбора)" for i,question in enumerate(QUESTIONS)],"IP"]
        if not rows or [value.strip() for value in rows[0]]!=expected:raise ValueError("Заголовки CSV не соответствуют выбранному опросу. Загрузите CSV, скачанный из его результатов.")
        records=rows[1:]
        parsed=[]
        for line,row in enumerate(records,2):
            if not row or not any(value.strip() for value in row):continue
            if len(row)<len(expected):raise ValueError(f"В строке {line} не все столбцы.")
            timestamp,typed=row[0].strip(),row[1].strip();answer_cells=row[2:2+len(QUESTIONS)]
            parsed.append((timestamp,typed,answer_cells))
    elif suffix==".xlsx":
        try:
            from openpyxl import load_workbook
            workbook=load_workbook(io.BytesIO(data),read_only=True,data_only=True)
        except ImportError as exc:raise ValueError("Для импорта Excel установите openpyxl командой pip install -r requirements.txt.") from exc
        except Exception as exc:raise ValueError("Не удалось открыть Excel-файл. Загрузите .xlsx, скачанный из результатов опроса.") from exc
        sheet=workbook[workbook.sheetnames[0]]
        expected=["№","ФИО ученика",*[f"{i}. {question} ({QUESTION_COUNTS[i-1]} ответа)" for i,question in enumerate(QUESTIONS,1)],"Всего выборов учеников"]
        headers=[str(sheet.cell(3,col).value or "").strip() for col in range(1,len(expected)+1)]
        if headers!=expected:workbook.close();raise ValueError("Заголовки Excel не соответствуют выбранному опросу. Загрузите файл, скачанный из его результатов.")
        parsed=[]
        for line in range(4,sheet.max_row+1):
            typed=str(sheet.cell(line,2).value or "").strip()
            if not typed:continue
            answer_cells=[str(sheet.cell(line,col).value or "").strip() for col in range(3,3+len(QUESTIONS))]
            if not any(answer_cells):continue
            parsed.append(("",typed,answer_cells))
        workbook.close()
    else:raise ValueError("Выберите файл .csv или .xlsx.")
    if not parsed:raise ValueError("В файле не найдено ни одной заполненной анкеты.")
    imported=[];seen=set()
    for line,(timestamp,typed,cells) in enumerate(parsed,2):
        student=find_student(typed)
        if not student:raise ValueError(f"Ученик «{typed}» не найден в списке класса {ACTIVE_CLASS}.")
        key=normalized_name(student)
        if key in seen:raise ValueError(f"Анкета ученика «{student}» встречается в файле повторно.")
        seen.add(key)
        answers=[[value.strip() for value in cell.split(CHOICE_SEPARATOR) if value.strip()] if cell.strip() else [] for cell in cells]
        error=validate(student,answers)
        if error:raise ValueError(f"Анкета «{student}» не прошла проверку: {error}")
        imported.append([timestamp or datetime.now().strftime("%Y-%m-%d %H:%M:%S"),student,*[CHOICE_SEPARATOR.join(group) for group in answers],"import"])
    return imported

def admin_login_page(error=""):
    msg = f'<div class="banner err">{e(error)}</div>' if error else ""
    body = f'''<main class="wrap narrow"><section class="card"><h1>Вход учителя</h1><p class="hint">Панель управления социометрическим опросом</p>{msg}
<form method="post" action="/admin/login"><div class="field"><label>Логин</label><input name="username" required autocomplete="username"></div>
<div class="field"><label>Пароль</label><input name="password" type="password" required autocomplete="current-password"></div>
<button class="full">Войти</button></form></section></main>
<style>input{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;font:inherit}}</style>'''
    return page("Вход администратора", body)

def admin_setup_page(error=""):
    msg = f'<div class="banner err">{e(error)}</div>' if error else ""
    body = f'''<main class="wrap narrow"><section class="card"><h1>Первоначальная настройка</h1><p class="hint">Создайте учётную запись администратора. Пароль будет сохранён в базе в виде PBKDF2-хеша.</p>{msg}
<form method="post" action="/admin/setup"><div class="field"><label>Логин</label><input name="username" minlength="3" maxlength="64" required autocomplete="username"></div>
<div class="field"><label>Пароль (не менее 12 символов)</label><input name="password" type="password" minlength="12" required autocomplete="new-password"></div>
<div class="field"><label>Повторите пароль</label><input name="confirm" type="password" minlength="12" required autocomplete="new-password"></div><button class="full">Создать учётную запись</button></form></section></main>
<style>input{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;font:inherit}}</style>'''
    return page("Первоначальная настройка", body)

def settings_page(message="",kind="ok"):
    alert = f'<div class="banner {kind}">{e(message)}</div>' if message else ""
    body = f'''<main class="wrap narrow"><section class="card"><h1>Настройки</h1>{alert}<p>Смена пароля администратора</p>
<form method="post" action="/admin/password"><div class="field"><label>Текущий пароль</label><input name="current" type="password" required autocomplete="current-password"></div>
<div class="field"><label>Новый пароль (не менее 12 символов)</label><input name="password" type="password" minlength="12" required autocomplete="new-password"></div>
<div class="field"><label>Повторите новый пароль</label><input name="confirm" type="password" minlength="12" required autocomplete="new-password"></div><button>Сменить пароль</button></form>
<section class="field"><h2>Резервная копия</h2><p>Копия включает базы SQLite, классы, списки учеников и настройки опросов.</p><a class="btn" href="/admin/backup">Скачать резервную копию</a></section>
<section class="field"><h2>Восстановление</h2><p class="banner err">Восстановление заменит текущие базы, результаты, списки учеников и настройки файлами из копии. Текущие данные могут быть потеряны.</p><form method="post" action="/admin/restore" enctype="multipart/form-data" onsubmit="return confirm('Восстановить данные из резервной копии? Текущие базы, результаты, классы, списки учеников и настройки будут заменены.')"><label for="backup-file">Архив резервной копии (.zip)</label><input id="backup-file" type="file" name="file" accept=".zip,application/zip" required><button class="small">Восстановить из копии</button></form></section>
<div class="nav"><a class="btn" href="/admin">К панели</a></div></section></main>
<style>input{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;font:inherit}}</style>'''
    return page("Настройки", body)

def questions_admin_page(message="",kind="ok"):
    alert=f'<div class="banner {kind}">{e(message)}</div>' if message else ""
    fields="".join(f'''<fieldset class="field question-config"><legend>Вопрос {i}</legend><label for="q{i}">Текст вопроса</label><input id="q{i}" name="q{i}" value="{e(q)}" maxlength="250" required>
<label for="mode{i}">Варианты ответов</label><select id="mode{i}" name="mode{i}" class="mode-select"><option value="students" {"selected" if QUESTION_MODES[i-1]=="students" else ""}>Ученики выбранного класса</option><option value="custom" {"selected" if QUESTION_MODES[i-1]=="custom" else ""}>Свои варианты ответа</option></select>
<div class="custom-options" {"hidden" if QUESTION_MODES[i-1]!="custom" else ""}><label for="options{i}">Варианты (по одному в строке)</label><textarea id="options{i}" name="options{i}" rows="4">{e(chr(10).join(QUESTION_OPTIONS[i-1]))}</textarea></div>
<label for="count{i}">Сколько ответов можно выбрать</label><input id="count{i}" name="count{i}" type="number" min="1" max="10" value="{QUESTION_COUNTS[i-1]}" required></fieldset>''' for i,q in enumerate(QUESTIONS,1))
    body=f'''<main class="wrap narrow"><section class="card"><h1>Вопросы: {e(ACTIVE_POLL['name'])}</h1><p class="hint">Настройте варианты и количество ответов отдельно для каждого вопроса. В режиме учеников используется список выбранного класса.</p>{alert}
<form method="post" action="/admin/questions"><input type="hidden" name="poll_id" value="{e(ACTIVE_POLL_ID)}">{fields}<div class="field"><label for="new_question">Добавить новый вопрос</label><input id="new_question" name="new_question" maxlength="250" placeholder="Новая формулировка (необязательно)"></div><p class="muted">Для вариантов учеников сумма выборов не должна превышать число одноклассников без учёта отвечающего. Свои варианты запишите каждый с новой строки.</p><p class="muted">Изменения применяются к новым анкетам. Для повторного прохождения сбросьте результаты опроса.</p><button>Сохранить вопросы</button> <a class="btn" href="/admin">К панели</a></form></section></main>
<style>input,select,textarea{{width:100%;padding:12px;border:1px solid #bdcbd9;border-radius:10px;font:inherit;background:white}}.question-config{{min-width:0}}.question-config legend{{font-weight:800;color:#17416b;padding:0 6px}}.question-config label{{margin-top:12px}}[hidden]{{display:none!important}}</style><script>document.querySelectorAll('.question-config').forEach(card=>{{const select=card.querySelector('.mode-select'),options=card.querySelector('.custom-options');select.addEventListener('change',()=>options.hidden=select.value!=='custom')}});</script>'''
    return page("Вопросы опроса",body)

def roster_for_class(class_name):
    safe=hashlib.sha256(class_name.encode("utf-8")).hexdigest()[:16];path=f"students_{safe}.json"
    if class_name==ACTIVE_CLASS:return list(STUDENTS)
    if not os.path.exists(path):return []
    with open(path,encoding="utf-8") as f:return json.load(f)

def poll_response_count(poll):
    path=poll_db_path(poll["id"],poll["class"])
    if not os.path.exists(path):return 0
    with closing(sqlite3.connect(path)) as conn:
        try:return conn.execute("SELECT COUNT(*) FROM responses").fetchone()[0]
        except sqlite3.OperationalError:return 0

def polls_admin_page(message=""):
    polls=load_polls();classes=load_classes()
    rows=[]
    for poll in polls:
        count=poll_response_count(poll);status="Главная ссылка" if poll["id"]==ACTIVE_POLL_ID else "По отдельной ссылке"
        rows.append(f'''<tr><td><b>{e(poll['name'])}</b><br><span class="muted">{e(status)}</span></td><td>{e(poll['class'])}</td><td>{count}</td><td><a class="btn" href="/survey/{quote(poll['id'])}">Ссылка ученикам</a><form method="post" action="/admin/polls/select" class="inline"><input type="hidden" name="id" value="{e(poll['id'])}"><button>{"Открыть" if poll['id']!=ACTIVE_POLL_ID else "Выбран"}</button></form>
<form method="post" action="/admin/polls/delete" class="inline" onsubmit="return confirm('Удалить опрос {e(poll['name'])} и {count} анкет? Это нельзя отменить.')"><input type="hidden" name="id" value="{e(poll['id'])}"><button class="small">Удалить</button></form></td></tr>''')
    options="".join(f'<option value="{e(name)}" {"selected" if name==ACTIVE_CLASS else ""}>{e(name)}</option>' for name in classes)
    alert=f'<div class="banner ok">{e(message)}</div>' if message else ""
    body=f'''<main class="wrap"><section class="card"><div class="nav" style="justify-content:space-between"><h1>Опросы</h1><a class="btn" href="/admin">К панели</a></div>{alert}
<p class="hint">У каждого опроса свои вопросы, класс и отдельные ответы. Ученикам можно отправить ссылку на конкретный опрос; для входа потребуется общий код этого класса. Кнопка «Открыть» выбирает опрос для общей ссылки на главной странице.</p>
<div class="table-wrap"><table><tr><th>Опрос</th><th>Класс</th><th>Анкет</th><th>Действия</th></tr>{''.join(rows)}</table></div>
<h2>Создать опрос</h2><form method="post" action="/admin/polls/add"><div class="field"><label>Название</label><input name="name" maxlength="80" required placeholder="Например, Выбор команды"></div><div class="field"><label>Класс</label><select name="class">{options}</select></div><p class="muted">Новый опрос получит копию вопросов выбранного опроса «{e(ACTIVE_POLL['name'])}».</p><button>Создать и открыть</button></form></section></main>
<style>input,select{{width:100%;padding:10px;border:1px solid #bdcbd9;border-radius:9px;font:inherit}}.inline{{display:inline-flex;margin:3px}}</style>'''
    return page("Опросы",body)

def admin_page(message=""):
    classes = load_classes()
    student_total = sum(len(roster_for_class(name)) for name in classes)
    completed_total=len(load_rows())
    response_total=sum(poll_response_count(poll) for poll in load_polls())
    cards = []
    for name in classes:
        roster=roster_for_class(name);responses=sum(poll_response_count(poll) for poll in load_polls() if poll["class"]==name)
        cards.append(f'''<tr><td><b>{e(name)}</b></td><td>{len(roster)}</td><td>{responses} анкет</td><td>
<div class="class-actions"><form method="post" action="/admin/classes/select" class="inline"><input type="hidden" name="class" value="{e(name)}"><button>Ученики</button></form><a class="btn" href="/admin/accounts?class={quote(name)}">Учётные записи</a><a class="btn" href="/admin/results/import?class={quote(name)}">Импорт результатов</a><a class="btn" href="/admin/polls">Опросы</a>
<form method="post" action="/admin/classes/rename" class="inline rename-form"><input type="hidden" name="old" value="{e(name)}"><input name="new" aria-label="Новое название" placeholder="Новое название" required><button class="secondary">Переименовать</button></form>
<form method="post" action="/admin/classes/delete" class="inline" onsubmit="return confirm('Удалить класс {e(name)} и его список учеников? Будет удалено {responses} анкет. Восстановить данные нельзя.')"><input type="hidden" name="class" value="{e(name)}"><button class="small">Удалить</button></form></div></td></tr>''')
    alert = f'<div class="banner ok">{e(message)}</div>' if message else ""
    incomplete_total=max(0,len(STUDENTS)-completed_total)
    body = f'''<main class="wrap admin-dashboard"><section class="card"><div class="nav" style="justify-content:space-between"><div><h1>Панель администратора</h1><p class="hint">Управление классами и проведением опроса</p></div><a class="btn" href="/admin/logout">Выйти</a></div>
<nav class="nav"><a class="btn" href="/admin">Главная</a><a class="btn" href="#classes">Классы</a><a class="btn" href="/admin/students">Ученики</a><a class="btn" href="/admin/accounts">Учётные записи</a><a class="btn" href="/admin/questions">Вопросы</a><a class="btn" href="/admin/polls">Опросы</a><a class="btn" href="/results">Результаты</a><a class="btn" href="/admin/settings">Настройки</a></nav>{alert}
<div class="grid"><div class="stat"><b>Классов</b><h2>{len(classes)}</h2></div><div class="stat"><b>Учеников</b><h2>{student_total}</h2></div><div class="stat"><b>Прошли активный опрос</b><h2>{completed_total}</h2></div><div class="stat"><b>Не прошли активный опрос</b><h2>{incomplete_total}</h2></div><div class="stat"><b>Анкет по всем опросам</b><h2>{response_total}</h2></div></div>
<h2 id="classes">Классы</h2><div class="table-wrap"><table><tr><th>Класс</th><th>Учеников</th><th>Анкет по всем опросам</th><th>Действия</th></tr>{''.join(cards)}</table></div>
<form method="post" action="/admin/classes/add" enctype="multipart/form-data" class="class-create-form"><div><label for="new-class-name">Название класса</label><input id="new-class-name" name="class" placeholder="Например, 8Б" required></div><div><label for="new-class-roster">CSV со списком учеников (необязательно)</label><input id="new-class-roster" type="file" name="file" accept=".csv,text/csv"></div><div class="form-actions"><button>Создать класс</button><a class="btn secondary" href="/admin/students/template.csv">Шаблон CSV</a></div></form>
<style>.admin-dashboard{{width:min(100%,1800px);max-width:none;margin-inline:auto}}.admin-dashboard>.card{{padding:clamp(18px,2vw,34px)}}.admin-dashboard .grid{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(180px,100%),1fr));gap:12px}}.admin-dashboard .stat{{margin:0;min-width:0}}.admin-dashboard .table-wrap{{border-radius:12px}}.admin-dashboard table{{min-width:820px}}.admin-dashboard td:last-child{{min-width:560px}}.class-actions{{display:flex;align-items:center;gap:8px;flex-wrap:wrap;padding:3px}}.class-actions form{{margin:0}}.class-actions .rename-form input{{width:180px}}.admin-dashboard .inline{{display:inline-flex;align-items:center;gap:8px;vertical-align:middle;margin:0;flex-wrap:wrap}}.admin-dashboard .inline input,.admin-dashboard .class-create-form input:not([type=file]){{padding:10px;border:1px solid #bdcbd9;border-radius:9px;font:inherit;max-width:220px}}.admin-dashboard input[type=file]{{width:min(100%,340px);max-width:340px;padding:8px;background:#f7fbff;border:1px solid #d8e8f6;border-radius:9px}}.class-create-form{{display:grid;grid-template-columns:minmax(180px,240px) minmax(260px,1fr) auto;align-items:end;gap:14px;margin:20px 0 4px;padding:16px;background:#f6faff;border:1px solid #d8e8f6;border-radius:14px}}.class-create-form label{{display:block;min-height:2.6em;margin-bottom:7px;font-weight:700}}.class-create-form .form-actions{{display:flex;align-items:center;gap:8px;flex-wrap:wrap}}.admin-dashboard .secondary{{background:#2563a6}}.admin-dashboard>section+section{{margin-top:18px}}@media(min-width:1500px){{.admin-dashboard{{width:min(96vw,1900px)}}}}@media(max-width:800px){{.admin-dashboard .class-create-form{{grid-template-columns:1fr}}.admin-dashboard .class-create-form label{{min-height:0}}.admin-dashboard .class-actions{{align-items:stretch}}.admin-dashboard .class-actions>*{{max-width:100%}}.admin-dashboard .inline{{flex-wrap:wrap}}.admin-dashboard td,.admin-dashboard th{{padding:7px;font-size:13px}}.admin-dashboard nav.nav{{position:relative}}.admin-dashboard .nav .btn{{padding:9px 12px}}}}</style>
</section><section class="card"><h2>Активный опрос: {e(ACTIVE_POLL['name'])} — {e(ACTIVE_CLASS)}</h2><p>Состояние: <b>{len(load_rows())} из {len(STUDENTS)} ответили</b></p><div class="nav"><a class="btn" href="/">Открыть опрос</a><a class="btn" href="/admin/polls">Все опросы</a><a class="btn" href="/admin/questions">Вопросы</a><a class="btn" href="/results">Результаты и ответы</a><a class="btn" href="/download.xlsx">Скачать Excel</a></div>
<form method="post" action="/admin/reset" onsubmit="return confirm('ВНИМАНИЕ. Удалить ответы опроса {e(ACTIVE_POLL['name'])} для класса {e(ACTIVE_CLASS)}? Это освободит анкеты для повторного прохождения.')"><p>Сброс удалит только ответы этого опроса. Список учеников и остальные опросы сохранятся.</p><button class="small">Сбросить результаты</button></form></section></main>'''
    return page("Панель администратора", body)

def students_admin_page(message=""):
    alert = f'<div class="banner ok">{e(message)}</div>' if message else ""
    classes=load_classes();rows=[]
    for name in STUDENTS:
        options="".join(f'<option value="{e(cl)}">{e(cl)}</option>' for cl in classes if cl!=ACTIVE_CLASS)
        move=f'<form method="post" action="/admin/students/move" class="inline"><input type="hidden" name="student" value="{e(name)}"><select name="class" required>{options}</select><button class="secondary">Перенести</button></form>' if options else ""
        rows.append(f'''<tr><td><form method="post" action="/admin/students/edit" class="inline"><input type="hidden" name="old" value="{e(name)}"><input name="new" value="{e(name)}" required><button>Сохранить</button></form></td><td>{move}</td><td><form method="post" action="/admin/students/delete" onsubmit="return confirm('Удалить ученика {e(name)} и его ответ?')"><input type="hidden" name="student" value="{e(name)}"><button class="small">Удалить</button></form></td></tr>''')
    body = f'''<main class="wrap narrow"><section class="card"><h1>Ученики — {e(ACTIVE_CLASS)}</h1><p class="hint">Один ученик на строку. Сохранение списка не удаляет имеющиеся ответы.</p>{alert}
<div class="table-wrap"><table><tr><th>Ученик</th><th>Перенос в класс</th><th></th></tr>{''.join(rows)}</table></div>
<h2>Импорт списка из CSV</h2><p class="muted">Шаблон содержит столбцы «Фамилия» и «Имя». Новые записи добавятся в класс; уже существующие ученики и ответы сохранятся, повторы будут пропущены.</p><div class="nav"><a class="btn secondary" href="/admin/students/template.csv">Скачать шаблон CSV</a></div><form method="post" action="/admin/students/import" enctype="multipart/form-data"><div class="field"><label for="roster-file">CSV-файл со списком учеников класса {e(ACTIVE_CLASS)}</label><input id="roster-file" type="file" name="file" accept=".csv,text/csv" required></div><button>Импортировать учеников</button></form>
<h2>Добавить ученика</h2><form method="post" action="/admin/students/add" class="nav"><input name="name" placeholder="Фамилия Имя" required><button>Добавить</button></form><div class="nav"><a class="btn" href="/admin">К панели</a></div></section></main>
<style>.inline{{display:flex;gap:5px}}input,select{{padding:9px;border:1px solid #bdcbd9;border-radius:9px;font:inherit}}.inline input{{min-width:180px}}</style>'''
    return page("Ученики", body)

def accounts_admin_page(class_name=None,message="",kind="ok"):
    classes=load_classes();class_name=class_name if class_name in classes else ACTIVE_CLASS
    options="".join(f'<option value="{e(name)}" {"selected" if name==class_name else ""}>{e(name)}</option>' for name in classes)
    alert=f'<div class="banner {kind}">{e(message)}</div>' if message else ""
    rows=[]
    for student in roster_for_class(class_name):
        account=student_account(class_name,student)
        if not account:
            login="—";status="Не создана";actions="—"
        else:
            login=e(account["username"])
            status="Заблокирована" if account["blocked"] else ("Требуется сменить временный пароль" if account["must_change"] else "Активна")
            block_text="Разблокировать" if account["blocked"] else "Заблокировать"
            block_form=f'<form method="post" action="/admin/accounts/toggle" class="inline"><input type="hidden" name="class" value="{e(class_name)}"><input type="hidden" name="student" value="{e(student)}"><input type="hidden" name="blocked" value="{0 if account["blocked"] else 1}"><button class="secondary">{block_text}</button></form>'
            reset_form=f'<form method="post" action="/admin/accounts/reset" class="inline" onsubmit="return confirm(\'Создать новый временный пароль для {e(student)}? Старый перестанет работать.\')"><input type="hidden" name="class" value="{e(class_name)}"><input type="hidden" name="student" value="{e(student)}"><button class="small">Сбросить пароль</button></form>'
            actions=block_form+reset_form
        rows.append(f'<tr><td>{e(student)}</td><td>{login}</td><td>{e(status)}</td><td>{actions}</td></tr>')
    body=f'''<main class="wrap"><section class="card"><div class="nav" style="justify-content:space-between"><h1>Учётные записи учеников</h1><a class="btn" href="/admin">К панели</a></div>{alert}
<form method="get" action="/admin/accounts" class="nav"><label for="accounts-class">Класс</label><select id="accounts-class" name="class">{options}</select><button>Показать</button></form>
<p class="hint">Для учеников без учётной записи можно сгенерировать логин и временный пароль. Пароль показывается только один раз в скачиваемом CSV-файле; в базе хранится только его хеш. При первом входе ученик задаёт личный пароль.</p>
<form method="post" action="/admin/accounts/generate" onsubmit="return confirm('Создать учётные записи для учеников класса {e(class_name)}, у которых их ещё нет?')"><input type="hidden" name="class" value="{e(class_name)}"><button>Создать учётные записи и скачать пароли</button></form>
<div class="table-wrap"><table><tr><th>Ученик</th><th>Логин</th><th>Статус</th><th>Действия</th></tr>{''.join(rows) or '<tr><td colspan="4">В классе пока нет учеников.</td></tr>'}</table></div></section></main>
<style>select{{padding:10px;border:1px solid #bdcbd9;border-radius:9px;font:inherit}}.inline{{display:inline-flex;align-items:center;gap:8px;margin:3px;flex-wrap:wrap}}.table-wrap table{{min-width:680px}}.table-wrap td{{vertical-align:middle}}</style>'''
    return page("Учётные записи учеников",body)

def credentials_csv(class_name,records):
    out=io.StringIO(newline="");writer=csv.writer(out,delimiter=";",lineterminator="\r\n")
    writer.writerow(["Класс","Ученик","Логин","Временный пароль"])
    for student,username,password in records:writer.writerow([class_name,student,username,password])
    return out.getvalue().encode("utf-8-sig")

def results_import_page(class_name,message="",kind="ok"):
    related=[poll for poll in load_polls() if poll["class"]==class_name]
    alert=f'<div class="banner {kind}">{e(message)}</div>' if message else ""
    forms=[]
    for poll in related:
        count=poll_response_count(poll)
        forms.append(f'''<section class="field"><h2>{e(poll['name'])}</h2><p class="muted">Сейчас сохранено анкет: {count}. Файл должен быть экспортирован из этого опроса.</p>
<form method="post" action="/admin/results/import" enctype="multipart/form-data" onsubmit="return confirm('Заменить все {count} текущих анкет опроса «{e(poll['name'])}» данными из файла? Это действие нельзя отменить.')"><input type="hidden" name="poll_id" value="{e(poll['id'])}"><label>Файл результатов CSV или Excel (.csv, .xlsx)</label><input type="file" name="file" accept=".csv,.xlsx,text/csv,application/vnd.openxmlformats-officedocument.spreadsheetml.sheet" required><button class="small">Импортировать результаты</button></form></section>''')
    if not related:forms.append('<p class="muted">Для этого класса пока нет опросов. Сначала создайте опрос в разделе «Опросы».</p>')
    body=f'''<main class="wrap"><section class="card"><div class="nav" style="justify-content:space-between"><h1>Импорт результатов — класс {e(class_name)}</h1><a class="btn" href="/admin">К панели</a></div>{alert}<p class="hint">Импорт заменяет все ответы только выбранного опроса. Список учеников и результаты других опросов не меняются. Можно загрузить CSV или Excel, ранее скачанный из результатов этого опроса.</p>{''.join(forms)}</section></main>
<style>input[type=file]{{display:block;width:100%;padding:10px;border:1px solid #bdcbd9;border-radius:9px;background:white;margin:8px 0 12px}}.field h2{{margin-bottom:4px}}</style>'''
    return page("Импорт результатов",body)

def class_status_page():
    rows=load_rows();answered={r[1] for r in rows};missing=[n for n in STUDENTS if n not in answered]
    pct=round(100*len(answered)/len(STUDENTS)) if STUDENTS else 0
    body=f'''<main class="wrap"><section class="card"><h1>Состояние опроса — {e(ACTIVE_CLASS)}</h1><div class="grid"><div class="stat"><b>Всего учеников</b><h2>{len(STUDENTS)}</h2></div><div class="stat"><b>Прошли</b><h2>{len(answered)}</h2></div><div class="stat"><b>Не прошли</b><h2>{len(missing)}</h2></div><div class="stat"><b>Завершение</b><h2>{pct}%</h2></div></div><div class="nav"><a class="btn" href="/admin">Панель</a><a class="btn" href="/admin/students">Ученики</a><a class="btn" href="/results">Результаты</a></div></section>
<section class="card"><h2>Ответившие</h2><p>{', '.join(map(e, sorted(answered))) if answered else 'Пока никто не ответил.'}</p></section><section class="card"><h2>Не ответили</h2><p>{', '.join(map(e, missing)) if missing else 'Все ученики прошли опрос.'}</p></section></main>'''
    return page("Состояние опроса",body)

class Handler(BaseHTTPRequestHandler):
    def send_data(self,data,ctype,filename=None,status=200):
        self.send_response(status);self.send_header("Content-Type",ctype)
        if filename:
            fallback=filename.encode("ascii","ignore").decode() or "download"
            self.send_header("Content-Disposition",f"attachment; filename=\"{fallback}\"; filename*=UTF-8''{quote(filename)}")
        self.send_header("Content-Length",str(len(data)));self.end_headers();self.wfile.write(data)
    def send_page(self,s,status=200):self.send_data(s.encode("utf-8"),"text/html; charset=utf-8",status=status)
    def form(self):
        n=int(self.headers.get("Content-Length","0"));self.uploads={};self.upload_error=False;self.form_error=False
        if n>MAX_UPLOAD_BYTES:
            self.upload_error=True;self.send_error(413,"Запрос превышает максимальный размер 128 МБ.");self.close_connection=True;return {}
        raw=self.rfile.read(n);content_type=self.headers.get("Content-Type","")
        if content_type.casefold().startswith("multipart/form-data"):
            message=BytesParser(policy=email_policy).parsebytes((f"Content-Type: {content_type}\r\nMIME-Version: 1.0\r\n\r\n".encode("ascii")+raw))
            fields={}
            if message.is_multipart():
                for part in message.iter_parts():
                    name=part.get_param("name",header="content-disposition")
                    if not name:continue
                    payload=part.get_payload(decode=True) or b"";filename=part.get_filename()
                    if filename:self.uploads[name]={"filename":filename,"data":payload}
                    else:
                        charset=part.get_content_charset() or "utf-8"
                        fields.setdefault(name,[]).append(payload.decode(charset,errors="replace"))
            return fields
        if content_type.casefold().startswith("application/json"):
            try:data=json.loads(raw.decode("utf-8"))
            except (UnicodeDecodeError,json.JSONDecodeError):self.form_error=True;return {}
            return {key:[value if isinstance(value,str) else json.dumps(value,ensure_ascii=False,separators=(",",":"))] for key,value in data.items()} if isinstance(data,dict) else {}
        return parse_qs(raw.decode("utf-8"),keep_blank_values=True)
    def do_GET(self):
        p=urlparse(self.path).path
        if p=="/healthz":
            try:
                ensure_db()
                with db_connection() as conn:conn.execute("SELECT 1").fetchone()
                self.send_data(b"ok","text/plain; charset=utf-8")
            except sqlite3.Error:self.send_error(503,"Database unavailable")
        elif p=="/":
            self.send_page(home_page())
        elif p=="/open-poll":
            query=parse_qs(urlparse(self.path).query);class_name=query.get("class",[""])[0];poll_id=query.get("poll_id",[""])[0];poll=get_poll(poll_id)
            if class_name not in load_classes() or not poll or poll["class"]!=class_name:self.send_page(home_page("Выберите опрос, который относится к указанному классу."),400)
            else:self.send_response(303);self.send_header("Location",f"/survey/{quote(poll_id)}");self.end_headers()
        elif p=="/student/login" or p=="/student/change-password" or p.startswith("/survey/"):
            if p.startswith("/survey/"):
                poll_id=p.rsplit("/",1)[-1]
                if not get_poll(poll_id):self.send_error(404);return
                activate_poll(poll_id,persist=False)
            else:
                poll_id=parse_qs(urlparse(self.path).query).get("poll",[None])[0]
                if poll_id and get_poll(poll_id):activate_poll(poll_id,persist=False)
                else:activate_poll(load_active_poll()["id"])
            student=student_identity(self)
            if not student:self.send_page(student_login_page())
            elif student_account(ACTIVE_CLASS,student)["must_change"]:self.send_page(student_password_page(student))
            elif p=="/student/change-password":self.send_response(303);self.send_header("Location",f"/survey/{quote(ACTIVE_POLL_ID)}");self.end_headers()
            elif any(r[1]==student for r in load_rows()):self.send_page(student_done_page(student))
            elif not has_draft(student):self.send_page(student_start_page(student))
            else:self.send_page(survey_page(student=student,draft=load_draft(student)))
        elif p=="/student/logout":
            self.send_response(303);self.send_header("Set-Cookie",f"sociometry_student={cookie_attrs(0)}");self.send_header("Location","/");self.end_headers()
        elif p=="/admin/setup":self.send_page(admin_login_page() if admin_exists() else admin_setup_page())
        elif p=="/admin/login":self.send_page(admin_login_page() if admin_exists() else admin_setup_page())
        elif p=="/admin/logout":
            self.send_response(303);self.send_header("Set-Cookie",f"sociometry_admin={cookie_attrs(0)}");self.send_header("Location","/admin/login");self.end_headers()
        elif p.startswith("/admin") and not valid_session(self):
            self.send_response(303);self.send_header("Location","/admin/login");self.end_headers()
        elif p=="/admin":
            activate_poll(load_active_poll()["id"]);self.send_page(admin_page())
        elif p=="/admin/students":self.send_page(students_admin_page())
        elif p=="/admin/accounts":
            class_name=parse_qs(urlparse(self.path).query).get("class",[ACTIVE_CLASS])[0]
            if class_name in load_classes():self.send_page(accounts_admin_page(class_name))
            else:self.send_error(404)
        elif p=="/admin/students/template.csv":self.send_data(students_template_csv(),"text/csv; charset=utf-8-sig","Шаблон_учеников.csv")
        elif p=="/admin/results/import":
            class_name=parse_qs(urlparse(self.path).query).get("class",[""])[0]
            if class_name in load_classes():self.send_page(results_import_page(class_name))
            else:self.send_error(404)
        elif p=="/admin/questions":
            activate_poll(load_active_poll()["id"]);self.send_page(questions_admin_page())
        elif p=="/admin/backup":
            try:self.send_data(create_database_backup(),"application/zip","sociometry_backup.zip")
            except (OSError,sqlite3.Error) as exc:self.send_page(settings_page(f"Не удалось создать резервную копию: {exc}","err"),500)
        elif p=="/admin/settings":self.send_page(settings_page())
        elif p=="/admin/polls":
            activate_poll(load_active_poll()["id"]);self.send_page(polls_admin_page())
        elif p=="/admin/poll-status":
            wanted=parse_qs(urlparse(self.path).query).get("class",[ACTIVE_CLASS])[0]
            poll=next((poll for poll in load_polls() if poll["class"]==wanted),None)
            if poll:activate_poll(poll["id"]);self.send_page(class_status_page())
            else:self.send_error(404)
        elif p=="/results":
            if require_auth(self):
                query=parse_qs(urlparse(self.path).query)
                if activate_results_selection(query):
                    question=query.get("question",["all"])[0]
                    if question!="all" and (not question.isdigit() or not 1<=int(question)<=len(QUESTIONS)):question="all"
                    self.send_page(results_page(selected_question=question))
                else:self.send_page(page("Статистика","<main class='wrap'><section class='card'>Для выбранного класса нет опросов.</section></main>"),404)
        elif p=="/download.csv":
            if require_auth(self):
                query=parse_qs(urlparse(self.path).query)
                if not activate_results_selection(query):self.send_error(404);return
                self.send_data(csv_export_bytes(),"text/csv; charset=utf-8-sig",export_stem("Ответы")+".csv")
        elif p=="/download.xlsx":
            if require_auth(self):
                query=parse_qs(urlparse(self.path).query)
                if not activate_results_selection(query):self.send_error(404);return
                try:self.send_data(xlsx_data(),"application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",export_stem("Результаты_социометрии")+".xlsx")
                except ImportError:self.send_page(page("Ошибка","<main class='card'>Установите openpyxl: pip install -r requirements.txt</main>"),500)
        elif p=="/download.zip":
            if require_auth(self):
                query=parse_qs(urlparse(self.path).query)
                if not activate_results_selection(query):self.send_error(404);return
                try:self.send_data(zip_export_data(),"application/zip",export_stem("Результаты_социометрии")+".zip")
                except ImportError:self.send_page(page("Ошибка","<main class='card'>Установите openpyxl: pip install -r requirements.txt</main>"),500)
        else:self.send_error(404)
    def do_POST(self):
        p=urlparse(self.path).path;f=self.form()
        if getattr(self,"upload_error",False):return
        if getattr(self,"form_error",False):self.send_error(400,"Некорректные данные формы.");return
        if p=="/admin/setup":
            user=f.get("username",[""])[0].strip();password=f.get("password",[""])[0];confirm=f.get("confirm",[""])[0]
            if admin_exists():self.send_page(admin_login_page("Учётная запись уже создана."),409)
            elif len(user)<3 or len(user)>64 or len(password)<12 or password!=confirm:self.send_page(admin_setup_page("Проверьте логин, длину пароля и совпадение паролей."),400)
            else:
                store_admin(user,password);self.send_response(303);self.send_header("Set-Cookie",f"sociometry_admin={session_token()}{cookie_attrs(28800)}");self.send_header("Location","/admin");self.end_headers()
        elif p=="/admin/login":
            user=f.get("username",[""])[0];password=f.get("password",[""])[0]
            if verify_admin(user,password):
                self.send_response(303);self.send_header("Set-Cookie",f"sociometry_admin={session_token()}{cookie_attrs(28800)}");self.send_header("Location","/admin");self.end_headers()
            else:self.send_page(admin_login_page("Неверный логин или пароль."),401)
        elif p.startswith("/admin/") and not valid_session(self):
            self.send_response(303);self.send_header("Location","/admin/login");self.end_headers()
        elif p=="/student/login":
            poll_id=f.get("poll_id",[""])[0] or load_active_poll()["id"]
            if not get_poll(poll_id):self.send_error(404);return
            activate_poll(poll_id,persist=False)
            username=f.get("username",[""])[0].strip().casefold();password=f.get("password",[""])[0];account=account_for_login(username)
            if not account or account["class"]!=ACTIVE_CLASS or not verify_student_password(account,password):self.send_page(student_login_page("Логин или пароль неверен, либо учётная запись заблокирована."),401)
            else:
                token=student_token(account["username"],account["student"]);self.send_response(303);self.send_header("Set-Cookie",f"sociometry_student={token}{cookie_attrs(28800)}");self.send_header("Location",f"/student/change-password?poll={quote(ACTIVE_POLL_ID)}" if account["must_change"] else f"/survey/{quote(ACTIVE_POLL_ID)}");self.end_headers()
        elif p=="/student/start":
            poll_id=f.get("poll_id",[""])[0]
            if not get_poll(poll_id):self.send_error(404);return
            activate_poll(poll_id,persist=False);student=student_identity(self)
            if not student:self.send_response(303);self.send_header("Location",f"/student/login?poll={quote(poll_id)}");self.end_headers();return
            if student_account(ACTIVE_CLASS,student)["must_change"]:self.send_response(303);self.send_header("Location",f"/student/change-password?poll={quote(poll_id)}");self.end_headers();return
            if any(row[1]==student for row in load_rows()):self.send_page(student_done_page(student),409);return
            if not has_draft(student):save_draft(student,[[] for _ in QUESTIONS])
            self.send_response(303);self.send_header("Location",f"/survey/{quote(poll_id)}");self.end_headers()
        elif p=="/student/draft":
            poll_id=f.get("poll_id",[""])[0];poll=get_poll(poll_id)
            if not poll:self.send_data(b'{"error":"poll_not_found"}',"application/json",status=404);return
            activate_poll(poll_id,persist=False);student=student_identity(self)
            if not student:self.send_data(b'{"error":"login_required"}',"application/json",status=401);return
            if student_account(ACTIVE_CLASS,student)["must_change"]:self.send_data(b'{"error":"password_change_required"}',"application/json",status=403);return
            if any(row[1]==student for row in load_rows()):self.send_data(b'{"error":"already_submitted"}',"application/json",status=409);return
            try:answers=json.loads(f.get("answers",["[]"])[0])
            except (json.JSONDecodeError,TypeError):self.send_data(b'{"error":"invalid_draft"}',"application/json",status=400);return
            error=validate_draft(student,answers)
            if error:self.send_data(json.dumps({"error":error},ensure_ascii=False).encode("utf-8"),"application/json; charset=utf-8",status=400);return
            with LOCK:
                if any(row[1]==student for row in load_rows()):self.send_data(b'{"error":"already_submitted"}',"application/json",status=409);return
                save_draft(student,answers)
            self.send_data(b'{"ok":true}',"application/json; charset=utf-8")
        elif p=="/student/password":
            poll_id=f.get("poll_id",[""])[0]
            if not get_poll(poll_id):self.send_error(404);return
            activate_poll(poll_id,persist=False);student=student_identity(self)
            if not student:self.send_response(303);self.send_header("Location",f"/student/login?poll={quote(poll_id)}");self.end_headers();return
            password=f.get("password",[""])[0];confirm=f.get("confirm",[""])[0]
            if len(password)<12 or password!=confirm:self.send_page(student_password_page(student,"Пароль должен содержать не менее 12 символов; значения должны совпадать."),400);return
            change_student_password(ACTIVE_CLASS,student,password)
            self.send_response(303);self.send_header("Location",f"/survey/{quote(poll_id)}");self.end_headers()
        elif p=="/admin/accounts/generate":
            class_name=f.get("class",[""])[0]
            if class_name not in load_classes():self.send_error(404);return
            credentials=[]
            for student in roster_for_class(class_name):
                if student_account(class_name,student):continue
                username,password=create_student_account(class_name,student);credentials.append((student,username,password))
            if not credentials:self.send_page(accounts_admin_page(class_name,"Для всех учеников этого класса учётные записи уже созданы."));return
            self.send_data(credentials_csv(class_name,credentials),"text/csv; charset=utf-8-sig",f"Учётные_записи_{class_name}.csv")
        elif p=="/admin/accounts/reset":
            class_name=f.get("class",[""])[0];student=f.get("student",[""])[0]
            if class_name not in load_classes() or student not in roster_for_class(class_name):self.send_error(404);return
            credentials=reset_student_password(class_name,student)
            if not credentials:self.send_page(accounts_admin_page(class_name,"Сначала создайте учётную запись ученика.","err"),400);return
            username,password=credentials
            self.send_data(credentials_csv(class_name,[(student,username,password)]),"text/csv; charset=utf-8-sig",f"Временный_пароль_{username}.csv")
        elif p=="/admin/accounts/toggle":
            class_name=f.get("class",[""])[0];student=f.get("student",[""])[0];blocked=f.get("blocked",[""])[0]
            if class_name not in load_classes() or student not in roster_for_class(class_name) or not student_account(class_name,student) or blocked not in ("0","1"):
                self.send_page(accounts_admin_page(class_name,"Не удалось изменить статус учётной записи.","err"),400);return
            set_student_blocked(class_name,student,blocked=="1")
            self.send_page(accounts_admin_page(class_name,"Статус учётной записи обновлён."))
        elif p.startswith("/admin/") and not valid_session(self):
            self.send_response(303);self.send_header("Location","/admin/login");self.end_headers()
        elif p=="/admin/restore":
            upload=self.uploads.get("file")
            if not upload or os.path.splitext(upload["filename"])[1].casefold()!=".zip":self.send_page(settings_page("Выберите ZIP-файл резервной копии.","err"),400);return
            try:
                count=restore_database_backup(upload["data"])
                load_classes();activate_poll(load_active_poll()["id"],persist=False)
                self.send_page(settings_page(f"Резервная копия восстановлена. Проверено баз SQLite: {count}."))
            except (OSError,ValueError,KeyError,TypeError,zipfile.BadZipFile,sqlite3.Error) as exc:self.send_page(settings_page(f"Восстановление отменено: {exc}","err"),400)
        elif p=="/admin/classes/add":
            name=f.get("class",[""])[0].strip()
            classes=load_classes()
            if not name or len(name)>24 or name in classes:self.send_page(admin_page("Введите новое уникальное название класса (до 24 символов)."),400);return
            upload=self.uploads.get("file")
            roster=[]
            if upload:
                if os.path.splitext(upload["filename"])[1].casefold()!=".csv":self.send_page(admin_page("Для списка учеников загрузите CSV-файл."),400);return
                try:roster,added,_=parse_students_csv(upload["data"])
                except (UnicodeDecodeError,csv.Error,ValueError) as exc:self.send_page(admin_page(f"Не удалось импортировать CSV: {exc}"),400);return
            classes.append(name);save_classes(classes)
            safe=hashlib.sha256(name.encode("utf-8")).hexdigest()[:16]
            with open(f"students_{safe}.json","w",encoding="utf-8") as out:json.dump(roster,out,ensure_ascii=False,indent=2)
            choose_class(name);self.send_page(admin_page(f"Класс создан. Импортировано учеников: {len(roster)}." if upload else "Класс создан. Добавьте учеников в списке класса."))
        elif p=="/admin/classes/select":
            name=f.get("class",[""])[0]
            try:choose_class(name);self.send_page(students_admin_page("Откройте список и внесите учеников."))
            except ValueError:self.send_page(admin_page("Класс не найден."),404)
        elif p=="/admin/polls/add":
            name=f.get("name",[""])[0].strip();class_name=f.get("class",[""])[0]
            if not name or len(name)>80 or class_name not in load_classes():self.send_page(polls_admin_page("Укажите название и существующий класс."),400);return
            if any(poll["class"]==class_name and poll["name"].casefold()==name.casefold() for poll in load_polls()):self.send_page(polls_admin_page("В этом классе уже есть опрос с таким названием."),400);return
            template=load_active_poll()
            poll={"id":secrets.token_hex(8),"name":name,"class":class_name,"questions":list(template["questions"]),"choices_per_question":template.get("choices_per_question",DEFAULT_CHOICES_PER_QUESTION),"question_modes":list(template.get("question_modes",["students"]*len(template["questions"]))),"question_options":[list(x) for x in template.get("question_options",[[] for _ in template["questions"]])],"question_counts":list(template.get("question_counts",[template.get("choices_per_question",DEFAULT_CHOICES_PER_QUESTION)]*len(template["questions"]))) }
            polls=load_polls();polls.append(poll);save_polls(polls);activate_poll(poll["id"])
            self.send_page(polls_admin_page(f"Опрос «{name}» создан и открыт."))
        elif p=="/admin/polls/select":
            try:activate_poll(f.get("id",[""])[0]);self.send_page(polls_admin_page(f"Открыт опрос «{ACTIVE_POLL['name']}»."))
            except ValueError:self.send_page(polls_admin_page("Опрос не найден."),404)
        elif p=="/admin/polls/delete":
            poll_id=f.get("id",[""])[0];polls=load_polls();target=next((item for item in polls if item["id"]==poll_id),None)
            if not target or len(polls)==1:self.send_page(polls_admin_page("Нельзя удалить последний опрос."),400);return
            db_file=poll_db_path(target["id"],target["class"])
            for path in (db_file,db_file+"-wal",db_file+"-shm"):
                if os.path.exists(path):os.remove(path)
            polls=[item for item in polls if item["id"]!=poll_id];save_polls(polls)
            if poll_id==ACTIVE_POLL_ID:activate_poll(polls[0]["id"])
            self.send_page(polls_admin_page(f"Опрос «{target['name']}» удалён."))
        elif p=="/admin/classes/rename":
            old=f.get("old",[""])[0];new=f.get("new",[""])[0].strip();classes=load_classes()
            if old not in classes or not new or len(new)>24 or (new in classes and new!=old):self.send_page(admin_page("Не удалось переименовать: проверьте название."),400);return
            if old!=new:
                oi=classes.index(old);classes[oi]=new;save_classes(classes)
                oldsafe=hashlib.sha256(old.encode()).hexdigest()[:16];newsafe=hashlib.sha256(new.encode()).hexdigest()[:16]
                a=f"students_{oldsafe}.json";b=f"students_{newsafe}.json"
                if os.path.exists(a):os.replace(a,b)
                polls=load_polls()
                for poll in polls:
                    if poll["class"]==old:
                        old_db=poll_db_path(poll["id"],old);new_db=poll_db_path(poll["id"],new)
                        if os.path.exists(old_db):os.replace(old_db,new_db)
                        for suffix in ("-wal","-shm"):
                            if os.path.exists(old_db+suffix):os.replace(old_db+suffix,new_db+suffix)
                        poll["class"]=new
                save_polls(polls)
                with admin_db() as conn:
                    conn.execute("UPDATE OR REPLACE class_access SET class_name=? WHERE class_name=?",(new,old))
                    conn.execute("UPDATE student_accounts SET class_name=?,updated_at=? WHERE class_name=?",(new,datetime.now().strftime("%Y-%m-%d %H:%M:%S"),old));conn.commit()
                if get_poll(ACTIVE_POLL_ID) and get_poll(ACTIVE_POLL_ID)["class"]==new:activate_poll(ACTIVE_POLL_ID)
            self.send_page(admin_page("Название класса обновлено."))
        elif p=="/admin/classes/delete":
            name=f.get("class",[""])[0];classes=load_classes()
            if name not in classes or len(classes)==1:self.send_page(admin_page("Нельзя удалить последний класс."),400);return
            related=[poll for poll in load_polls() if poll["class"]==name];n=sum(poll_response_count(poll) for poll in related);active_removed=any(poll["id"]==ACTIVE_POLL_ID for poll in related)
            safe=hashlib.sha256(name.encode()).hexdigest()[:16]
            classes.remove(name);save_classes(classes)
            for poll in related:
                db_path=poll_db_path(poll["id"],name)
                for path in (db_path,db_path+"-shm",db_path+"-wal"):
                    if os.path.exists(path):os.remove(path)
            save_polls([poll for poll in load_polls() if poll["class"]!=name])
            for path in (f"students_{safe}.json",f"responses_{safe}.sqlite3",f"responses_{safe}.sqlite3-shm",f"responses_{safe}.sqlite3-wal"):
                if os.path.exists(path):os.remove(path)
            with admin_db() as conn:
                conn.execute("DELETE FROM class_access WHERE class_name=?",(name,));conn.execute("DELETE FROM student_accounts WHERE class_name=?",(name,));conn.commit()
            if active_removed:
                remaining=load_polls()
                if remaining:activate_poll(remaining[0]["id"])
                else:
                    replacement={"id":secrets.token_hex(6),"name":"Новый опрос","class":classes[0],"questions":list(QUESTIONS)}
                    save_polls([replacement]);activate_poll(replacement["id"])
            elif ACTIVE_CLASS==name:choose_class(classes[0])
            self.send_page(admin_page(f"Класс «{name}» удалён. Удалено анкет: {n}."))
        elif p=="/admin/students/add":
            name=f.get("name",[""])[0].strip()
            if not name or any(normalized_name(x)==normalized_name(name) for x in STUDENTS):self.send_page(students_admin_page("Имя пустое или уже есть в этом классе."),400);return
            STUDENTS.append(name)
            with open(STUDENTS_FILE,"w",encoding="utf-8") as out:json.dump(STUDENTS,out,ensure_ascii=False,indent=2)
            self.send_page(students_admin_page("Ученик добавлен."))
        elif p=="/admin/students/import":
            upload=self.uploads.get("file")
            if not upload:self.send_page(students_admin_page("Выберите CSV-файл со списком учеников."),400);return
            if os.path.splitext(upload["filename"])[1].casefold()!=".csv":self.send_page(students_admin_page("Для списка учеников загрузите CSV-файл."),400);return
            try:updated,added,skipped=parse_students_csv(upload["data"],STUDENTS)
            except (UnicodeDecodeError,csv.Error,ValueError) as exc:self.send_page(students_admin_page(f"Не удалось импортировать CSV: {exc}"),400);return
            STUDENTS[:]=updated
            with open(STUDENTS_FILE,"w",encoding="utf-8") as out:json.dump(STUDENTS,out,ensure_ascii=False,indent=2)
            self.send_page(students_admin_page(f"Добавлено учеников: {added}. Уже были в классе и пропущены: {skipped}."))
        elif p=="/admin/results/import":
            poll_id=f.get("poll_id",[""])[0];poll=get_poll(poll_id);upload=self.uploads.get("file")
            if not poll:self.send_page(admin_page("Опрос не найден."),404);return
            if not upload:self.send_page(results_import_page(poll["class"],"Выберите файл результатов.","err"),400);return
            try:
                activate_poll(poll_id,persist=False)
                records=parse_results_upload(upload["data"],upload["filename"])
            except (ValueError,UnicodeDecodeError,csv.Error) as exc:
                self.send_page(results_import_page(poll["class"],f"Импорт не выполнен: {exc}","err"),400);return
            save_rows(records)
            clear_drafts()
            self.send_page(results_import_page(poll["class"],f"Импортировано анкет: {len(records)}. Результаты других опросов не изменены."))
        elif p=="/admin/students/edit":
            old=f.get("old",[""])[0];new=f.get("new",[""])[0].strip()
            if old not in STUDENTS or not new or (new!=old and any(normalized_name(x)==normalized_name(new) for x in STUDENTS if x!=old)):self.send_page(students_admin_page("Имя пустое, не найдено или дублируется."),400);return
            if new!=old:
                STUDENTS[STUDENTS.index(old)]=new
                with LOCK,db_connection() as conn:conn.execute("UPDATE responses SET student=? WHERE student=?",(new,old));conn.execute("UPDATE survey_drafts SET student=? WHERE student=?",(new,old));conn.commit()
                with admin_db() as conn:conn.execute("UPDATE student_accounts SET student=?,updated_at=? WHERE class_name=? AND student=?",(new,datetime.now().strftime("%Y-%m-%d %H:%M:%S"),ACTIVE_CLASS,old));conn.commit()
                with open(STUDENTS_FILE,"w",encoding="utf-8") as out:json.dump(STUDENTS,out,ensure_ascii=False,indent=2)
            self.send_page(students_admin_page("Имя ученика изменено."))
        elif p=="/admin/students/delete":
            name=f.get("student",[""])[0]
            if name in STUDENTS:
                STUDENTS.remove(name)
                with open(STUDENTS_FILE,"w",encoding="utf-8") as out:json.dump(STUDENTS,out,ensure_ascii=False,indent=2)
                with LOCK:save_rows([r for r in load_rows() if r[1]!=name])
                delete_draft(name)
                with admin_db() as conn:conn.execute("DELETE FROM student_accounts WHERE class_name=? AND student=?",(ACTIVE_CLASS,name));conn.commit()
            self.send_page(students_admin_page("Ученик и его ответ удалены."))
        elif p=="/admin/students/move":
            name=f.get("student",[""])[0];target=f.get("class",[""])[0];source=ACTIVE_CLASS
            if name not in STUDENTS or target not in load_classes() or target==source:self.send_page(students_admin_page("Не удалось перенести ученика."),400);return
            choose_class(target)
            if any(normalized_name(x)==normalized_name(name) for x in STUDENTS):choose_class(source);self.send_page(students_admin_page("Ученик с таким именем уже есть в выбранном классе."),400);return
            STUDENTS.append(name)
            with open(STUDENTS_FILE,"w",encoding="utf-8") as out:json.dump(STUDENTS,out,ensure_ascii=False,indent=2)
            with admin_db() as conn:conn.execute("UPDATE student_accounts SET class_name=?,updated_at=? WHERE class_name=? AND student=?",(target,datetime.now().strftime("%Y-%m-%d %H:%M:%S"),source,name));conn.commit()
            choose_class(source);STUDENTS.remove(name)
            with open(STUDENTS_FILE,"w",encoding="utf-8") as out:json.dump(STUDENTS,out,ensure_ascii=False,indent=2)
            with LOCK:save_rows([r for r in load_rows() if r[1]!=name])
            delete_draft(name)
            self.send_page(students_admin_page(f"Ученик перенесён в класс {target}. Его старый ответ удалён."))
        elif p=="/admin/password":
            current=f.get("current",[""])[0];password=f.get("password",[""])[0];confirm=f.get("confirm",[""])[0]
            row_ok=False
            with admin_db() as conn:
                row=conn.execute("SELECT username,salt,password_hash FROM administrator WHERE id=1").fetchone()
            if row:
                test=hashlib.pbkdf2_hmac("sha256",current.encode(),row[1],310000);row_ok=secrets.compare_digest(test,row[2])
            if not row_ok or len(password)<12 or password!=confirm:self.send_page(settings_page("Текущий пароль неверен либо новый пароль не подходит."),400)
            else:store_admin(row[0],password);self.send_page(settings_page("Пароль обновлён."))
        elif p=="/admin/questions":
            target_id=f.get("poll_id",[ACTIVE_POLL_ID])[0]
            try:activate_poll(target_id,persist=False)
            except ValueError:self.send_page(questions_admin_page("Опрос не найден.","err"),404);return
            updated=[f.get(f"q{i}",[""])[0].strip() for i in range(1,len(QUESTIONS)+1)]
            added=f.get("new_question",[""])[0].strip()
            modes=[f.get(f"mode{i}",[QUESTION_MODES[i-1]])[0] for i in range(1,len(QUESTIONS)+1)]
            options=[];counts=[]
            try:
                for i in range(1,len(QUESTIONS)+1):
                    counts.append(int(f.get(f"count{i}",[str(QUESTION_COUNTS[i-1])])[0]))
                    values=[line.strip() for line in f.get(f"options{i}",["\n".join(QUESTION_OPTIONS[i-1])])[0].splitlines() if line.strip()]
                    options.append(values)
            except (TypeError,ValueError):
                counts=[]
            if any(not q or len(q)>250 for q in updated) or (added and len(added)>250):
                self.send_page(questions_admin_page("Формулировки должны быть заполнены и не длиннее 250 символов.","err"),400);return
            if added:
                updated.append(added);modes.append("students");options.append([]);counts.append(DEFAULT_CHOICES_PER_QUESTION)
            if len(updated)>20:self.send_page(questions_admin_page("Максимум — 20 вопросов.","err"),400);return
            if len(updated)!=len(set(updated)):self.send_page(questions_admin_page("Вопросы не должны повторяться.","err"),400);return
            if not counts or any(mode not in ("students","custom") for mode in modes) or any(not 1<=count<=10 for count in counts):
                self.send_page(questions_admin_page("Для каждого вопроса задайте корректный тип и число ответов от 1 до 10.","err"),400);return
            for mode,values,count in zip(modes,options,counts):
                normalized=[normalized_name(value) for value in values]
                if any("|" in value for value in values) or len(normalized)!=len(set(normalized)):
                    self.send_page(questions_admin_page("Свои варианты должны быть непустыми, уникальными и не содержать символ |.","err"),400);return
                if mode=="custom" and (not values or count>len(values)):
                    self.send_page(questions_admin_page("Для каждого вопроса с собственными вариантами задайте список и число выборов не больше числа вариантов.","err"),400);return
            student_total=sum(count for mode,count in zip(modes,counts) if mode=="students")
            if student_total>max(0,len(STUDENTS)-1):
                self.send_page(questions_admin_page("Суммарное число выборов из списка класса превышает число доступных одноклассников.","err"),400);return
            polls=load_polls()
            active=next(poll for poll in polls if poll["id"]==ACTIVE_POLL_ID);active["questions"]=updated;active["choices_per_question"]=counts[0];active["question_modes"]=modes;active["question_options"]=options;active["question_counts"]=counts;save_polls(polls)
            activate_poll(ACTIVE_POLL_ID,persist=False)
            ensure_db()
            self.send_page(questions_admin_page("Формулировки сохранены."))
        elif p=="/admin/reset":
            activate_poll(load_active_poll()["id"])
            with LOCK,db_connection() as conn:conn.execute("DELETE FROM responses");conn.execute("DELETE FROM surveys");conn.commit()
            clear_drafts()
            self.send_page(admin_page(f"Результаты опроса «{ACTIVE_POLL['name']}» сброшены."))
        elif p=="/submit":
            poll_id=f.get("poll_id",[""])[0] or load_active_poll()["id"]
            if not get_poll(poll_id):self.send_error(404);return
            activate_poll(poll_id,persist=False)
            student=student_identity(self)
            if not student:self.send_response(303);self.send_header("Location","/student/login");self.end_headers();return
            if student_account(ACTIVE_CLASS,student)["must_change"]:self.send_response(303);self.send_header("Location",f"/student/change-password?poll={quote(ACTIVE_POLL_ID)}");self.end_headers();return
            answers=[f.get(f"q{i}",[]) for i in range(1,len(QUESTIONS)+1)]
            err=validate(student,answers)
            if err:self.send_page(survey_page(err,"err",student,load_draft(student)),400);return
            stored=[CHOICE_SEPARATOR.join(group) for group in answers]
            try:insert_submission(student,answers,datetime.now().strftime("%Y-%m-%d %H:%M:%S"),self.client_address[0])
            except sqlite3.IntegrityError:self.send_page(student_done_page(student),409);return
            self.send_page(student_done_page(student))
        elif p=="/delete":
            if not require_auth(self):return
            activate_poll(load_active_poll()["id"])
            student=f.get("student",[""])[0]
            with LOCK:save_rows([r for r in load_rows() if r[1]!=student])
            delete_draft(student)
            self.send_page(results_page("Анкета удалена."))
        else:self.send_error(404)
    def log_message(self,fmt,*args):print(self.client_address[0],fmt%args)

def main():
    os.makedirs(DATA_DIR,exist_ok=True)
    os.chdir(DATA_DIR)
    load_classes()
    migrate_student_usernames()
    activate_poll(load_active_poll()["id"])
    ip=local_ip();server=HTTPServer((HOST,PORT),Handler)
    print("\\nСОЦИОМЕТРИЯ ЗАПУЩЕНА")
    print(f"Ученики:  http://{ip}:{PORT}/ (опрос: {ACTIVE_POLL['name']}, класс: {ACTIVE_CLASS})")
    print(f"Учитель:  http://{ip}:{PORT}/results")
    print(f"Панель учителя: http://{ip}:{PORT}/admin")
    print(f"База данных: {os.path.abspath(DATA_FILE)}")
    print(f"Список класса: {os.path.abspath(STUDENTS_FILE)}")
    print("Остановка: Ctrl+C\\n")
    try:server.serve_forever()
    except KeyboardInterrupt:print("Сервер остановлен.")
    finally:server.server_close()

if __name__=="__main__":main()
