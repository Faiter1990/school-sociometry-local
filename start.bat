@echo off
setlocal
cd /d "%~dp0"
set "PYTHON_CMD="

py -3 --version >nul 2>&1
if not errorlevel 1 set "PYTHON_CMD=py -3"

if not defined PYTHON_CMD (
    python --version >nul 2>&1
    if not errorlevel 1 set "PYTHON_CMD=python"
)

if not defined PYTHON_CMD (
    echo Python 3 was not found.
    echo Install Python 3 from https://www.python.org/downloads/windows/
    echo During installation, enable "Add python.exe to PATH".
    pause
    exit /b 1
)

set "PYTHONUTF8=1"
echo Installing required packages...
%PYTHON_CMD% -m pip install -r requirements.txt
if errorlevel 1 (
    echo Package installation failed.
    pause
    exit /b 1
)

echo.
echo Starting the local sociometry server...
%PYTHON_CMD% sociometry.py
echo.
echo Server stopped.
pause
