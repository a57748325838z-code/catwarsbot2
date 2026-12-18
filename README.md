# CatWars Telegram Bot

## Deploy on Render

- Runtime: Python
- Build command: `pip install -r requirements.txt`
- Start command: `python main.py`
- Health check path: `/health`
- Required environment variable: `BOT_TOKEN` (set privately in Render; never commit it).

The bot uses long polling and SQLite. On Render, the local SQLite database is ephemeral unless a persistent disk is attached. Back up or migrate the database before relying on long-term player progress.
