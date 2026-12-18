# CatWars Telegram Bot

## Deploy on Render

- Runtime: Python
- Build command: `pip install -r requirements.txt`
- Start command: `python main.py`
- Health check path: `/health`
- Required environment variable: `BOT_TOKEN` (set privately in Render; never commit it).

The bot uses long polling and SQLite. On Render, the local SQLite database is ephemeral unless a persistent disk is attached. Back up or migrate the database before relying on long-term player progress.

## Telegram Mini App

The first Mini App version is served by the same Render Web Service at `/`. The bot adds an `🎮 Открыть CatWars` Web App button to its private menu. Set `MINI_APP_URL=https://catwarsbot2.onrender.com` in Render (or use that default). The `/api/me` endpoint validates Telegram `initData` with the bot token and returns the signed-in player's profile. The initial interface is a connected MVP shell; arena, siege, army and inventory screens are staged for subsequent implementation.
