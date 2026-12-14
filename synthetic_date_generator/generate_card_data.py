#!/usr/bin/env python3
"""
Synthetic credit-card data generator for a Swiss card issuer   (v4, standard library only)
=========================================================================================
Follows the ORIGINAL data model (customers, cards, accounts, statements, cleared_transactions,
merchant_categories, transaction_type_codes) with these deliberate differences:
  * additions:  cleared_transactions.transactionCurrencyCode, .exchangeRate, .terminalId and the financialStatus value CLOSED
  * spelling normalised; accounts.accountTypeCode is called currencyCode; all amounts are decimal with 2 decimals

v4 compared with v3
  * 6 macro lifestyles (HIGH_VALUE, SHOPPER, TRAVELER, DINING_EVERYDAY, DIGITAL, LOW_ACTIVITY) + payment / trend overlays
    (revolver, declining, ...) + 18 hidden micro-personas
  * ~5 % of customers hold a second account (different issuer); clustering is meant to run on the ACCOUNT
  * real merchant brands (Migros, Coop, SBB, Lufthansa, Hilton ...) with real MCCs from 0742 to 9402
  * fixed monthly payments (telecom, streaming, health insurance, gym ...), weekday / weekend and evening patterns
  * train / test flag per customer in a hidden file

Method: customer BEHAVIOUR is simulated first, then every table is DERIVED from it, so keys, balances, statements and
paymentHistory reconcile.  Segments are assigned by QUOTA so that rare groups exist.

ATM / POS / E-COMMERCE are not stored; derive them:
    transactionTypeCode = 1040                 -> ATM
    transactionTypeCode in (1030, 1050) and terminalId empty   -> ECOM
    transactionTypeCode in (1030, 1050) and terminalId filled  -> POS

  python generate_card_data_v4.py --customers 6000 --test 1000 --months 12 --end 2026-11 --seed 2026 --out synthetic_cards_v4

Files starting with "_" are helper / hidden-label files.  NEVER feed _ground_truth_accounts.csv to a model.
"""
import argparse
import bisect
import calendar
import csv
import collections
import itertools
import math
import os
import random
from datetime import date, datetime, timedelta

R = random.Random(2026)
_eid = itertools.count(1)

# --------------------------------------------------------------------------- constants
APR = {"UBS1": 0.1195, "TC": 0.1295, "PF": 0.1495}
FX_MARKUP_PCT = {"CLASSIC": 1.75, "SILVER": 1.5, "GOLD": 1.25, "DIAMOND": 1.0}
ANNUAL_FEE_CHF = {"CLASSIC": 0, "SILVER": 40, "GOLD": 100, "DIAMOND": 300}
POINTS_MULT = {"CLASSIC": 1.0, "SILVER": 1.0, "GOLD": 1.25, "DIAMOND": 1.5}
FX_BASE = {"CHF": 1.0, "EUR": 0.93, "GBP": 1.08, "USD": 0.80, "THB": 0.025}        # CHF per 1 unit (approx.)
TIERS = ["CLASSIC", "SILVER", "GOLD", "DIAMOND"]
TIER_LIMIT = {"CLASSIC": (3000, 8000), "SILVER": (6000, 15000), "GOLD": (12000, 30000), "DIAMOND": (25000, 80000)}
CASH_ADV_FEE_PCT = 0.03
CASH_ADV_FEE_MIN = 1000      # cents (10.00)
MIN_DUE_PCT, MIN_DUE_FLOOR = 0.05, 5000   # 5 % of balance, at least 50.00


# --------------------------------------------------------------------------- helpers (all money = integer cents)
def fmt(c):
    if c is None or c == "":
        return ""
    c = int(c)
    s = "-" if c < 0 else ""
    c = abs(c)
    return f"{s}{c // 100}.{c % 100:02d}"


def rnd(c, unit):
    return int(round(c / unit)) * unit


def ceil_to(c, unit):
    return int(math.ceil(c / unit)) * unit


def eom(y, m):
    return date(y, m, calendar.monthrange(y, m)[1])


def add_months(d, k):
    y, m = divmod(d.year * 12 + d.month - 1 + k, 12)
    return date(y, m + 1, min(d.day, calendar.monthrange(y, m + 1)[1]))


def hexid(prefix, used):
    while True:
        v = prefix + "".join(R.choice("0123456789ABCDEF") for _ in range(16 - len(prefix)))
        if v not in used:
            used.add(v)
            return v


def digits(n):
    return "".join(R.choice("0123456789") for _ in range(n))


def luhn_digit(payload):
    t = 0
    for i, ch in enumerate(reversed(payload)):
        d = int(ch)
        if i % 2 == 0:
            d *= 2
            if d > 9:
                d -= 9
        t += d
    return str((10 - t % 10) % 10)


def poisson(lam):
    if lam <= 0:
        return 0
    if lam > 30:
        return max(0, int(round(R.gauss(lam, math.sqrt(lam)))))
    L, k, p = math.exp(-lam), 0, 1.0
    while True:
        p *= R.random()
        if p <= L:
            return k
        k += 1


def wchoice(items, weights):
    return R.choices(items, weights)[0]


def apportion(total, shares):
    raw = [total * s for s in shares]
    base = [int(x) for x in raw]
    order = sorted(range(len(shares)), key=lambda i: raw[i] - base[i], reverse=True)
    for i in order[:total - sum(base)]:
        base[i] += 1
    return base


# --------------------------------------------------------------------------- invented names
CONS = ["b", "d", "f", "g", "k", "l", "m", "n", "p", "r", "s", "t", "v", "z", "br", "tr", "kl", "st", "sch", "ch"]
VOW = ["a", "e", "i", "o", "u", "ia", "ei", "au"]
F_END = ["a", "ia", "ine", "elle", "ina", "e"]
M_END = ["o", "an", "in", "er", "as", "ius"]
FAM_END = {"DE": ["er", "mann", "berger", "li", "holz", "matt"], "FR": ["ier", "ard", "eau", "et", "on"],
           "IT": ["ini", "etti", "ucci", "ano", "elli"], "EN": ["son", "ton", "ley", "ford", "wood"]}


def invented(kind, lang, gender):
    stem = "".join(R.choice(CONS) + R.choice(VOW) for _ in range(R.randint(1, 2)))
    end = R.choice(F_END if gender == "F" else M_END) if kind == "first" else R.choice(FAM_END[lang])
    return (stem + end).capitalize()


# --------------------------------------------------------------------------- reference data
GROUPS = {
    "GRO": "Groceries & Supermarkets", "DIN": "Dining, Bars & Delivery", "FUE": "Fuel, Parking & Auto",
    "TRN": "Local & Regional Transport", "AIR": "Airlines, Cruises & Travel Agencies", "LOD": "Lodging",
    "CAR": "Car Rental", "ENT": "Entertainment, Sport & Leisure", "CLO": "Clothing & Shoes",
    "RET": "General Retail", "ELE": "Electronics & Appliances", "DIG": "Digital Goods & Online Shopping",
    "HLT": "Health, Pharmacy & Beauty Retail", "HOM": "Home & Garden", "TEL": "Telecom, Streaming & Utilities",
    "SVC": "Personal & Business Services", "LUX": "Luxury & Jewelry", "CSH": "Cash & ATM",
    "FIN": "Insurance & Financial", "EDU": "Education & Child Care", "GOV": "Government, Charity & Civic",
}
GCODES = list(GROUPS)

# Brand lists:  names separated by ';' in popularity order.  NAME@CITY1|CITY2 = only exists in those Swiss cities.
# ch = Swiss acceptors (physical)  |  intl = brand that exists worldwide  |  on = online acceptors (descriptor contains '.' or '*')
# (mcc, name, group, median CHF ticket, sigma, weight in group, online probability, ch, intl, on)
MCCDEF = [
    # ---- groceries
    ("5411", "Grocery Stores, Supermarkets", "GRO", 42, .75, 10, .05, "MIGROS;COOP;DENNER;ALDI SUISSE;LIDL;VOLG;SPAR;MANOR FOOD", "", "MIGROS.CH;COOP.CH;LESHOP.CH"),
    ("5499", "Misc. Food Stores, Convenience", "GRO", 12, .6, 4, 0, "COOP PRONTO;K KIOSK;AVEC;VOI;MIGROLINO", "7-ELEVEN", ""),
    ("5462", "Bakeries", "GRO", 9, .4, 3, 0, "BACKWERK;BREZELKOENIG;PAUL", "PAUL;BRIOCHE DOREE", ""),
    ("5441", "Candy, Nut & Confectionery Stores", "GRO", 28, .6, 1, .1, "CONFISERIE SPRUENGLI;LINDT BOUTIQUE;TEUSCHER;LAEDERACH;BACHMANN", "LINDT BOUTIQUE;GODIVA", "LINDT.COM;LAEDERACH.CH"),
    ("5921", "Package Stores, Beer, Wine, Liquor", "GRO", 38, .6, 1, .03, "MOEVENPICK WEIN;DENNER WINESHOP;SMITH & SMITH", "", "MOEVENPICK-WEIN.CH;DENNER-WINESHOP.CH"),
    # ---- dining (online = food delivery)
    ("5812", "Eating Places, Restaurants", "DIN", 58, .6, 8, .08, "MIGROS RESTAURANT;COOP RESTAURANT;TIBITS;HILTL@ZURICH;KRONENHALLE@ZURICH;ZEUGHAUSKELLER@ZURICH;MOEVENPICK;LA TERRASSE@GENEVE|LAUSANNE", "VAPIANO;PIZZA EXPRESS;WAGAMAMA", "UBER *EATS;JUSTEAT.CH;SMOOD.CH;DELIVEROO.CH"),
    ("5814", "Fast Food Restaurants", "DIN", 16, .45, 5, .15, "MCDONALDS;BURGER KING;STARBUCKS;SUBWAY;KFC;BURGERME;PRET A MANGER", "MCDONALDS;BURGER KING;STARBUCKS;SUBWAY;KFC", "MCDONALDS.CH;SMOOD.CH;UBER *EATS;JUSTEAT.CH"),
    ("5813", "Bars, Taverns, Nightclubs", "DIN", 42, .65, 2, 0, "OREILLYS PUB@BERN|BASEL|ZURICH|LUZERN|ST. GALLEN|GENEVE|LAUSANNE;KAUFLEUTEN@ZURICH;BARFUESSER@ZURICH;JULES VERNE BAR@ZURICH;BIERHALLE WOLF@ZURICH;LE BAR DU LAC@GENEVE|LAUSANNE|NEUCHATEL", "HARD ROCK CAFE;HARRYS BAR", ""),
    # ---- fuel, parking, auto
    ("5541", "Service Stations", "FUE", 85, .4, 5, 0, "SHELL;BP;AVIA;TAMOIL;ESSO;MIGROL;AGROLA", "SHELL;BP;ESSO", ""),
    ("5542", "Automated Fuel Dispensers", "FUE", 72, .4, 3, 0, "MIGROL;AVIA;AGROLA;TAMOIL", "", ""),
    ("7523", "Parking Lots & Garages", "FUE", 11, .5, 3, .05, "APCOA;INDIGO;PARKHAUS URANIA@ZURICH;PARKHAUS OPERA@ZURICH;PARKHAUS CITY@BASEL|BERN|LUZERN;PARKING PLACE DE NEUVE@GENEVE", "INDIGO;APCOA", "EASYPARK.COM;PAYBYPHONE.COM"),
    ("7538", "Automotive Service Shops", "FUE", 320, .7, 1, 0, "EMIL FREY;AMAG", "", ""),
    ("5532", "Automotive Tire Stores", "FUE", 450, .6, .5, .1, "PNEU EGGER;POINT S;EUROMASTER", "POINT S;EUROMASTER", "PNEU-EGGER.CH;TYRESYSTEM.CH"),
    ("4784", "Tolls & Bridge Fees", "FUE", 40, .1, .4, .05, "SWISS E-VIGNETTE", "", "E-VIGNETTE.CH"),
    # ---- local transport
    ("4111", "Local Commuter Transport", "TRN", 12, .6, 6, .2, "ZVV@ZURICH|ZUG;TPG@GENEVE;BERNMOBIL@BERN;BVB@BASEL;TL@LAUSANNE;VBL@LUZERN;TPF@FRIBOURG;TRANSN@NEUCHATEL;POSTAUTO", "", "ZVV.CH;TPG.CH;BVB.CH"),
    ("4112", "Passenger Railways", "TRN", 48, .8, 4, .3, "SBB CFF FFS;BLS;SOB", "", "SBB.CH;SBB MOBILE.CH;TRENITALIA.COM;SNCF-CONNECT.COM;DB.DE;OEBB.AT"),
    ("4121", "Taxicabs & Rideshare", "TRN", 28, .5, 3, .45, "TAXI 444@ZURICH|BERN|BASEL;TAXI 202@GENEVE;UBER", "UBER;BOLT;FREE NOW", "UBER *TRIP;BOLT.EU;FREENOW.COM"),
    ("4131", "Bus Lines", "TRN", 25, .5, 1, .5, "POSTAUTO;FLIXBUS", "FLIXBUS;BLABLABUS", "FLIXBUS.COM;POSTAUTO.CH"),
    # ---- airlines (brand-specific MCCs 3000-3299) and travel
    ("3015", "Swiss International Air Lines", "AIR", 420, .6, 8, .9, "SWISS@ZURICH|GENEVE|BASEL", "", "SWISS.COM"),
    ("3008", "Lufthansa", "AIR", 380, .6, 3, .9, "LUFTHANSA@ZURICH|GENEVE", "", "LUFTHANSA.COM"),
    ("3245", "EasyJet", "AIR", 130, .5, 5, .95, "EASYJET@GENEVE|BASEL", "", "EASYJET.COM"),
    ("3246", "Ryanair", "AIR", 110, .5, 1.5, 1, "", "", "RYANAIR.COM"),
    ("3010", "Royal Dutch Airlines (KLM)", "AIR", 340, .6, 1.5, 1, "", "", "KLM.COM"),
    ("3007", "Air France", "AIR", 330, .6, 1.5, 1, "", "", "AIRFRANCE.COM"),
    ("3005", "British Airways", "AIR", 400, .6, 1.5, 1, "", "", "BRITISHAIRWAYS.COM"),
    ("3026", "Emirates Airlines", "AIR", 1100, .5, 1.2, 1, "", "", "EMIRATES.COM"),
    ("3047", "Turkish Airlines", "AIR", 450, .6, 1, 1, "", "", "TURKISHAIRLINES.COM"),
    ("3051", "Austrian Airlines", "AIR", 300, .6, 1, 1, "", "", "AUA.COM"),
    ("3102", "Iberia", "AIR", 350, .6, .8, 1, "", "", "IBERIA.COM"),
    ("3016", "Scandinavian Airline System (SAS)", "AIR", 300, .6, .6, 1, "", "", "FLYSAS.COM"),
    ("3136", "Qatar Airways", "AIR", 1000, .5, .6, 1, "", "", "QATARAIRWAYS.COM"),
    ("3058", "Delta Air Lines", "AIR", 900, .5, .8, 1, "", "", "DELTA.COM"),
    ("3000", "United Airlines", "AIR", 950, .5, .8, 1, "", "", "UNITED.COM"),
    ("3001", "American Airlines", "AIR", 900, .5, .6, 1, "", "", "AA.COM"),
    ("3066", "Southwest Airlines", "AIR", 220, .5, .1, 1, "", "", "SOUTHWEST.COM"),
    ("3075", "Singapore Airlines", "AIR", 1200, .5, .5, 1, "", "", "SINGAPOREAIR.COM"),
    ("3077", "Thai Airways", "AIR", 900, .5, .5, 1, "", "", "THAIAIRWAYS.COM"),
    ("3144", "Virgin Atlantic", "AIR", 1000, .5, .4, 1, "", "", "VIRGINATLANTIC.COM"),
    ("4511", "Airlines, Air Carriers (other)", "AIR", 300, .6, 3, .95, "EDELWEISS AIR@ZURICH;EUROWINGS@ZURICH|BASEL", "", "FLYEDELWEISS.COM;EUROWINGS.COM;VUELING.COM;WIZZAIR.COM"),
    ("4722", "Travel Agencies & Tour Operators", "AIR", 950, .7, 1.2, .6, "HOTELPLAN;KUONI;TUI SUISSE;DERTOUR", "", "BOOKING.COM;EXPEDIA.COM;HOTELPLAN.CH;KAYAK.CH"),
    ("4411", "Steamships & Cruise Lines", "AIR", 2800, .6, .25, .6, "MSC CRUISES@ZURICH|GENEVE;COSTA CROCIERE@ZURICH|LUGANO;HOTELPLAN CRUISES@ZURICH", "", "MSCCRUISES.COM;COSTACROCIERE.COM"),
    ("4582", "Airports, Flying Fields & Terminals", "AIR", 18, .7, 1.2, .1, "FLUGHAFEN ZUERICH@ZURICH;AEROPORT GENEVE@GENEVE;EUROAIRPORT@BASEL;AEROPORTO LUGANO@LUGANO;FLUGHAFEN BERN@BERN", "", "ZURICH-AIRPORT.COM"),
    # ---- lodging (brand-specific MCCs 3501-3999 plus generic 7011)
    ("7011", "Hotels, Motels, Resorts", "LOD", 260, .6, 3, .5, "BAUR AU LAC@ZURICH;HOTEL STORCHEN@ZURICH;BELLEVUE PALACE@BERN;HOTEL SCHWEIZERHOF@BERN|LUZERN;BEAU-RIVAGE PALACE@LAUSANNE;HOTEL DE LA PAIX@GENEVE;LES TROIS ROIS@BASEL;HOTEL SPLENDIDE ROYAL@LUGANO;HOTEL ST GALLERHOF@ST. GALLEN;HOTEL RIVIERA@NEUCHATEL", "", "BOOKING.COM;EXPEDIA.COM;HOTELS.COM;AIRBNB.COM"),
    ("3504", "Hilton Hotels", "LOD", 280, .5, 1.5, .35, "HILTON@ZURICH|BASEL|GENEVE", "HILTON", "HILTON.COM"),
    ("3509", "Marriott", "LOD", 270, .5, 1.5, .35, "MARRIOTT@ZURICH|GENEVE", "MARRIOTT", "MARRIOTT.COM"),
    ("3503", "Sheraton", "LOD", 240, .5, .8, .35, "SHERATON@ZURICH|GENEVE", "SHERATON", "MARRIOTT.COM"),
    ("3502", "Best Western Hotels", "LOD", 160, .5, .8, .35, "BEST WESTERN@BERN|LUZERN|ST. GALLEN|LUGANO", "BEST WESTERN", "BESTWESTERN.COM"),
    ("3512", "InterContinental Hotels", "LOD", 420, .5, .7, .35, "INTERCONTINENTAL@GENEVE", "INTERCONTINENTAL", "IHG.COM"),
    ("3533", "Hotel Ibis", "LOD", 130, .4, 1.5, .35, "IBIS@ZURICH|BASEL|GENEVE|BERN|LAUSANNE", "IBIS", "ACCOR.COM"),
    ("3543", "Four Seasons Hotels", "LOD", 900, .5, .3, .35, "FOUR SEASONS@GENEVE", "FOUR SEASONS", "FOURSEASONS.COM"),
    ("3640", "Hyatt Hotels", "LOD", 330, .5, .8, .35, "HYATT@ZURICH", "HYATT", "HYATT.COM"),
    ("3642", "Novotel Hotels", "LOD", 190, .4, 1, .35, "NOVOTEL@ZURICH|GENEVE|BASEL|BERN", "NOVOTEL", "ACCOR.COM"),
    ("3649", "Radisson Hotels", "LOD", 220, .5, .8, .35, "RADISSON BLU@ZURICH|LUZERN", "RADISSON BLU", "RADISSONHOTELS.COM"),
    ("3710", "The Ritz-Carlton", "LOD", 850, .5, .2, .35, "RITZ-CARLTON@ZURICH", "RITZ-CARLTON", "RITZCARLTON.COM"),
    # ---- car rental (brand-specific MCCs 3351-3499 plus 7512)
    ("3355", "SIXT Car Rental", "CAR", 240, .6, 3, .6, "SIXT", "SIXT", "SIXT.COM"),
    ("3357", "Hertz", "CAR", 250, .6, 3, .6, "HERTZ", "HERTZ", "HERTZ.COM"),
    ("3366", "Budget Rent-A-Car", "CAR", 200, .6, 1.5, .6, "BUDGET", "BUDGET", "BUDGET.COM"),
    ("3381", "Europcar", "CAR", 230, .6, 3, .6, "EUROPCAR", "EUROPCAR", "EUROPCAR.COM"),
    ("3389", "Avis Rent-A-Car", "CAR", 240, .6, 3, .6, "AVIS", "AVIS", "AVIS.COM"),
    ("7512", "Car Rental Agencies", "CAR", 160, .6, 2, .6, "ENTERPRISE;MOBILITY", "ENTERPRISE", "MOBILITY.CH;ENTERPRISE.COM;GETAROUND.COM"),
    # ---- entertainment and leisure
    ("7832", "Motion Picture Theaters", "ENT", 38, .3, 3, .3, "PATHE;KITAG;ARENA CINEMAS", "", "PATHE.CH;KITAG.COM"),
    ("7922", "Theatrical Producers & Ticket Agencies", "ENT", 120, .5, 2, .8, "TICKETCORNER;STARTICKET", "", "TICKETCORNER.CH;STARTICKET.CH;EVENTIM.CH;TICKETMASTER.COM"),
    ("7941", "Sports Clubs & Promoters", "ENT", 65, .5, 1, .3, "FC BASEL 1893@BASEL;BSC YOUNG BOYS@BERN;SC BERN@BERN;ZSC LIONS@ZURICH;FC ZUERICH@ZURICH;GENEVE-SERVETTE@GENEVE;FC LUGANO@LUGANO", "", "FCB.CH;ZSCLIONS.CH"),
    ("7991", "Tourist Attractions & Exhibits", "ENT", 55, .5, 2, .3, "ZOO ZUERICH@ZURICH;KUNSTHAUS ZUERICH@ZURICH;VERKEHRSHAUS@LUZERN;FONDATION BEYELER@BASEL;MUSEE OLYMPIQUE@LAUSANNE;CHATEAU DE CHILLON@LAUSANNE;MFK BERN@BERN", "", "MUSEUM-ZH.CH;ZOO.CH"),
    ("7997", "Membership Clubs, Fitness", "ENT", 95, .3, 2, .4, "FITNESSPARK;ACTIV FITNESS;MCFIT;CLEVER FIT", "", "FITNESSPARK.CH;ACTIVFITNESS.CH"),
    ("7999", "Recreation Services (Ski, Mountain Railways)", "ENT", 95, .5, 2.5, .35, "ZERMATT BERGBAHNEN@SION;VERBIER 4 VALLEES@SION;TITLIS BAHNEN@LUZERN;JUNGFRAUBAHNEN@BERN;ANDERMATT SWISS ALPS@LUZERN", "", "SKIPASS.CH;SWISSPASS.CH"),
    # ---- clothing
    ("5651", "Family Clothing Stores", "CLO", 105, .6, 4, .25, "H&M;ZARA;C&A;MANGO;UNIQLO;TALLY WEIJL", "H&M;ZARA;UNIQLO", "ZALANDO.CH;ABOUTYOU.CH;ZARA.COM;HM.COM"),
    ("5691", "Men's & Women's Clothing Stores", "CLO", 130, .6, 3, .25, "PKZ;JACK & JONES;ESPRIT;HUGO BOSS", "", "PKZ.CH;ZALANDO.CH"),
    ("5661", "Shoe Stores", "CLO", 125, .5, 2, .25, "OCHSNER SCHUHE;DOSENBACH;BATA;FOOT LOCKER", "FOOT LOCKER", "ZALANDO.CH;SARENZA.CH"),
    ("5655", "Sports & Riding Apparel Stores", "CLO", 120, .6, 2, .3, "SPORT XX;INTERSPORT;DECATHLON;OCHSNER SPORT", "DECATHLON;INTERSPORT", "INTERSPORT.CH;BLUETOMATO.COM;DECATHLON.CH"),
    # ---- general retail
    ("5311", "Department Stores", "RET", 95, .7, 4, .15, "MANOR;GLOBUS;LOEB@BERN;COOP CITY", "", "MANOR.CH;GLOBUS.CH"),
    ("5310", "Discount Stores", "RET", 30, .6, 2, .1, "OTTOS;ACTION;TEDI;LANDI", "ACTION;TEDI", "OTTOS.CH"),
    ("5399", "General Merchandise", "RET", 52, .7, 3, .35, "LANDI;MUELLER;TCHIBO", "TCHIBO;FLYING TIGER", "AMAZON.DE;AMAZON.COM"),
    ("5942", "Book Stores", "RET", 32, .5, 1, .2, "ORELL FUESSLI;EX LIBRIS;THALIA;PAYOT", "", "ORELLFUESSLI.CH;EXLIBRIS.CH;THALIA.CH"),
    ("5945", "Hobby, Toy & Game Shops", "RET", 48, .6, 1, .2, "FRANZ CARL WEBER;LEGO STORE;MUELLER", "LEGO STORE", "FRANZCARLWEBER.CH;LEGO.COM"),
    ("5947", "Gift, Card & Novelty Shops", "RET", 45, .6, 1, .1, "FLYING TIGER;NATURE & DECOUVERTES", "FLYING TIGER;NATURE & DECOUVERTES", ""),
    ("5995", "Pet Shops, Pet Food & Supplies", "RET", 45, .6, 1, .2, "FRESSNAPF;QUALIPET", "FRESSNAPF", "ZOOPLUS.CH;FRESSNAPF.CH;QUALIPET.CH"),
    ("5940", "Bicycle Shops", "RET", 480, .8, .4, .2, "VELOPLUS;BIKE WORLD", "", "VELOPLUS.CH;BIKE-DISCOUNT.CH"),
    # ---- electronics
    ("5732", "Electronics Stores", "ELE", 260, .9, 2, .4, "MEDIAMARKT;INTERDISCOUNT;FUST;APPLE STORE;MICROSPOT", "", "MEDIAMARKT.CH;APPLE.COM;SAMSUNG.COM;FUST.CH"),
    ("5722", "Household Appliance Stores", "ELE", 400, .8, 1, .3, "FUST;MEDIAMARKT;INTERDISCOUNT", "", "FUST.CH;DIGITEC.CH"),
    # ---- digital goods and direct marketing (online only)
    ("5815", "Digital Goods: Media (Books, Movies, Music)", "DIG", 12, .4, 4, 1, "", "", "SPOTIFY.COM;AMAZON KINDLE.COM;AUDIBLE.COM;DEEZER.COM;YOUTUBE PREMIUM.COM"),
    ("5816", "Digital Goods: Games", "DIG", 16, .6, 2, 1, "", "", "STEAMGAMES.COM;PLAYSTATION NETWORK.COM;XBOX LIVE.COM;NINTENDO.COM;EPICGAMES.COM;BLIZZARD.COM"),
    ("5817", "Digital Goods: Applications", "DIG", 14, .5, 2, 1, "", "", "ADOBE.COM;DROPBOX.COM;CANVA.COM;NORDVPN.COM;OPENAI.COM;NOTION.SO"),
    ("5818", "Large Digital Goods Merchants", "DIG", 14, .5, 4, 1, "", "", "APPLE.COM/BILL;GOOGLE *PLAY;MICROSOFT.COM;AMAZON.DE PRIME"),
    ("5964", "Direct Marketing: Catalog Merchants", "DIG", 90, .7, 3, 1, "", "", "GALAXUS.CH;BRACK.CH;DIGITEC.CH;MICROSPOT.CH;CONRAD.CH"),
    ("5965", "Direct Marketing: Combination Catalog & Retail", "DIG", 75, .7, 3, 1, "", "", "SHEIN.COM;WISH.COM;ASOS.COM;OTTO.DE"),
    ("5968", "Direct Marketing: Subscription Merchants", "DIG", 25, .4, 2, 1, "", "", "NZZ.CH;TAMEDIA.CH;SPIEGEL.DE;ECONOMIST.COM;BLICK.CH"),
    ("5969", "Direct Marketing: Other", "DIG", 80, .7, 2, 1, "", "", "TEMU.COM;ALIEXPRESS.COM;LIGHTINTHEBOX.COM"),
    # ---- health, pharmacy, beauty retail
    ("5912", "Drug Stores & Pharmacies", "HLT", 38, .6, 6, .05, "AMAVITA;SUN STORE;TOPPHARM;DROPA;COOP VITALITY;BENU", "", "SHOP-APOTHEKE.CH;AMAVITA.CH"),
    ("5977", "Cosmetic Stores", "HLT", 58, .5, 2, .2, "SEPHORA;DOUGLAS;MUELLER;MARIONNAUD;KIKO", "SEPHORA;DOUGLAS;KIKO", "SEPHORA.CH;DOUGLAS.CH"),
    ("8011", "Doctors", "HLT", 190, .6, 1, 0, "MEDBASE;HIRSLANDEN PERMANENCE;SWISS MEDICAL NETWORK", "", ""),
    ("8021", "Dentists & Orthodontists", "HLT", 260, .6, 1, 0, "ZAHNARZTZENTRUM;SWISS SMILE;CLINIQUE DENTAIRE", "", ""),
    ("8043", "Opticians, Optical Goods & Eyeglasses", "HLT", 280, .6, 1, .1, "FIELMANN;VISILAB;KOCHOPTIK", "", "VISILAB.CH;FIELMANN.CH"),
    ("8062", "Hospitals", "HLT", 520, .8, .3, 0, "USZ ZUERICH@ZURICH;INSELSPITAL@BERN;CHUV@LAUSANNE;HUG GENEVE@GENEVE;USB BASEL@BASEL;KANTONSSPITAL SG@ST. GALLEN;LUKS LUZERN@LUZERN;OSPEDALE CIVICO@LUGANO", "", ""),
    # ---- home and garden
    ("5200", "Home Supply Warehouse Stores", "HOM", 85, .8, 2, .1, "JUMBO;BAUHAUS;HORNBACH;OBI;COOP BAU+HOBBY;DO IT + GARDEN", "BAUHAUS;HORNBACH;OBI", "JUMBO.CH;BAUHAUS.CH;HORNBACH.CH"),
    ("5712", "Furniture & Home Furnishings", "HOM", 420, .8, 1, .2, "IKEA;INTERIO;MOEBEL PFISTER;CONFORAMA;JYSK", "IKEA;JYSK", "IKEA.COM;WESTWING.CH;INTERIO.CH"),
    ("5719", "Misc. Home Furnishing Specialty", "HOM", 70, .7, 1.5, .2, "ZARA HOME;H&M HOME;SOSTRENE GRENE;KARE DESIGN", "ZARA HOME;H&M HOME", "ZARAHOME.COM;WESTWING.CH"),
    # ---- telecom, streaming, utilities
    ("4814", "Telecommunication Services", "TEL", 68, .4, 3, .5, "SWISSCOM;SUNRISE;SALT;YALLO;WINGO", "", "SWISSCOM.CH;SUNRISE.CH;SALT.CH;WINGO.CH"),
    ("4899", "Cable, Satellite & Streaming Services", "TEL", 18, .3, 3, 1, "", "", "NETFLIX.COM;DISNEYPLUS.COM;DAZN.COM;ZATTOO.COM;TELECLUB.CH"),
    ("4900", "Utilities: Electric, Gas, Water", "TEL", 135, .4, 2, .35, "EWZ@ZURICH;SIG@GENEVE;EWB@BERN;IWB@BASEL;EWL@LUZERN;SIL@LAUSANNE", "", "EWZ.CH;SIG-GE.CH;EWB.CH;IWB.CH"),
    # ---- services
    ("7230", "Beauty & Barber Shops", "SVC", 80, .4, 3, 0, "TONI&GUY;FRANCK PROVOST;BARBER ANGELS", "", ""),
    ("7298", "Health & Beauty Spas", "SVC", 125, .5, 1, .1, "AQUA BASILEA@BASEL;BAD RAGAZ RESORT@ST. GALLEN;THERME ZUERICH@ZURICH", "", "AQUABASILEA.CH;BAD-RAGAZ.CH"),
    ("7399", "Business Services (Misc.)", "SVC", 130, .7, 1, .4, "REGUS;WEWORK", "", "REGUS.COM;UPWORK.COM;FIVERR.COM"),
    ("2741", "Misc. Publishing & Printing", "SVC", 65, .7, .5, 1, "", "", "VISTAPRINT.CH;FLYERALARM.CH;SAXOPRINT.CH"),
    ("0742", "Veterinary Services", "SVC", 140, .6, 1, 0, "TIERSPITAL ZUERICH@ZURICH;TIERSPITAL BERN@BERN;CLINIQUE VETERINAIRE@GENEVE|LAUSANNE", "", ""),
    # ---- luxury
    ("5944", "Jewelry, Watch & Clock Stores", "LUX", 950, .9, 2, .1, "BUCHERER;SWATCH;OMEGA;ROLEX@ZURICH|GENEVE|LUGANO;CARTIER@ZURICH|GENEVE|LUGANO;TIFFANY & CO@ZURICH|GENEVE", "CARTIER;TIFFANY & CO;SWAROVSKI", "BUCHERER.COM;SWATCH.COM"),
    ("5621", "Women's Ready-to-Wear Stores", "LUX", 420, .7, 2, .2, "MAX MARA@ZURICH|GENEVE|LUGANO;PRADA@ZURICH|GENEVE|LUGANO;BURBERRY@ZURICH|GENEVE;CHANEL@ZURICH|GENEVE", "", "MAXMARA.COM;NET-A-PORTER.COM"),
    ("5631", "Women's Accessory & Specialty Shops", "LUX", 320, .7, 1, .2, "LONGCHAMP@ZURICH|GENEVE;FURLA@ZURICH|GENEVE|BASEL;COACH@ZURICH|GENEVE", "", "FURLA.COM;LONGCHAMP.COM"),
    ("5948", "Luggage & Leather Goods Stores", "LUX", 380, .7, 1, .2, "LOUIS VUITTON@ZURICH|GENEVE|LUGANO;RIMOWA@ZURICH|GENEVE|BASEL;HERMES@ZURICH|GENEVE", "LOUIS VUITTON;RIMOWA", "RIMOWA.COM;LOUISVUITTON.COM"),
    # ---- cash
    ("6011", "ATM Cash Withdrawal", "CSH", 250, .5, 4, 0, "UBS;ZKB;RAIFFEISEN;POSTFINANCE;MIGROS BANK;BCV@LAUSANNE|GENEVE|SION", "", ""),
    ("6010", "Manual Cash Disbursement (Bank Counter)", "CSH", 450, .5, 1, 0, "UBS;ZKB;RAIFFEISEN;POSTFINANCE", "", ""),
    # ---- insurance, education, government, charity
    ("6300", "Insurance Sales, Underwriting & Premiums", "FIN", 330, .35, 2, .45, "HELSANA;CSS VERSICHERUNG;SWICA;VISANA;SANITAS;ZURICH VERSICHERUNG;HELVETIA;MOBILIAR;AXA;ALLIANZ SUISSE", "", "HELSANA.CH;CSS.CH;SWICA.CH;VISANA.CH;SANITAS.CH"),
    ("8211", "Elementary & Secondary Schools", "EDU", 2200, .7, .3, .1, "ZURICH INTL SCHOOL@ZURICH;INTL SCHOOL OF GENEVA@GENEVE;BASEL INTL SCHOOL@BASEL;ISZL@ZUG|LUZERN", "", "ISZL.COM;ZIS.CH"),
    ("8220", "Colleges, Universities & Professional Schools", "EDU", 800, .6, .4, .2, "ETH ZUERICH@ZURICH;UNIVERSITAET ZUERICH@ZURICH;UNIVERSITAET BERN@BERN;UNIL@LAUSANNE;UNIGE@GENEVE;UNIVERSITAET BASEL@BASEL", "", "ETHZ.CH;UZH.CH"),
    ("8299", "Schools & Educational Services (Misc.)", "EDU", 380, .6, 1.5, .3, "MIGROS KLUBSCHULE;BERLITZ;ECOLE-CLUB MIGROS@GENEVE|LAUSANNE|FRIBOURG", "BERLITZ", "UDEMY.COM;COURSERA.ORG;DUOLINGO.COM;KLUBSCHULE.CH"),
    ("8351", "Child Care Services", "EDU", 900, .5, 1, .6, "GLOBEGARDEN@ZURICH|ZUG|BASEL;KIHZ@ZURICH|BERN", "", "GLOBEGARDEN.CH;KIHZ.CH"),
    ("9311", "Tax Payments", "GOV", 3200, .8, .4, .3, "STEUERAMT ZUERICH@ZURICH;STEUERVERW BERN@BERN;ADMIN FISCALE GENEVE@GENEVE;STEUERVERW BASEL-STADT@BASEL;IMPOTS VAUD@LAUSANNE", "", "ZH.CH;BE.CH;GE.CH"),
    ("9399", "Government Services (not elsewhere classified)", "GOV", 150, .7, 1, .3, "STRASSENVERKEHRSAMT@ZURICH|BERN;SERVICE DES AUTOMOBILES@LAUSANNE|GENEVE;MIGRATIONSAMT@ZURICH|BASEL", "", "EGOV.CH"),
    ("9402", "Postal Services", "GOV", 28, .6, 2, .1, "POST CH", "", "POST.CH"),
    ("9222", "Fines", "GOV", 80, .5, .5, .1, "STADTPOLIZEI ZUERICH@ZURICH;POLICE MUNICIPALE@LAUSANNE|GENEVE;KANTONSPOLIZEI@BERN|BASEL|LUZERN", "", ""),
    ("8398", "Charitable & Social Service Organizations", "GOV", 60, .8, 1.2, .5, "WWF SCHWEIZ;CARITAS;UNICEF SUISSE;GREENPEACE;ROTES KREUZ", "", "WWF.CH;CARITAS.CH;UNICEF.CH;GREENPEACE.CH"),
    ("8641", "Civic, Social & Fraternal Associations", "GOV", 120, .6, .5, .2, "ROTARY CLUB;LIONS CLUB;SCHWEIZER ALPEN-CLUB", "", "SAC-CAS.CH"),
    ("8675", "Automobile Associations", "GOV", 150, .4, .7, .5, "TCS;ACS", "", "TCS.CH"),
]

# Foreign (non-Swiss) acceptors: country-specific brands, optionally overridden for a city.  Only genuinely international brands live in 'intl'.
LOCAL = {
    "FRA": {"5411": "CARREFOUR;MONOPRIX;AUCHAN;E LECLERC", "5499": "CARREFOUR CITY;FRANPRIX", "5812": "LE COMPTOIR GENERAL;BOUILLON CHARTIER;HIPPOPOTAMUS",
            "5814": "MCDONALDS;QUICK;PAUL", "5541": "TOTAL;ESSO", "5542": "TOTAL ACCESS;E LECLERC", "4111": "RATP", "4112": "SNCF", "4121": "G7 TAXI;UBER",
            "5311": "GALERIES LAFAYETTE;PRINTEMPS", "5651": "ZARA;H&M;KIABI", "5661": "ANDRE;MINELLI", "5912": "PHARMACIE PRINCIPALE;PHARMACIE DU CENTRE",
            "5977": "SEPHORA;MARIONNAUD", "5200": "LEROY MERLIN;CASTORAMA;BRICO DEPOT", "5944": "BOUCHERON;CHAUMET;CARTIER", "6011": "BNP PARIBAS;SOCIETE GENERALE;CREDIT AGRICOLE",
            "5732": "FNAC;BOULANGER;DARTY", "7832": "UGC;PATHE;GAUMONT", "4784": "VINCI AUTOROUTES;APRR;SANEF", "7523": "INDIGO;SAEMES;Q-PARK", "5655": "DECATHLON;INTERSPORT"},
    "ITA": {"5411": "ESSELUNGA;CONAD;COOP ITALIA;CARREFOUR", "5499": "SPAR;CONAD CITY", "5462": "PRINCI", "5812": "EATALY;AUTOGRILL;SPONTINI",
            "5814": "MCDONALDS;AUTOGRILL;BURGER KING", "5541": "ENI;Q8;IP", "5542": "ENI;IP;TAMOIL", "4112": "TRENITALIA;ITALO", "4121": "FREE NOW;UBER",
            "5311": "LA RINASCENTE;COIN", "5651": "OVS;ZARA;H&M", "5661": "GEOX;FOOT LOCKER", "5912": "FARMACIA COMUNALE;FARMACIA CENTRALE", "5977": "SEPHORA;KIKO",
            "5200": "LEROY MERLIN;BRICOCENTER", "5944": "BVLGARI;DAMIANI", "6011": "INTESA SANPAOLO;UNICREDIT", "5732": "MEDIAWORLD;EURONICS;UNIEURO",
            "7832": "THE SPACE CINEMA;UCI CINEMAS", "4784": "AUTOSTRADE PER L ITALIA", "7523": "INDIGO;APCOA", "5655": "DECATHLON;INTERSPORT"},
    "DEU": {"5411": "REWE;EDEKA;LIDL;ALDI SUED", "5499": "REWE TO GO", "5462": "KAMPS;BACKWERK;BREZELKOENIG", "5812": "VAPIANO;BLOCK HOUSE;HARD ROCK CAFE",
            "5814": "MCDONALDS;BURGER KING;BACKWERK", "5541": "ARAL;SHELL;JET", "5542": "ARAL;JET;TOTAL", "4112": "DB BAHN", "4121": "FREE NOW;UBER;BOLT",
            "5311": "GALERIA;KADEWE", "5651": "H&M;C&A;PEEK & CLOPPENBURG", "5661": "DEICHMANN;ECCO", "5912": "DM;ROSSMANN", "5977": "DOUGLAS;ROSSMANN",
            "5200": "OBI;HORNBACH;BAUHAUS", "5944": "CHRISTIAN BAUER;WEMPE", "6011": "DEUTSCHE BANK;COMMERZBANK;SPARKASSE", "5732": "MEDIA MARKT;SATURN",
            "7832": "CINEMAXX;CINESTAR", "7523": "APCOA;CONTIPARK;INDIGO", "5655": "DECATHLON;INTERSPORT"},
    "AUT": {"5411": "BILLA;SPAR;HOFER;MERKUR", "5462": "ANKER;STROECK", "5812": "FIGLMUELLER;PLACHUTTA;CAFE CENTRAL", "5814": "MCDONALDS;BURGER KING",
            "5541": "OMV;SHELL;BP", "5542": "OMV;ENI", "4111": "WIENER LINIEN", "4112": "OEBB", "4121": "TAXI 40100;UBER;BOLT", "5311": "STEFFL;GALERIA",
            "5651": "H&M;C&A", "5661": "DEICHMANN", "5912": "BIPA;DM", "5977": "BIPA;DOUGLAS", "5200": "BAUHAUS;HORNBACH;OBI", "5944": "WEMPE;SWAROVSKI",
            "6011": "ERSTE BANK;BANK AUSTRIA;RAIFFEISEN", "5732": "MEDIA MARKT;HARTLAUER", "7832": "CINEPLEXX;VILLAGE CINEMAS", "4784": "ASFINAG", "7523": "APCOA;Q-PARK"},
    "ESP": {"5411": "MERCADONA;CARREFOUR;DIA;LIDL", "5462": "PANS & COMPANY", "5812": "LA TAGLIATELLA;100 MONTADITOS", "5814": "MCDONALDS;BURGER KING;TELEPIZZA",
            "5541": "REPSOL;CEPSA;BP", "5542": "REPSOL;CEPSA", "4111": "TMB", "4112": "RENFE", "4121": "CABIFY;FREE NOW;UBER", "5311": "EL CORTE INGLES",
            "5651": "ZARA;MANGO;PULL&BEAR", "5661": "CAMPER;FOOT LOCKER", "5912": "FARMACIA;FARMACIA 24H", "5977": "SEPHORA;DOUGLAS", "5200": "LEROY MERLIN;BRICOMART",
            "5944": "TOUS;SWAROVSKI", "6011": "CAIXABANK;SANTANDER;BBVA", "5732": "MEDIA MARKT;FNAC", "7832": "CINESA;YELMO", "4784": "AUTOPISTAS", "7523": "SABA;INDIGO", "5655": "DECATHLON"},
    "PRT": {"5411": "PINGO DOCE;CONTINENTE;LIDL", "5462": "PADARIA PORTUGUESA", "5812": "TIME OUT MARKET;CERVEJARIA RAMIRO", "5814": "MCDONALDS;BURGER KING",
            "5541": "GALP;REPSOL;BP", "4111": "CARRIS;METROPOLITANO DE LISBOA", "4112": "CP COMBOIOS", "4121": "BOLT;UBER;FREE NOW", "5311": "EL CORTE INGLES",
            "5651": "ZARA;H&M;MANGO", "5912": "FARMACIA", "5977": "SEPHORA;DOUGLAS", "6011": "MILLENNIUM BCP;CGD;SANTANDER", "4784": "VIA VERDE", "7523": "EMEL;INDIGO",
            "7832": "UCI CINEMAS;CINEMAS NOS"},
    "GBR": {"5411": "TESCO;SAINSBURYS;WAITROSE;ASDA", "5499": "TESCO EXPRESS;SAINSBURYS LOCAL;COSTCUTTER", "5462": "GREGGS;PAUL;PRET A MANGER", "5812": "WAGAMAMA;PIZZA EXPRESS;DISHOOM",
            "5814": "MCDONALDS;STARBUCKS;GREGGS;PRET A MANGER", "5541": "BP;SHELL;ESSO", "4111": "TFL", "4112": "LNER;GWR;AVANTI WEST COAST", "4121": "UBER;BOLT;FREE NOW;ADDISON LEE",
            "5311": "SELFRIDGES;HARRODS;JOHN LEWIS;LIBERTY", "5651": "H&M;PRIMARK;UNIQLO;NEXT", "5661": "CLARKS;OFFICE", "5912": "BOOTS;SUPERDRUG", "5977": "SPACE NK;BOOTS;SEPHORA",
            "5200": "B&Q;WICKES", "5944": "GRAFF;GARRARD;GOLDSMITHS", "6011": "BARCLAYS;HSBC;LLOYDS BANK;NATWEST", "5732": "CURRYS;APPLE STORE", "7832": "ODEON;VUE;CINEWORLD",
            "4784": "DART CHARGE", "7523": "NCP;APCOA;Q-PARK", "5655": "DECATHLON;SPORTS DIRECT"},
    "USA": {"5411": "WHOLE FOODS;TRADER JOES;KROGER;SAFEWAY;WALMART SUPERCENTER", "5499": "7-ELEVEN;WAWA", "5462": "PANERA BREAD", "5812": "SHAKE SHACK;CHIPOTLE;THE CHEESECAKE FACTORY",
            "5814": "MCDONALDS;STARBUCKS;DUNKIN;SUBWAY;CHICK-FIL-A", "5541": "SHELL;EXXONMOBIL;CHEVRON;MOBIL", "5542": "SHELL;CHEVRON;EXXONMOBIL", "4111": "MTA", "4112": "AMTRAK",
            "4121": "UBER;LYFT;YELLOW CAB", "5311": "MACYS;NORDSTROM;BLOOMINGDALES;SAKS FIFTH AVENUE", "5651": "GAP;OLD NAVY;H&M;UNIQLO;ZARA", "5661": "NIKE;FOOT LOCKER;DSW",
            "5912": "CVS PHARMACY;WALGREENS;RITE AID", "5977": "SEPHORA;ULTA BEAUTY", "5200": "HOME DEPOT;LOWES", "5944": "TIFFANY & CO;HARRY WINSTON", "6011": "CHASE;BANK OF AMERICA;WELLS FARGO;CITIBANK",
            "5732": "APPLE STORE;BEST BUY", "7832": "AMC THEATRES;REGAL", "4784": "E-ZPASS;SUNPASS", "7523": "IMPARK;SP PLUS;PARKMOBILE", "5655": "NIKE;DECATHLON"},
    "THA": {"5411": "BIG C;TOPS;LOTUS", "5499": "7-ELEVEN;FAMILYMART", "5812": "MK RESTAURANTS;S&P SYNDICATE", "5814": "MCDONALDS;STARBUCKS;KFC", "5541": "PTT;SHELL;BANGCHAK",
            "5542": "PTT;SHELL", "4111": "BTS SKYTRAIN;MRT", "4112": "STATE RAILWAY THAILAND", "4121": "GRAB;BOLT;BANGKOK TAXI", "5311": "CENTRAL DEPT STORE;ROBINSON", "5651": "UNIQLO;H&M;ZARA",
            "5912": "BOOTS;WATSONS", "5977": "WATSONS;SEPHORA", "6011": "BANGKOK BANK;KASIKORN BANK;SIAM COMMERCIAL BANK", "5732": "POWER BUY", "7832": "MAJOR CINEPLEX;SF CINEMA"},
}
LOCAL_CITY = {   # city-specific overrides (hotels, sights, local transport)
    "PARIS": {"7011": "HOTEL LE MEURICE;HOTEL LUTETIA;PLAZA ATHENEE", "7991": "MUSEE DU LOUVRE;TOUR EIFFEL;DISNEYLAND PARIS"},
    "MILANO": {"7011": "PRINCIPE DI SAVOIA;GRAND HOTEL ET DE MILAN", "7991": "DUOMO DI MILANO;TEATRO ALLA SCALA", "4111": "ATM MILANO"},
    "ROMA": {"7011": "HOTEL DE RUSSIE;HOTEL EDEN", "7991": "MUSEI VATICANI;COLOSSEO", "4111": "ATAC ROMA"},
    "MUENCHEN": {"7011": "BAYERISCHER HOF;HOTEL VIER JAHRESZEITEN", "7991": "DEUTSCHES MUSEUM;SCHLOSS NYMPHENBURG", "4111": "MVG", "5812": "HOFBRAEUHAUS;AUGUSTINER KELLER;PAULANER BRAEUSTUBERL"},
    "BERLIN": {"7011": "HOTEL ADLON KEMPINSKI;HOTEL DE ROME", "7991": "PERGAMONMUSEUM;REICHSTAG KUPPEL", "4111": "BVG", "5311": "KADEWE"},
    "WIEN": {"7011": "HOTEL SACHER;HOTEL IMPERIAL", "7991": "SCHLOSS SCHOENBRUNN;KHM WIEN"},
    "BARCELONA": {"7011": "HOTEL ARTS BARCELONA;HOTEL CLARIS", "7991": "SAGRADA FAMILIA;PARK GUELL"},
    "LISBOA": {"7011": "HOTEL AVENIDA PALACE;PESTANA PALACE", "7991": "TORRE DE BELEM;OCEANARIO LISBOA"},
    "LONDON": {"7011": "THE SAVOY;CLARIDGES", "7991": "LONDON EYE;TOWER OF LONDON"},
    "NEW YORK": {"7011": "THE PLAZA HOTEL;THE PIERRE", "7991": "EMPIRE STATE BUILDING;THE MET"},
    "MIAMI": {"7011": "FONTAINEBLEAU MIAMI;THE SETAI", "7991": "PEREZ ART MUSEUM;MIAMI SEAQUARIUM", "4111": "MIAMI-DADE TRANSIT"},
    "BANGKOK": {"7011": "MANDARIN ORIENTAL;THE PENINSULA BANGKOK", "7991": "GRAND PALACE;WAT ARUN"},
    "KONSTANZ": {"4111": "STADTWERKE KONSTANZ"}, "LOERRACH": {"4111": "SWEG"},
}

BRANCHES = {   # code -> (home city, language, weight)
    "CHZH": ("ZURICH", "DE", .26), "CHGE": ("GENEVE", "FR", .11), "CHBS": ("BASEL", "DE", .10),
    "CHBE": ("BERN", "DE", .10), "CHLU": ("LUZERN", "DE", .07), "CHVD": ("LAUSANNE", "FR", .10),
    "CHTI": ("LUGANO", "IT", .06), "CHSG": ("ST. GALLEN", "DE", .06), "CHZG": ("ZUG", "DE", .04),
    "CHFR": ("FRIBOURG", "FR", .03), "CHNE": ("NEUCHATEL", "FR", .03), "CHVS": ("SION", "FR", .04),
}
DOM_CITIES = [v[0] for v in BRANCHES.values()]
FOREIGN = {   # city -> (ISO3, ccy)
    "PARIS": ("FRA", "EUR"), "MILANO": ("ITA", "EUR"), "ROMA": ("ITA", "EUR"), "MUENCHEN": ("DEU", "EUR"),
    "BERLIN": ("DEU", "EUR"), "WIEN": ("AUT", "EUR"), "BARCELONA": ("ESP", "EUR"), "LISBOA": ("PRT", "EUR"),
    "LONDON": ("GBR", "GBP"), "NEW YORK": ("USA", "USD"), "MIAMI": ("USA", "USD"), "BANGKOK": ("THA", "THB"),
    "KONSTANZ": ("DEU", "EUR"), "LOERRACH": ("DEU", "EUR"), "COMO": ("ITA", "EUR"), "ANNEMASSE": ("FRA", "EUR"),
}
BORDER = ["KONSTANZ", "LOERRACH", "COMO", "ANNEMASSE"]
TRIP_CITIES = ["PARIS", "MILANO", "ROMA", "MUENCHEN", "BERLIN", "WIEN", "BARCELONA", "LISBOA", "LONDON", "NEW YORK", "MIAMI", "BANGKOK"]
TRIP_W = [10, 9, 7, 6, 4, 6, 8, 5, 9, 6, 3, 4]
ONLINE_FOREIGN = [("DUBLIN", "IRL", "EUR"), ("AMSTERDAM", "NLD", "EUR"), ("LUXEMBOURG", "LUX", "EUR"), ("SAN FRANCISCO", "USA", "USD")]
ONLINE_HQ = ["ZURICH", "LAUSANNE", "ZUG", "BASEL", "BERN"]


def parse_brands(s):
    out = []
    for i, tok in enumerate(t.strip() for t in s.split(";") if t.strip()):
        cities = None
        if "@" in tok:
            tok, cs = tok.split("@")
            cities = set(cs.split("|"))
        assert len(tok) <= 23, tok
        out.append((tok, cities, 1.0 / (i + 1) ** .8))
    return out


MCCS, MCC_INFO, BRANDS = [], {}, {}
for (_m, _n, _g, _med, _sig, _w, _ecom, _ch, _intl, _on) in MCCDEF:
    _chb, _onb = parse_brands(_ch), parse_brands(_on)
    for _b in _chb:
        assert "." not in _b[0] and "*" not in _b[0], _b          # physical names never look like a web name
    for _b in _onb:
        assert "." in _b[0] or "*" in _b[0], _b                   # online names always do
    if not _onb:
        _ecom = 0
    elif not _chb:
        _ecom = 1
    MCCS.append((_m, _n, _g, _med, _sig, _w, _ecom))
    MCC_INFO[_m] = dict(name=_n, g=_g, med=_med, sig=_sig, ecom=_ecom)
    BRANDS[_m] = dict(ch=_chb, intl=parse_brands(_intl), on=_onb)
assert len({m[0] for m in MCCS}) == len(MCCS)
GROUP_MCCS = {}
for _g in GCODES:
    _l = [m for m in MCCS if m[2] == _g]
    GROUP_MCCS[_g] = ([m[0] for m in _l], [m[5] for m in _l])
GROUP_MED = {g: sum(MCC_INFO[m]["med"] * w for m, w in zip(*GROUP_MCCS[g])) / sum(GROUP_MCCS[g][1]) for g in GCODES}
ONLINE_ONLY = {m for m, i in MCC_INFO.items() if i["ecom"] >= 1}
PHYS_MCC = [m for m, i in MCC_INFO.items() if i["ecom"] < 1]
AIRLINE_MCCS = [m[0] for m in MCCS if m[2] == "AIR" and m[0] not in ("4722", "4411", "4582")]
AIR_DEFAULT_W = {m[0]: m[5] for m in MCCS if m[0] in AIRLINE_MCCS}
HOTEL_MCCS = [m[0] for m in MCCS if m[2] == "LOD"]
CAR_MCCS = [m[0] for m in MCCS if m[2] == "CAR"]
ECOM_GROUPS = {"CLO", "RET", "ELE", "HOM", "LUX", "ENT", "DIG", "HLT"}      # groups where a shopper / digital persona shifts purchases online
BORDER_MASK = [1.0 if g in {"GRO", "FUE", "RET", "DIN", "CLO"} else 0.0 for g in GCODES]
FOREIGN_MASK = [0.0] * len(GCODES)       # filled after the merchants exist (build_merchants)

# transactionTypeCode lookup: code, name, type_group, debit/credit.   (name is documentation only, not a column)
TXN_TYPES = [
    ("1010", "Debit interest", "INTR", "DEBT"), ("1020", "Credit interest", "INTR", "CRED"),
    ("1030", "Retail purchase (POS and e-commerce)", "PRES", "DEBT"), ("1040", "Cash withdrawal (ATM / bank counter)", "PRES", "DEBT"),
    ("1050", "Merchant refund", "PRES", "CRED"), ("1060", "Annual card fee", "NO", "DEBT"),
    ("1070", "Cash withdrawal fee", "NO", "DEBT"), ("1080", "Payment received", "PYMT", "CRED"),
    ("1090", "Payment reversal", "PYMT", "DEBT"), ("1100", "Fee reversal", "NO", "CRED"),
]

# --------------------------------------------------------------------------- lifestyle personas (macro) and hidden micro-personas
# Macro lifestyles = what the clustering should find.  Revolver and Declining are NOT lifestyles: they are payment / trend overlays (see build_profiles).
LIFESTYLES = ["HIGH_VALUE", "SHOPPER", "TRAVELER", "DINING_EVERYDAY", "DIGITAL", "LOW_ACTIVITY"]
LSHARE = [.13, .18, .14, .27, .15, .13]
BASE_TXN = {"HIGH_VALUE": 27, "SHOPPER": 19, "TRAVELER": 15, "DINING_EVERYDAY": 21, "DIGITAL": 15, "LOW_ACTIVITY": 6}
TICKET = {"HIGH_VALUE": 1.35, "SHOPPER": 1.0, "TRAVELER": 1.2, "DINING_EVERYDAY": .9, "DIGITAL": .9, "LOW_ACTIVITY": .8}
WALLET_P = {"HIGH_VALUE": .25, "SHOPPER": .2, "TRAVELER": .25, "DINING_EVERYDAY": .15, "DIGITAL": .5, "LOW_ACTIVITY": .05}
TRIP_P = {"HIGH_VALUE": .2, "SHOPPER": .05, "TRAVELER": .35, "DINING_EVERYDAY": .05, "DIGITAL": .05, "LOW_ACTIVITY": .02}
BORDER_P = {"HIGH_VALUE": .03, "SHOPPER": .05, "TRAVELER": .03, "DINING_EVERYDAY": .06, "DIGITAL": .02, "LOW_ACTIVITY": .02}
ECOM_ADD = {"HIGH_VALUE": .05, "SHOPPER": .2, "TRAVELER": .05, "DINING_EVERYDAY": 0.0, "DIGITAL": .25, "LOW_ACTIVITY": 0.0}
AGE_MU = {"HIGH_VALUE": (52, 10), "SHOPPER": (38, 11), "TRAVELER": (47, 12), "DINING_EVERYDAY": (42, 13), "DIGITAL": (32, 8), "LOW_ACTIVITY": (52, 18)}
TIER_P = {"HIGH_VALUE": [0, .1, .45, .45], "SHOPPER": [.35, .4, .2, .05], "TRAVELER": [.2, .3, .4, .1], "DINING_EVERYDAY": [.4, .35, .2, .05],
          "DIGITAL": [.5, .35, .15, 0], "LOW_ACTIVITY": [.7, .3, 0, 0]}
ADD_CARD_P = {"HIGH_VALUE": .3, "DINING_EVERYDAY": .3}
#        GRO DIN FUE TRN AIR LOD CAR ENT CLO RET ELE DIG HLT HOM TEL SVC LUX CSH FIN EDU GOV
GW = {
    "HIGH_VALUE":      [8, 16, 3, 2, 2, 2, .5, 6, 8, 4, 4, 3, 4, 3, 2, 5, 14, 2.5, 2, 3, 1.5],
    "SHOPPER":         [12, 7, 3, 3, .4, .3, .1, 3, 18, 16, 10, 10, 3, 6, 2, 1.5, 2, 2.5, 1, .5, .5],
    "TRAVELER":        [9, 15, 4, 8, 3, 2, 1, 6, 5, 4, 2, 3, 2, 1, 2, 2, 3, 6, 1, .3, .5],
    "DINING_EVERYDAY": [28, 24, 7, 6, .3, .2, .1, 4, 3, 3, 1, 3, 6, 3, 3, 3, .3, 5, 1.5, 1, .7],
    "DIGITAL":         [9, 8, 2, 4, .5, .3, .1, 5, 6, 6, 12, 22, 2, 2, 5, 1, .5, 2, 1, 1.5, .3],
    "LOW_ACTIVITY":    [28, 7, 10, 5, .2, .1, .1, 2, 3, 3, 1, 2, 8, 2, 8, 2, .1, 10, 3, .3, 1],
}
GW = {k: [x / sum(v) for x in v] for k, v in GW.items()}
SEASON = {1: .92, 2: .90, 3: .98, 4: 1, 5: 1, 6: 1, 7: 1.03, 8: 1.03, 9: .98, 10: 1, 11: 1.08, 12: 1.25}
TRIP_SEASON = {1: .6, 2: .7, 3: .8, 4: 1.3, 5: .8, 6: .9, 7: 1.6, 8: 1.6, 9: .7, 10: 1.3, 11: .6, 12: 1.5}
BUS_SEASON = {1: .9, 2: 1.0, 3: 1.0, 4: .8, 5: 1.0, 6: 1.0, 7: .5, 8: .4, 9: 1.1, 10: 1.1, 11: 1.0, 12: .6}
FLAT = {m: 1.0 for m in range(1, 13)}
WK_DEFAULT = [1, 1, 1, 1, 1.15, 1.35, .55]            # Mon..Sun  (Swiss shops are closed on Sundays)
WK_WEEKDAY = [1.5, 1.5, 1.5, 1.5, 1.2, .45, .15]
WK_NIGHT = [.5, .5, .6, .9, 1.8, 2.2, 1.2]
W3 = {1: [1], 2: [.65, .35], 3: [.5, .3, .2]}
HOTELW_DEFAULT = {"7011": 6, "3504": 1, "3509": 1, "3533": 1, "3642": 1, "3502": 1}
HOTELW_BUS = {"3504": 3, "3509": 3, "3533": 1.5, "3642": 1.5, "3512": 1.2, "3649": 1, "7011": 3, "3503": 1}
HOTELW_LEI = {"7011": 4, "3502": 1.5, "3533": 1.5, "3642": 1, "3509": 1, "3504": 1, "3640": .5}
HOTELW_LUX = {"7011": 4, "3504": 2, "3543": 1, "3710": .8, "3512": 1, "3509": 1.5}
AIRW_BUS = {"3015": 6, "3008": 3, "3010": 1.5, "3007": 1.5, "3005": 1.5, "3051": 1, "3245": 1}
AIRW_LEI = {"3245": 4, "3246": 2.5, "3015": 3, "4511": 3, "3007": 1, "3008": 1, "3047": 1, "3026": .8}
BUS_CITIES = ["LONDON", "MUENCHEN", "PARIS", "BERLIN", "WIEN", "MILANO", "NEW YORK", "BARCELONA"]
BUS_W = [9, 7, 8, 5, 4, 6, 5, 2]
RW_CITIES = ["MUENCHEN", "MILANO", "PARIS", "WIEN", "ROMA"]
RW_W = [8, 8, 6, 4, 2]
TRIP_DEFAULT = dict(p=None, season=TRIP_SEASON, nights=(3, 9), wkday=False, cities=TRIP_CITIES, cw=TRIP_W, share=.55, flight_p=1.0, car_p=0.0,
                    hotelw=HOTELW_DEFAULT, airw=None)

# Hidden micro-personas (labels go to the ground-truth file only).  Each one changes REAL behaviour so that a model can find it:
#   gm = group multipliers, mm = MCC multipliers, ecom_mcc = extra online probability per MCC, wk = weekday profile, late = evening bias,
#   lunch = lunch-time bias, subs = probability of a fixed monthly subscription per MCC, trip = overrides of the trip pattern
MICRO = {
    "HIGH_VALUE": {
        "LUXURY_COLLECTOR": dict(gm={"LUX": 2.5, "CLO": 1.3}, ticket=1.2, trip=dict(hotelw=HOTELW_LUX)),
        "FINE_DINING_SOCIAL": dict(gm={"DIN": 1.8, "ENT": 2.0}, mm={"5813": 2.0}, late=True, wk=WK_NIGHT),
        "AFFLUENT_FAMILY": dict(gm={"EDU": 6.0, "HLT": 1.8, "GRO": 1.4, "HOM": 1.5}, subs={"8351": .6, "7997": .5}),
    },
    "SHOPPER": {
        "FASHION_ENTHUSIAST": dict(gm={"CLO": 2.0, "LUX": 1.5}, ecom=.1),
        "ONLINE_MARKETPLACE_SHOPPER": dict(gm={"RET": 1.3, "DIG": 1.5}, ecom=.35, late=True),
        "HOME_AND_HOBBY": dict(gm={"HOM": 3.0, "RET": 1.4}, mm={"5200": 2.0, "5995": 2.0, "5945": 2.0, "5940": 3.0}),
    },
    "TRAVELER": {
        "BUSINESS_TRAVELER": dict(trip=dict(p=.6, season=BUS_SEASON, nights=(1, 3), wkday=True, cities=BUS_CITIES, cw=BUS_W, share=.5, flight_p=.9,
                                            car_p=.15, hotelw=HOTELW_BUS, airw=AIRW_BUS),
                                  wk=WK_WEEKDAY, gm={"TRN": 1.5, "DIN": 1.2}, mm={"4121": 2.0, "4112": 2.0}, ticket=1.3),
        "LEISURE_FAMILY_TRAVELER": dict(trip=dict(p=.3, season=TRIP_SEASON, nights=(5, 12), share=.6, flight_p=.9, car_p=.5, hotelw=HOTELW_LEI, airw=AIRW_LEI),
                                        gm={"ENT": 2.0, "GRO": 1.2}, mm={"7999": 3.0, "7991": 2.0}),
        "ROAD_WARRIOR": dict(trip=dict(p=.5, season=FLAT, nights=(1, 3), cities=RW_CITIES, cw=RW_W, share=.7, flight_p=.1, car_p=0.0),
                             gm={"FUE": 3.5}, mm={"4784": 8.0, "7523": 3.0, "5542": 2.0}),
    },
    "DINING_EVERYDAY": {
        "BUDGET_GROCERY_PLANNER": dict(gm={"GRO": 1.6, "DIN": .5}, ticket=.85, txn=1.15),
        "LUNCH_AND_COMMUTE": dict(gm={"DIN": 1.3, "TRN": 2.0}, mm={"5814": 2.0, "5462": 3.0, "4111": 3.0}, wk=WK_WEEKDAY, lunch=True),
        "DELIVERY_AND_NIGHTLIFE": dict(gm={"DIN": 1.4}, mm={"5813": 4.0}, ecom_mcc={"5812": .55, "5814": .5}, wk=WK_NIGHT, late=True),
    },
    "DIGITAL": {
        "SUBSCRIPTION_STACKER": dict(subs={"4899": 1.0, "5815": .9, "5818": .8, "5817": .6, "5968": .4}, gm={"DIG": .6}),
        "GADGET_SHOPPER": dict(gm={"ELE": 3.0}, ecom_mcc={"5732": .5, "5722": .4}, ticket=1.15),
        "GAMER": dict(mm={"5816": 6.0, "5815": 2.0}, gm={"ENT": .6}, late=True),
    },
    "LOW_ACTIVITY": {
        "ESSENTIALS_ONLY": dict(),
        "SEASONAL_SPENDER": dict(season={12: 2.8, 7: 1.6, 8: 1.6}),
    },
}
# fixed monthly payments (subscriptions, telecom, health insurance, ...): probability by lifestyle, CHF price range
BASE_SUBS = {"4814": .55, "6300": .3, "4899": .18, "5815": .12, "5818": .1, "5817": .05, "7997": .1, "5968": .05, "8351": .04, "4900": .05}
LS_SUBS = {"HIGH_VALUE": {"6300": .45, "7997": .3, "5968": .2}, "DIGITAL": {"4899": .55, "5815": .45, "5818": .4, "5817": .25},
           "LOW_ACTIVITY": {"4814": .65, "6300": .35, "4899": .08, "5815": .05, "5818": .04, "7997": .03}}
SUB_PRICE = {"4814": (30, 90), "6300": (260, 520), "4899": (13, 25), "5815": (9, 15), "5818": (3, 20), "5817": (8, 35), "7997": (60, 130),
             "5968": (15, 45), "8351": (600, 1600), "4900": (80, 200)}

# --------------------------------------------------------------------------- merchants (acceptors live inside transactions, there is no merchant table)
M_PHYS, M_ONLINE, DOM_ALL, FAVS = {}, {}, {}, {}
_used_mid, _used_term = set(), set()


def new_merchant(name, city, country, ccy, mcc, online, w=1.0):
    while True:
        mid = digits(15)
        if mid not in _used_mid:
            _used_mid.add(mid)
            break
    terms = []
    if not online:                                  # a physical acceptor always has 1-3 terminals; an online one has none
        for _ in range(R.randint(1, 3)):
            while True:
                t = digits(8)
                if t not in _used_term:
                    _used_term.add(t)
                    terms.append(t)
                    break
    return dict(id=mid, name=name, brand=name, city=city, country=country, ccy=ccy, mcc=mcc, terminals=terms, online=online, w=w)


def online_loc(name):
    """where an online brand is registered: .CH = Switzerland, .DE/.AT = Germany/Austria, everything else = an EU / US hub"""
    n = name.upper()
    if ".CH" in n:
        return R.choice(ONLINE_HQ), "CHE", "CHF"
    if n.endswith(".DE"):
        return "BERLIN", "DEU", "EUR"
    if n.endswith(".AT"):
        return "WIEN", "AUT", "EUR"
    return ONLINE_FOREIGN[sum(map(ord, n)) % len(ONLINE_FOREIGN)]


def build_merchants():
    for mcc in MCC_INFO:
        b = BRANDS[mcc]
        for (name, cities, w) in b["ch"]:
            for city in DOM_CITIES:
                if cities is None or city in cities:
                    m = new_merchant(name, city, "CHE", "CHF", mcc, False, w)
                    M_PHYS.setdefault((city, mcc), []).append(m)
                    DOM_ALL.setdefault(mcc, []).append(m)
        for (name, _c, w) in b["on"]:
            city, iso, ccy = online_loc(name)
            M_ONLINE.setdefault(mcc, []).append(new_merchant(name, city, iso, ccy, mcc, True, w))
        pool = b["ch"] if b["ch"] else b["on"]
        FAVS[mcc] = ([p[0] for p in pool], [p[2] for p in pool]) if pool else None
        for city, (iso, ccy) in FOREIGN.items():
            s = LOCAL_CITY.get(city, {}).get(mcc) or LOCAL.get(iso, {}).get(mcc)
            names = parse_brands(s) if s else b["intl"]
            for (name, _c, w) in names:
                M_PHYS.setdefault((city, mcc), []).append(new_merchant(name, city, iso, ccy, mcc, False, w))
    fg = {MCC_INFO[mcc]["g"] for (city, mcc) in M_PHYS if city in FOREIGN}
    for j, g in enumerate(GCODES):
        FOREIGN_MASK[j] = 1.0 if g in fg else 0.0


_fx_cache = {}


def fxr(ccy, d):
    """CHF per 1 unit of ccy, monthly level plus small daily noise"""
    if ccy == "CHF":
        return 1.0
    key = (ccy, d.year * 12 + d.month)
    if key not in _fx_cache:
        _fx_cache[key] = FX_BASE[ccy] * (1 + R.gauss(0, .015))
    return _fx_cache[key] * (1 + R.gauss(0, .003))


def odd_spelling(name):
    r = R.random()
    if r < .25 and len(name) > 5:
        i = R.randrange(1, len(name) - 1)
        return name[:i] + name[i + 1:]
    if r < .5:
        return name.replace(" ", "-", 1) if " " in name else name + " 1"
    if r < .75:
        return (name + " " + digits(4))[:23]
    return name.replace(" ", "  ", 1) if " " in name else name[:-1]


def desc(name, city, country):
    return f"{name[:23]:<23}{(city or '')[:13]:<13}{country}"


# --------------------------------------------------------------------------- profiles (quota based)
def base_profile(i, l1, window):
    l2 = R.choice([x for x in LIFESTYLES if x != l1])
    r = R.random()
    if l1 == "HIGH_VALUE" or r < .70 or window < 4:        # history length: ~70 % full window, ~20 % 6-11 months, ~10 % 2-5 months
        n = window
    elif r < .90:
        n = R.randint(min(6, window - 1), window - 1)
    else:
        n = R.randint(2, min(5, window - 1))
    return dict(i=i, l1=l1, l2=l2, mix=R.uniform(.6, .85), n=n, off=0, closing=False, L=0, fpd=False, k0=None, switcher=False, k_s=None,
                risky=False, stretched=False, revolver=False, lsv=False, declining=False, growing=False, newacct=False,
                upgrade=False, underutil=False, owner_idx=None)


def build_profiles(N, window):
    counts = apportion(N, LSHARE)
    ls = [LIFESTYLES[j] for j, k in enumerate(counts) for _ in range(k)]
    R.shuffle(ls)
    P = [base_profile(i, ls[i], window) for i in range(N)]
    sc = lambda b: max(1, round(b * N / 300))
    pay_free, trend_free = set(range(N)), set(range(N))

    def pick(pool, k, ok=lambda c: True):
        # HIGH_VALUE = stable, engaged relationship: never closing, new, delinquent, declining or a revolver
        cand = sorted(i for i in pool if ok(P[i]) and P[i]["l1"] != "HIGH_VALUE")
        R.shuffle(cand)
        return cand[:k]

    def clamp(c, need):
        c["n"] = min(window, max(c["n"], need))

    for i in pick(pay_free & trend_free, sc(4)):                                    # closed accounts
        c = P[i]
        c["closing"] = True
        c["off"] = R.randint(1, max(1, min(3, window - 6)))
        c["n"] = max(2, min(max(c["n"], 6), window - c["off"]))
        pay_free.discard(i), trend_free.discard(i)
    for i in pick(pay_free & trend_free, sc(3)):                                    # first payment default (new accounts)
        c = P[i]
        c.update(fpd=True, newacct=True, n=min(window, R.choice([2, 2, 3])), k0=0)
        pay_free.discard(i), trend_free.discard(i)
    for L, cnt in [(1, 8), (2, 5), (3, 4), (5, 5), (7, 2), (9, 1)]:                  # defaulters with a target delinquency level
        for i in pick(pay_free & trend_free, sc(cnt)):
            c = P[i]
            c["L"] = L
            clamp(c, L + 2)
            c["k0"] = c["n"] - 1 - L
            pay_free.discard(i), trend_free.discard(i)
    for i in pick(pay_free, sc(15)):                                                # full -> partial payers
        c = P[i]
        c["switcher"] = True
        clamp(c, 8)
        c["k_s"] = R.randint(max(2, c["n"] // 3), c["n"] - 3)
        pay_free.discard(i)
    for i in pick(pay_free, sc(14), lambda c: c["l1"] != "LOW_ACTIVITY"):           # stretched: high utilisation, over limit
        c = P[i]
        c["stretched"] = True
        clamp(c, 6)
        pay_free.discard(i)
    for i in pick(pay_free, sc(8)):                                                 # minimum payers with sporadic misses
        P[i]["risky"] = True
        pay_free.discard(i)
    for i in pick(pay_free, sc(42)):                                                # plain revolvers (partial payers)
        P[i]["revolver"] = True
        pay_free.discard(i)
    rest = sorted(pay_free)
    for i in R.sample(rest, round(.2 * len(rest))):                                  # direct debit (LSV) transactors
        P[i]["lsv"] = True
    # trends
    for i in pick(trend_free, sc(30), lambda c: not (c["switcher"] or c["stretched"])):
        c = P[i]
        c["newacct"] = True
        c["n"] = R.randint(2, max(2, min(6, window - 1)))
        trend_free.discard(i)
        if c["k_s"] is not None:
            c["k_s"] = None
    for i in pick(trend_free, sc(28), lambda c: c["l1"] != "LOW_ACTIVITY"):         # declining: meaningful drop versus own history
        c = P[i]
        c["declining"] = True
        clamp(c, 9)
        trend_free.discard(i)
        if c["switcher"]:
            c["k_s"] = R.randint(max(2, c["n"] // 3), c["n"] - 3)
    for i in pick(trend_free, sc(15)):
        c = P[i]
        c["growing"] = True
        clamp(c, 7)
        trend_free.discard(i)
        if c["switcher"]:
            c["k_s"] = R.randint(max(2, c["n"] // 3), c["n"] - 3)
    for i in pick(range(N), sc(10), lambda c: c["l1"] in ("TRAVELER", "DINING_EVERYDAY", "SHOPPER") and not c["closing"]):
        P[i]["upgrade"] = True
    for i in pick(range(N), sc(15), lambda c: c["l1"] != "LOW_ACTIVITY" and not c["upgrade"] and not c["closing"] and not c["stretched"]):
        P[i]["underutil"] = True
    for c in P:
        c["profile"] = ("defaulter" if (c["L"] or c["fpd"]) else "switcher" if c["switcher"] else "risky" if c["risky"]
                        else "revolver" if (c["revolver"] or c["stretched"]) else "transactor")
        c["pre"] = R.choice(["transactor", "revolver"]) if c["profile"] == "defaulter" else c["profile"]
        c["pay_frac"] = R.uniform(.05, .25) if c["profile"] == "risky" else R.uniform(.2, .6)
        # ---- micro-persona of the primary lifestyle
        mname = R.choice(list(MICRO[c["l1"]]))
        mc = MICRO[c["l1"]][mname]
        c["micro"] = mname
        mixf = lambda d, c=c: c["mix"] * d[c["l1"]] + (1 - c["mix"]) * d[c["l2"]]
        gw = [c["mix"] * a + (1 - c["mix"]) * b for a, b in zip(GW[c["l1"]], GW[c["l2"]])]
        for g, mult in mc.get("gm", {}).items():
            gw[GCODES.index(g)] *= mult
        c["gw"] = [x / sum(gw) for x in gw]
        c["mm"], c["ecom_mcc"] = mc.get("mm", {}), mc.get("ecom_mcc", {})
        c["base_txn"], c["ticket"], c["wallet_p"] = mixf(BASE_TXN) * mc.get("txn", 1.0), mixf(TICKET) * mc.get("ticket", 1.0), mixf(WALLET_P)
        c["border_p"] = mixf(BORDER_P)
        c["ecom_add"] = mixf(ECOM_ADD) + mc.get("ecom", 0.0)
        c["wk"], c["late"], c["lunch"] = mc.get("wk", WK_DEFAULT), mc.get("late", False), mc.get("lunch", False)
        c["season"] = {m: SEASON[m] * mc.get("season", {}).get(m, 1.0) for m in SEASON}
        t = dict(TRIP_DEFAULT)
        t["p"] = mixf(TRIP_P)
        t.update(mc.get("trip", {}))
        c["trip"] = t
        sp = dict(BASE_SUBS)
        for src in (LS_SUBS.get(c["l1"], {}), mc.get("subs", {})):
            sp.update(src)
        c["subs_p"] = sp
        c["vol"] = R.lognormvariate(0, .2)
        if c["underutil"]:
            c["base_txn"] *= .35
        if c["upgrade"]:
            c["base_txn"] *= 1.15
            c["ticket"] *= 1.4
        c["lsv"] = c["lsv"] and c["profile"] == "transactor"
        c["fav"] = {}
    return P


def est_month_chf(c):
    return c["base_txn"] * c["ticket"] * sum(w * GROUP_MED[g] for w, g in zip(c["gw"], GCODES))


# --------------------------------------------------------------------------- transactions
def lifecycle(c, k, n_all):
    ago = n_all - 1 - k
    f = 1.0
    if c["declining"] and ago < 7:
        f *= .15 + .85 * ago / 7
    if c["growing"]:
        f *= max(.55, 1.6 - .15 * ago)
    if c["closing"] and ago < 5:
        f *= .12 + .88 * ago / 5
    if c["new_ramp"]:
        f *= min(1.0, .55 + .15 * k)
    return f


def pick_time(g, online, c=None):
    if R.random() < .4:                              # many networks send no time of day
        return "00:00:00"
    r = R.random()
    late, lunch = bool(c and c["late"]), bool(c and c["lunch"])
    if online:
        h = R.randint(20, 23) if (late and r < .6) else R.randint(8, 16) if r < .4 else R.randint(17, 23)
    elif g == "DIN":
        h = R.randint(20, 23) if (late and r < .7) else R.randint(11, 13) if (lunch and r < .75) else R.randint(11, 14) if r < .45 else R.randint(18, 23)
    elif g == "ENT":
        h = R.randint(20, 23) if (late and r < .6) else R.randint(14, 23)
    elif g in ("GRO", "FUE", "TRN", "HLT"):
        h = R.randint(7, 19)
    else:
        h = R.randint(9, 19)
    return f"{h:02d}:{R.randint(0, 59):02d}:{R.randint(0, 59):02d}"

def pick_card(a, day, online, atm):
    cs = [x for x in a["cards"] if x["from"] <= day and (x["to"] is None or day <= x["to"])]
    if atm:
        m = [x for x in cs if x["role"] == "main"]
        return m[0] if m else None
    if online:
        en = [x for x in cs if x["enrolled"]]
        if not en:
            return None
        v = [x for x in en if x["role"] == "virtual"]
        if v and R.random() < .6:
            return v[0]
        ad = [x for x in en if x["role"] == "additional"]
        if ad and R.random() < a["add_share"]:
            return ad[0]
        m = [x for x in en if x["role"] == "main"]
        return (m or en)[0]
    ad = [x for x in cs if x["role"] == "additional"]
    if ad and R.random() < a["add_share"]:
        return ad[0]
    m = [x for x in cs if x["role"] == "main"]
    return m[0] if m else (ad[0] if ad else None)


def to_post(txn_c, ccy, a, rate):
    if ccy == a["ccy"]:
        return txn_c
    return max(a["unit"], rnd(int(round(txn_c * rate * (1 + FX_MARKUP_PCT[a["tier"]] / 100.0))), a["unit"]))


def make_txn(c, a, day, foreign_city, w, force_mcc=None, nights=1, forced_m=None, fixed=None):
    if force_mcc:
        mcc = force_mcc
    else:
        g = wchoice(GCODES, w)
        mccs, mw = GROUP_MCCS[g]
        if foreign_city:
            keep = [j for j, m in enumerate(mccs) if (foreign_city, m) in M_PHYS]
            if not keep:
                return None
            mccs, mw = [mccs[j] for j in keep], [mw[j] for j in keep]
        if c["mm"]:
            mw = [x * c["mm"].get(m, 1.0) for m, x in zip(mccs, mw)]
        mcc = wchoice(mccs, mw)
    info = MCC_INFO[mcc]
    g = info["g"]
    atm = g == "CSH"
    online = forced_m is not None
    if not online and not atm and not foreign_city and info["ecom"] > 0:
        if info["ecom"] >= 1:
            p = 1.0
        else:
            p = min(1.0, info["ecom"] + (c["ecom_add"] if g in ECOM_GROUPS else 0.0) + c["ecom_mcc"].get(mcc, 0.0))
        online = R.random() < p
    card = pick_card(a, day, online, atm)
    if card is None and online and mcc not in ONLINE_ONLY and forced_m is None:        # no 3-D Secure card: customer pays in a shop instead
        online = False
        card = pick_card(a, day, False, atm)
    if card is None or (not online and mcc in ONLINE_ONLY):
        return None
    if online:
        lst = M_ONLINE.get(mcc)
    elif foreign_city:
        lst = M_PHYS.get((foreign_city, mcc))
    else:
        city = c["home_city"] if R.random() < .65 else R.choice(DOM_CITIES)
        lst = M_PHYS.get((city, mcc)) or DOM_ALL.get(mcc)
    if not lst:
        return None
    if forced_m is not None:
        m = forced_m
    elif len(lst) == 1:
        m = lst[0]
    else:                                              # people have favourite brands: 60 % of visits go to it when it exists in that city
        fav = c["fav"].get(mcc)
        if fav is None and FAVS.get(mcc):
            fav = c["fav"][mcc] = R.choices(FAVS[mcc][0], FAVS[mcc][1])[0]
        cand = [x for x in lst if x["brand"] == fav]
        m = cand[0] if (cand and R.random() < .6) else R.choices(lst, [x["w"] for x in lst])[0]

    limit_chf = a["limit"] / 100.0 * FX_BASE[a["ccy"]]
    ccy = m["ccy"]
    if fixed is not None:
        txn_c = fixed
    else:
        if atm:
            amt_chf = float(wchoice([100, 200, 300, 400, 500, 600], [.2, .3, .2, .15, .1, .05]))
        else:
            amt_chf = R.lognormvariate(math.log(info["med"] * c["ticket"]), info["sig"])
            if g == "LOD":
                amt_chf *= nights
            elif g == "CAR":
                amt_chf *= max(1.0, nights * .7)
            x = R.random()
            if x < .004:
                amt_chf = R.uniform(.5, 3.0)                       # dirty data: very small
            elif x > .9985:
                amt_chf = R.uniform(2500, 9000)                    # dirty data: very large
        amt_chf = min(max(amt_chf, .5), .35 * limit_chf)
        if ccy == "CHF":
            txn_c = max(5, rnd(int(amt_chf * 100), 5))
        else:
            txn_c = max(1, int(round(amt_chf / fxr(ccy, day) * 100)))
    rate = None if ccy == a["ccy"] else round(fxr(ccy, day) / fxr(a["ccy"], day), 6)
    post = to_post(txn_c, ccy, a, rate)
    delay = R.randint(0, 1) if atm else R.randint(1, 3) if foreign_city else R.randint(0, 3)
    wallet = ""
    if atm:
        pass
    elif online:
        if R.random() < c["wallet_p"] * .4:
            wallet = wchoice(["APPLEPAY", "GOOGLEPAY"], [.6, .4])
    elif R.random() < c["wallet_p"]:
        wallet = wchoice(["APPLEPAY", "GOOGLEPAY", "SAMSUNGPAY"], [.55, .30, .15])
    nm = m["name"]
    if not online and R.random() < .03:
        nm = odd_spelling(nm)
    return dict(eid=next(_eid), kind="PURCH", dir="DEBT", txn_date=day, time=pick_time(g, online, c), pdate=day + timedelta(days=delay),
                post=post, code="1040" if atm else "1030", m=m, mname=nm, mcc=mcc, group=g, ccy=ccy, txn_c=txn_c, rate=rate,
                card=card, terminal="" if online else R.choice(m["terminals"]), wallet=wallet,
                channel="ATM" if atm else "ECOM" if online else "POS", foreign=m["country"] != "CHE", atm=atm,
                seq=R.random(), ref=None)


def make_subs(c, a):
    """fixed monthly payments (same merchant, same amount, same day of month): telecom, streaming, health insurance, gym, child care ..."""
    if not any(x["enrolled"] for x in a["cards"]):
        return []
    out = []
    for mcc, p in c["subs_p"].items():
        if mcc in M_ONLINE and R.random() < p:
            m = R.choices(M_ONLINE[mcc], [x["w"] for x in M_ONLINE[mcc]])[0]
            lo, hi = SUB_PRICE[mcc]
            chf = round(R.uniform(lo, hi) * 20) / 20
            amt = max(1, int(round(chf / FX_BASE[m["ccy"]] * 100))) if m["ccy"] != "CHF" else int(round(chf * 100))
            out.append(dict(mcc=mcc, m=m, amt=amt, dom=R.randint(1, 28), k0=0 if R.random() < .6 else R.randint(0, 6)))
    return out


def gen_events(c, a, periods):
    out, n_all = [], len(periods)
    tc = c["trip"]
    for k, (ps, pe, closed) in enumerate(periods):
        d0 = max(ps, a["open_date"])
        days = [d0 + timedelta(i) for i in range((pe - d0).days + 1)]
        if not days or (c["closing"] and closed and k == n_all - 1):
            continue
        wts = [c["wk"][d.weekday()] for d in days]
        lam = c["base_txn"] * c["season"][pe.month] * c["vol"] * lifecycle(c, k, n_all) * len(days) / 30.4
        cnt = min(poisson(lam), 40)
        trip = None
        if cnt >= 3 and len(days) >= 8 and R.random() < tc["p"] * tc["season"][pe.month]:
            nights = min(R.randint(*tc["nights"]), len(days) - 2)
            starts = [i for i, d in enumerate(days) if i + nights < len(days) and (not tc["wkday"] or d.weekday() in (0, 1))]
            i0 = R.choice(starts) if starts else 0
            trip = (wchoice(tc["cities"], tc["cw"]), days[i0:i0 + nights + 1], nights)
        n_for = int(round(cnt * tc["share"])) if trip else 0
        evs = []
        for _ in range(cnt - n_for):
            day = R.choices(days, wts)[0]
            if R.random() < c["border_p"]:
                evs.append(make_txn(c, a, day, R.choice(BORDER), [g * b for g, b in zip(c["gw"], BORDER_MASK)]))
            else:
                evs.append(make_txn(c, a, day, None, c["gw"]))
        if trip:
            city, tdays, nights = trip
            fw = [g * b for g, b in zip(c["gw"], FOREIGN_MASK)]
            for _ in range(n_for):
                evs.append(make_txn(c, a, R.choice(tdays), city, fw))
            hw = tc["hotelw"]
            evs.append(make_txn(c, a, tdays[0], city, None, force_mcc=wchoice(list(hw), list(hw.values())), nights=nights))
            if R.random() < tc["flight_p"]:
                aw = tc["airw"] or AIR_DEFAULT_W
                evs.append(make_txn(c, a, R.choice(days), None, None, force_mcc=wchoice(list(aw), list(aw.values()))))
            if R.random() < tc["car_p"]:
                evs.append(make_txn(c, a, tdays[0], city, None, force_mcc=R.choice(CAR_MCCS), nights=nights))
        for s in c["subs"]:                                     # fixed monthly payments; customers in decline cancel some of them
            if k < s["k0"] or R.random() > min(1.0, lifecycle(c, k, n_all) + .25):
                continue
            d = next((x for x in days if x.day == s["dom"]), None)
            if d:
                evs.append(make_txn(c, a, d, None, None, force_mcc=s["mcc"], forced_m=s["m"], fixed=s["amt"]))
        out.extend(e for e in evs if e)
    refunds = []
    for p in out:
        if not p["atm"] and R.random() < .012:
            d = p["txn_date"] + timedelta(days=R.randint(5, 25))
            frac = 1.0 if R.random() < .7 else R.uniform(.3, .9)
            txn_c = max(1, int(round(p["txn_c"] * frac)))
            r = dict(p)
            r.update(eid=next(_eid), kind="REFUND", dir="CRED", txn_date=d, pdate=d + timedelta(days=R.randint(0, 3)), code="1050",
                     txn_c=txn_c, post=to_post(txn_c, p["ccy"], a, p["rate"]), time=pick_time(p["group"], p["channel"] == "ECOM"),
                     wallet="", seq=R.random(), ref=p["eid"])
            refunds.append(r)
    return out + refunds


# --------------------------------------------------------------------------- billing
def min_due(bal, lsv, unit):
    if lsv or bal <= 0:
        return 0
    return min(bal, max(MIN_DUE_FLOOR, ceil_to(int(bal * MIN_DUE_PCT), unit)))


def decide(c, a, idx, C, mn, consec, pe_prev, force):
    """returns (outcome 'F'/'M'/'MISS', paid amount cents, payment date)"""
    unit = a["unit"]
    if force:
        return "F", C, pe_prev + timedelta(days=R.randint(3, 24))
    if a["lsv"]:
        return "F", C, pe_prev + timedelta(days=R.randint(18, 24))
    prof = c["profile"]
    if prof == "defaulter":
        if idx >= c["k0"]:
            return "MISS", 0, pe_prev + timedelta(days=R.randint(3, 24))
        prof = c["pre"]
    if prof == "switcher":
        prof = "transactor" if idx < c["k_s"] else "revolver"
    pdt = pe_prev + timedelta(days=R.randint(3, 24))
    pF, pM = {"transactor": (.93, .05), "revolver": (.08, .88), "risky": (.05, .68)}[prof]
    if prof == "risky" and consec > 0:
        pF, pM = .02, .30
    r = R.random()
    if r < pF:
        return "F", C, pdt
    if r < pF + pM:
        amt = min(C, max(mn, rnd(int(c["pay_frac"] * C), unit)))
        return ("F", C, pdt) if amt >= C else ("M", amt, pdt)
    return "MISS", 0, pdt


def bill(c, a, periods, snapshot):
    unit = a["unit"]
    starts = [p[0] for p in periods]
    buckets = [[] for _ in periods]
    for e in sorted(a["events"], key=lambda e: (e["pdate"], e["seq"])):
        if e["pdate"] > snapshot:
            continue
        j = bisect.bisect_right(starts, e["pdate"]) - 1
        if j >= 0:
            buckets[j].append(e)
    n_closed = sum(1 for p in periods if p[2])
    bal, consec, blocked = a["b0"], 0, False
    hist, stmts, kept_all, dropped = [], [], [], set()
    points, miss_first, over_p = a["points0"], False, (.5 if c["stretched"] else .04)
    prev = None
    if a["old"]:
        prev = dict(close=bal, mn=min_due(bal, a["lsv"], unit), pe=periods[0][0] - timedelta(days=1), idx=-1)
    fee_c = int(round(ANNUAL_FEE_CHF[a["tier"]] * 100 / FX_BASE[a["ccy"]]))
    for k, (ps, pe, closed) in enumerate(periods):
        bf, ev, carried = bal, [], 0
        force = c["closing"] and closed and k == n_closed - 1
        if force:                                       # closing cycle: nothing new may post, the account ends at zero
            for e in buckets[k]:
                dropped.add(e["eid"])
            buckets[k] = []
        if prev is not None:
            C = prev["close"]
            if C < 0:
                hist.append("N")
            elif C == 0:
                hist.append("X")
            else:
                out, amt, pdt = decide(c, a, prev["idx"], C, prev["mn"], consec, prev["pe"], force)
                due = prev["pe"] + timedelta(days=25)
                if (out == "MISS" and due > snapshot) or (out != "MISS" and pdt > snapshot):
                    carried = C                                              # outcome not known yet
                elif out == "MISS":
                    consec += 1
                    hist.append(str(min(consec, 9)))
                    carried = C
                    if prev["idx"] == 0 and a["newacct"]:
                        miss_first = True
                else:
                    consec = 0
                    hist.append(out)
                    carried = C - amt
                    ev.append(dict(eid=next(_eid), kind="PAY", dir="CRED", txn_date=pdt, pdate=pdt, post=amt, code="1080", seq=R.random(),
                                   time=f"{R.randint(6, 22):02d}:{R.randint(0, 59):02d}:{R.randint(0, 59):02d}", ref=None, atm=False))
        blocked = consec >= 3
        for e in buckets[k]:
            if e["kind"] == "REFUND" and e["ref"] in dropped:
                dropped.add(e["eid"])
                continue
            if blocked:
                dropped.add(e["eid"])
                continue
            ev.append(e)
        if closed and carried > 0:
            intr = rnd(int(carried * APR[a["issuer"]] / 12.0), unit)
            if intr >= unit:
                ev.append(dict(eid=next(_eid), kind="INT", dir="DEBT", txn_date=pe, pdate=pe, post=intr, code="1010", seq=2.0,
                               time="00:00:00", ref=None, atm=False))
        if closed and fee_c and not force:
            od = a["open_date"]
            for y in (pe.year, pe.year - 1):
                ann = date(y, od.month, min(od.day, 28))
                if ps <= ann <= pe and ann.year > od.year:
                    ev.append(dict(eid=next(_eid), kind="FEE", dir="DEBT", txn_date=ann, pdate=ann, post=rnd(fee_c, unit), code="1060",
                                   seq=2.0, time="00:00:00", ref=None, atm=False))
                    break
        ev.sort(key=lambda e: (e["pdate"], e["seq"]))
        run, totD, totC, spend, kept = bf, 0, 0, 0, []
        for e in ev:
            if e["dir"] == "DEBT":
                if e["kind"] == "PURCH":
                    cap = a["limit"] * (1.15 if R.random() < over_p else 1.0)
                    if run + e["post"] > cap:
                        dropped.add(e["eid"])
                        continue
                    if not e["atm"]:
                        spend += e["post"]
                run += e["post"]
                totD += e["post"]
                kept.append(e)
                if e["kind"] == "PURCH" and e["atm"]:
                    f2 = max(CASH_ADV_FEE_MIN, rnd(int(e["post"] * CASH_ADV_FEE_PCT), unit))
                    kept.append(dict(eid=next(_eid), kind="ATMFEE", dir="DEBT", txn_date=e["txn_date"], pdate=e["pdate"], post=f2,
                                     code="1070", seq=e["seq"] + 1e-6, time=e["time"], ref=None, atm=False))
                    run += f2
                    totD += f2
            else:
                if e["kind"] == "REFUND" and e["ref"] in dropped:        # its purchase was rejected (limit) earlier in this cycle
                    dropped.add(e["eid"])
                    continue
                run -= e["post"]
                totC += e["post"]
                kept.append(e)
        bal = run
        kept_all.extend((k, closed, e) for e in kept)
        if closed:
            points += int(spend / 100.0 * FX_BASE[a["ccy"]] * POINTS_MULT[a["tier"]])
            mn = min_due(bal, a["lsv"], unit)
            stmts.append(dict(k=k, ps=ps, pe=pe, bf=bf, deb=totD, cred=totC, close=bal, mn=mn, points=points,
                              due=None if (a["lsv"] or mn == 0) else pe + timedelta(days=25)))
            prev = dict(close=bal, mn=mn, pe=pe, idx=k)
    return stmts, kept_all, hist, consec, bal, miss_first


def fin_status(a, consec, bal, miss_first, n_stmts, closed):
    if closed:
        return "CLOSED"
    if consec >= 9:
        return "WRITTEN OFF"
    if consec >= 7:
        return "7 CYCLE PAST DUE"
    if consec >= 4:
        return "COLLECTION_MONITORING"
    if consec == 3:
        return "3 CYCLE PAST DUE"
    if consec >= 1 and miss_first and consec <= 2 and n_stmts <= 3:
        return "FIRST PAYMENT DEFAULT"
    if consec == 2:
        return "2 CYCLE PAST DUE"
    if consec == 1:
        return "FAT DUE"
    if bal > a["limit"]:
        return "OVERLIMIT"
    return "" if int(a["account_id"], 16) % 100 < 12 else "NO STATUS"


# --------------------------------------------------------------------------- cards
def mask_pan(full):
    return full[:6] + "******" + full[-4:]


def make_card_record(a, owner, role, d_from, d_to, status, issue, used_card, used_hash, used_pan, brand, enrolled, limit_frac=1.0, virtual=False):
    cid = hexid("0C", used_card)
    h = hexid("1A", used_hash)
    prefix = "411111" if brand == "VISA" else "555555"
    while True:
        payload = prefix + digits(9)
        full = payload + luhn_digit(payload)
        if full not in used_pan:
            used_pan.add(full)
            break
    exp = eom(*divmod(issue.year * 12 + issue.month - 1 + 48, 12)[:1], (issue.year * 12 + issue.month - 1 + 48) % 12 + 1)
    spend = rnd(int(a["limit"] * limit_frac), 10000)
    cash = rnd(int(a["cash_limit"] * limit_frac), 10000) if not virtual else 0
    return dict(role=role, **{"from": d_from, "to": d_to}, status=status, enrolled=enrolled, spend=spend, owner=owner,
                row=dict(cardId=cid, accountId=a["account_id"], customerId=owner["customerId"], cardStatus=status, productCode=a["tier"],
                         pan=mask_pan(full), cardNumberHash=h, embosserName=(owner["familyName"] + " " + owner["firstName"]).upper()[:20],
                         validTo=f"{exp.year}-{exp.month:02d}", currencyCode=a["ccy"], spendingLimit=fmt(spend), cashLimit=fmt(cash),
                         availableAmt="", transferableCreditAmt="", cardBrand=brand, firstName=owner["firstName"],
                         familyName=owner["familyName"], dateOfBirth=owner["birthDate"].isoformat(),
                         enrollmentStatus3DS="ENROLLED" if enrolled else "NOT_ENROLLED", isVirtual=int(virtual)))


# --------------------------------------------------------------------------- main
TXN_COLS = ["transactionId", "accountId", "description", "transactionTimestamp", "transactionAmount", "transactionCurrencyCode",
            "postingDate", "postingAmount", "debitCreditCode", "pan", "cardNumberHash", "merchantCategoryCode",
            "merchantCategoryGroupCode", "transactionTypeCode", "acceptorId", "terminalId", "acceptorName", "acceptorCity",
            "acceptorCountryCode", "dccFlag", "exchangeRate", "walletProviderCode", "isSettled"]


def main():
    global R
    ap = argparse.ArgumentParser()
    ap.add_argument("--customers", type=int, default=6000, help="account owners (train + test)")
    ap.add_argument("--test", type=int, default=1000, help="how many of them are flagged TEST in the hidden file")
    ap.add_argument("--second-share", type=float, default=.05, help="share of owners with a second account")
    ap.add_argument("--months", type=int, default=12)
    ap.add_argument("--end", default="2026-11")
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--out", default="synthetic_cards_v4")
    args = ap.parse_args()
    R = random.Random(args.seed)
    ey, em = map(int, args.end.split("-"))
    snapshot = eom(ey, em)
    window = args.months
    N_own = args.customers
    n2 = int(round(N_own * args.second_share))
    N = N_own + n2
    build_merchants()
    P = build_profiles(N, window)
    for j in range(n2):                                  # the last n2 profiles are second accounts of existing owners
        P[N_own + j]["owner_idx"] = j * (N_own // n2) + R.randrange(max(1, N_own // n2)) if n2 else None

    used_c, used_a, used_card, used_hash, used_pan, used_tx = set(), set(), set(), set(), set(), set()
    customers, accounts, cards_rows, stmt_rows, truth = [], [], [], [], []
    used_acceptors = {}
    issuers = ["UBS1", "TC", "PF"]
    owners, owner_issuer = {}, {}
    os.makedirs(args.out, exist_ok=True)
    tx_file = open(os.path.join(args.out, "cleared_transactions.csv"), "w", newline="", encoding="utf-8")
    tx_w = csv.DictWriter(tx_file, fieldnames=TXN_COLS)
    tx_w.writeheader()
    n_tx = 0

    def person(lang=None, family=None, branch=None, age=40, gender=None):
        branch = branch or wchoice(list(BRANCHES), [v[2] for v in BRANCHES.values()])
        if lang is None:
            lang = BRANCHES[branch][1]
            if R.random() < .10:
                lang = "EN"
            elif R.random() < .05:
                lang = R.choice(["DE", "FR", "IT"])
        gender = gender or R.choice(["F", "M"])
        age = int(min(max(age, 20), 82))
        birth = snapshot - timedelta(days=age * 365 + R.randint(0, 364))
        cid = hexid("0D", used_c)
        return dict(customerId=cid, firstName=invented("first", lang, gender), familyName=family or invented("fam", lang, gender),
                    birthDate=birth, languageCode=lang, genderCode=gender, branchCode=branch,
                    mainContactId=f"{int(cid, 16) + 2:016X}")

    for idx, c in enumerate(P):
        mu, sd = AGE_MU[c["l1"]]
        second = c["owner_idx"] is not None
        if second:
            owner = owners[c["owner_idx"]]
        else:
            owner = person(age=R.gauss(mu, sd))
            owners[idx] = owner
            customers.append(owner)
        c["home_city"] = BRANCHES[owner["branchCode"]][0]
        n, cd = c["n"], R.randint(1, 28)
        # ---- statement calendar
        last_pe = date(snapshot.year, snapshot.month, cd)
        if last_pe > snapshot:
            last_pe = add_months(last_pe, -1)
        last_pe = add_months(last_pe, -c["off"])
        ends = [add_months(last_pe, -i) for i in range(n - 1, -1, -1)]
        ends = [date(e.year, e.month, min(cd, calendar.monthrange(e.year, e.month)[1])) for e in ends]
        prev_end = add_months(ends[0], -1)
        prev_end = date(prev_end.year, prev_end.month, min(cd, calendar.monthrange(prev_end.year, prev_end.month)[1]))
        newacct = c["newacct"] or n < window or (c["l1"] != "HIGH_VALUE" and R.random() < .3)
        if newacct:
            open_date = prev_end + timedelta(days=1 + R.randint(0, 18))
            start0 = open_date
        else:
            start0 = prev_end + timedelta(days=1)
            open_date = start0 - timedelta(days=R.randint(120, 365 * 12))
        periods = []
        for j, pe in enumerate(ends):
            periods.append((start0 if j == 0 else ends[j - 1] + timedelta(days=1), pe, True))
        if not c["closing"] and ends[-1] < snapshot:
            periods.append((ends[-1] + timedelta(days=1), snapshot, False))
        c["new_ramp"] = newacct

        # ---- account
        tier = wchoice(TIERS, [p + 1e-9 for p in TIER_P[c["l1"]]])
        if c["upgrade"]:
            tier = R.choice(["CLASSIC", "SILVER"])
        if c["underutil"]:
            tier = R.choice(["GOLD", "DIAMOND"])
        if c["stretched"] and tier in ("GOLD", "DIAMOND"):      # a small limit does not come with a premium card (annual fee would exceed it)
            tier = R.choice(["CLASSIC", "SILVER"])
        lo, hi = TIER_LIMIT[tier]
        est = est_month_chf(c)
        factor = 2.5 if c["profile"] == "transactor" else 3.5
        limit_chf = max(R.uniform(lo, hi), factor * est)
        if c["stretched"]:
            limit_chf = max(2000, 1.2 * est)
        if c["upgrade"]:
            limit_chf = max(limit_chf, 3 * est)
        if c["underutil"]:
            limit_chf = max(limit_chf, 2 * hi * .6)
        ccy = wchoice(["CHF", "EUR", "GBP"], [.92, .06, .02])
        unit = 5 if ccy == "CHF" else 1
        limit = int(round(limit_chf / FX_BASE[ccy] / 500.0)) * 50000
        limit = max(limit, 50000)
        cash_limit = max(50000, int(round(min(.3 * limit_chf, 6000) / FX_BASE[ccy] / 100.0)) * 10000)
        issuer = wchoice(issuers, [.65, .25, .10])
        if second:                                           # a second account is held with a different issuer
            issuer = R.choice([x for x in issuers if x != owner_issuer[c["owner_idx"]]])
        else:
            owner_issuer[idx] = issuer
        points_base = int(min(max((snapshot - open_date).days // 30 - n, 0), 36) * est * POINTS_MULT[tier] * .5)
        a = dict(account_id=hexid("04", used_a), issuer=issuer, ccy=ccy, unit=unit, tier=tier, limit=limit, cash_limit=cash_limit,
                 open_date=open_date, old=not newacct, newacct=newacct, lsv=c["lsv"], add_share=R.uniform(.2, .35),
                 segment="COMMERCIAL" if R.random() < .08 else "PRIVATE", points0=points_base, events=[])
        if not newacct:
            pre = "transactor" if c["pre"] == "switcher" else c["pre"]
            if c["stretched"]:
                b0 = .6 * limit_chf
            elif pre in ("revolver", "risky"):
                b0 = min(.8 * limit_chf, R.uniform(1, 3) * est)
            elif pre == "transactor" and R.random() < .6:
                b0 = R.uniform(.5, 1.2) * est
            else:
                b0 = 0
            a["b0"] = rnd(int(b0 / FX_BASE[ccy] * 100), unit) if b0 else 0
        else:
            a["b0"] = 0

        # ---- cards
        brand = R.choice(["VISA", "MC"])
        enr = lambda: R.random() < (.97 if c["l1"] == "DIGITAL" else .96 if c["l1"] == "SHOPPER" else .88)
        recs, issue, chain = [], open_date, []
        while True:
            exp = add_months(issue, 48)
            if exp > snapshot + timedelta(days=60):
                chain.append((issue, None))
                break
            nxt = exp - timedelta(days=R.randint(20, 50))
            chain.append((issue, nxt - timedelta(days=1)))
            issue = nxt
        e_main = enr()
        for j, (iss, to) in enumerate(chain):
            last = j == len(chain) - 1
            recs.append(make_card_record(a, owner, "main", iss, to, "READY" if last else "CANCELLED", iss, used_card, used_hash, used_pan, brand, e_main))
        win_start = periods[0][0]
        span = (last_pe - max(chain[-1][0], win_start)).days
        if R.random() < .06 and span > 120:
            ld = max(chain[-1][0], win_start) + timedelta(days=R.randint(40, span - 40))
            old = recs[-1]
            old["to"], old["status"], old["row"]["cardStatus"] = ld, "BLOCKED", "BLOCKED"
            recs.append(make_card_record(a, owner, "main", ld + timedelta(days=1), None, "READY", ld + timedelta(days=1), used_card, used_hash,
                                         used_pan, brand, e_main))
        has_add = R.random() < ADD_CARD_P.get(c["l1"], .15)
        partner = None
        if has_add:
            partner = person(lang=owner["languageCode"], family=owner["familyName"] if R.random() < .7 else None,
                             branch=owner["branchCode"], age=R.gauss(mu, sd) + R.randint(-6, 6))
            add_from = max(open_date, win_start) + timedelta(days=R.randint(0, 60))
            closed_add = R.random() < .15 and (last_pe - add_from).days > 120
            add_to = add_from + timedelta(days=R.randint(60, (last_pe - add_from).days - 30)) if closed_add else None
            recs.append(make_card_record(a, partner, "additional", add_from, add_to, "CANCELLED" if closed_add else "READY", add_from,
                                         used_card, used_hash, used_pan, brand, enr(), limit_frac=.5))
        has_virtual = R.random() < (.4 if c["l1"] == "DIGITAL" else .2 if c["l1"] == "SHOPPER" else .08)
        if has_virtual:
            vf = max(open_date, win_start) + timedelta(days=R.randint(0, 40))
            recs.append(make_card_record(a, owner, "virtual", vf, None, "READY", vf, used_card, used_hash, used_pan, brand, True,
                                         limit_frac=.5, virtual=True))
        a["cards"] = recs

        # ---- behaviour -> events -> billing
        c["subs"] = make_subs(c, a)
        a["events"] = gen_events(c, a, periods)
        stmts, kept_all, hist, consec, bal, miss_first = bill(c, a, periods, snapshot)
        n_closed = len(stmts)
        status = fin_status(a, consec, bal, miss_first, n_closed, c["closing"])

        # ---- statements
        aid = a["account_id"]
        cycles_before = max(0, (ends[0].year * 12 + ends[0].month) - (open_date.year * 12 + open_date.month))
        open_credit = sum(e["post"] for (k, cl, e) in kept_all if not cl and e["dir"] == "CRED")
        for j, s in enumerate(stmts):
            latest = j == len(stmts) - 1
            inv = "PAID" if (not latest or open_credit >= s["mn"]) else "OPEN"
            stmt_rows.append(dict(
                statementId=f"{aid}{cycles_before + j + 1:03d}", accountId=aid, statementType="STATEMENT" if a["lsv"] else "INVOICE",
                balanceForward=fmt(s["bf"]), minimumAmountDue=fmt(s["mn"]), statementDate=s["pe"].isoformat(),
                statementDueDate=s["due"].isoformat() if s["due"] else "", periodStartDate=s["ps"].isoformat(), periodEndDate=s["pe"].isoformat(),
                confirmedInvoiceFlag="" if a["lsv"] else int(R.random() < (.85 if c["l1"] == "DIGITAL" else .45)),
                totalCredit=fmt(s["cred"]), totalDebit=fmt(s["deb"]), totalBalance=fmt(s["close"]), creditLimit=fmt(limit),
                bonusProgrammPoints=s["points"], invoiceStatus=inv, overdraftAmountAtPeriodEnd=fmt(max(0, s["close"] - limit))))

        # ---- transactions (streamed to disk)
        rows = []
        for (k, closed, e) in kept_all:
            while True:
                tid = "IXS" + digits(12)
                if tid not in used_tx:
                    used_tx.add(tid)
                    break
            ts = f"{e['txn_date'].isoformat()} {e['time']}"
            row = dict(transactionId=tid, accountId=aid, description="", transactionTimestamp=ts, transactionAmount=fmt(e["post"]),
                       transactionCurrencyCode=ccy, postingDate=e["pdate"].isoformat(), postingAmount=fmt(e["post"]), debitCreditCode=e["dir"],
                       pan="", cardNumberHash="", merchantCategoryCode="", merchantCategoryGroupCode="", transactionTypeCode=e["code"],
                       acceptorId="", terminalId="", acceptorName="", acceptorCity="", acceptorCountryCode="", dccFlag=0, exchangeRate="",
                       walletProviderCode="", isSettled=int(closed))
            if e["kind"] in ("PURCH", "REFUND"):
                m, card = e["m"], e["card"]
                city = m["city"]
                if R.random() < .015:
                    city = ""                                           # dirty data: missing acceptor city
                row.update(description=desc(e["mname"], city, m["country"]), transactionAmount=fmt(e["txn_c"]),
                           transactionCurrencyCode=e["ccy"], pan=card["row"]["pan"], cardNumberHash=card["row"]["cardNumberHash"],
                           merchantCategoryCode=e["mcc"], merchantCategoryGroupCode=e["group"], acceptorId=m["id"],
                           terminalId=e["terminal"], acceptorName=e["mname"], acceptorCity=city, acceptorCountryCode=m["country"],
                           dccFlag=int(m["country"] != "CHE"), exchangeRate=("" if e["rate"] is None else f"{e['rate']:.6f}"),
                           walletProviderCode=e["wallet"])
                used_acceptors[m["id"]] = m
            else:
                row["description"] = {"PAY": "PAYMENT RECEIVED - THANK YOU", "INT": "INTEREST CHARGED", "FEE": "ANNUAL CARD FEE",
                                      "ATMFEE": "CASH WITHDRAWAL FEE"}[e["kind"]]
            rows.append(row)
        rows.sort(key=lambda r: (r["transactionTimestamp"], r["transactionId"]))
        tx_w.writerows(rows)
        n_tx += len(rows)

        # ---- final card state and account row
        closed_acct = c["closing"]
        bal_chf = bal
        active = 0
        for x in recs:
            r = x["row"]
            if closed_acct and x["status"] in ("READY", "BLOCKED"):
                x["status"], r["cardStatus"] = "CANCELLED", "CANCELLED"
                x["to"] = x["to"] or last_pe
            elif consec >= 3 and x["status"] == "READY":
                x["status"], r["cardStatus"] = "BLOCKED", "BLOCKED"
            if x["status"] == "READY":
                active += 1
                r["availableAmt"] = fmt(min(max(0, limit - bal_chf), x["spend"]))
                r["transferableCreditAmt"] = fmt(max(0, -bal_chf)) if x["role"] == "main" else fmt(0)
            else:
                r["availableAmt"], r["transferableCreditAmt"] = fmt(0), fmt(0)
            cards_rows.append(r)
        purch = [e for (_, _, e) in kept_all if e["kind"] == "PURCH"]
        lastp = max(purch, key=lambda e: (e["txn_date"], e["time"], e["eid"])) if purch else None
        open_tx = [e for (_, cl, e) in kept_all if not cl and e["kind"] in ("PURCH", "REFUND")]
        last = stmts[-1] if stmts else None
        hist_str = "".join(reversed(hist))[:24]
        pad = "F" if a["old"] else "-"
        hist_str += pad * (24 - len(hist_str))
        accounts.append(dict(
            accountId=aid, issuer=issuer, financialStatus=status, currencyCode=ccy, customerId=owner["customerId"], segmentCode=a["segment"],
            firstName=owner["firstName"], familyName=owner["familyName"], dateOfBirth=owner["birthDate"].isoformat(), balance=fmt(bal),
            limit=fmt(limit), cashLimit=fmt(cash_limit), transactionsCycleNr=len(open_tx),
            lastTransactionAmount=fmt(lastp["post"]) if lastp else "", lastTransactionDate=lastp["txn_date"].isoformat() if lastp else "",
            lastCycleStartDate=last["ps"].isoformat() if last else "", lastCycleEndDate=last["pe"].isoformat() if last else "",
            numberOfActiveCards=active, openDate=open_date.isoformat(), latestBalanceForward=fmt(last["bf"]) if last else "",
            paymentHistory=hist_str, unpaidMinimumAmountDue=fmt(max(0, last["mn"] - open_credit)) if last else fmt(0),
            hasActiveTravelInsurance=int(R.random() < (.7 if tier in ("GOLD", "DIAMOND") else .6 if c["l1"] == "TRAVELER" else .15))))
        if partner:
            customers.append(partner)
        truth.append(dict(
            accountId=aid, customerId=owner["customerId"], _split="", _is_second_account=int(second),
            _lifestyle_primary=c["l1"], _micro_persona=c["micro"], _lifestyle_secondary=c["l2"], _primary_weight=round(c["mix"], 2),
            _is_revolver=int(c["profile"] == "revolver"), _is_stretched_overlimit_prone=int(c["stretched"]),
            _is_minimum_payer_risky=int(c["risky"]), _is_switcher_full_to_partial=int(c["switcher"]),
            _switch_statement_index=c["k_s"] if c["switcher"] and c["k_s"] is not None else "", _target_delinquency_level=c["L"] or "",
            _is_first_payment_default=int(c["fpd"]), _is_declining=int(c["declining"]), _is_growing=int(c["growing"]),
            _is_new_account=int((snapshot - open_date).days < 183), _is_closing=int(c["closing"]), _is_underutilizer=int(c["underutil"]),
            _is_upgrade_candidate=int(c["upgrade"]), _is_direct_debit=int(a["lsv"]), _has_additional_holder=int(has_add),
            _has_virtual_card=int(has_virtual), _statements_in_window=len(stmts), _productCode=tier, _final_financialStatus=status,
            _n_fixed_monthly_payments=len(c["subs"])))
    tx_file.close()

    # ---- train / test split by CUSTOMER (never split one person's accounts), stratified by the owner's first-account lifestyle
    own_ids = [(owners[i]["customerId"], P[i]["l1"]) for i in range(N_own)]
    split = {}
    by_ls = {}
    for cid_, l1 in own_ids:
        by_ls.setdefault(l1, []).append(cid_)
    quota = apportion(min(args.test, N_own), [len(v) / N_own for v in by_ls.values()])
    for (l1, ids), q in zip(by_ls.items(), quota):
        R.shuffle(ids)
        for j, cid_ in enumerate(ids):
            split[cid_] = "TEST" if j < q else "TRAIN"
    for t in truth:
        t["_split"] = split[t["customerId"]]
    n_acc = collections.Counter(t["customerId"] for t in truth)
    split_rows = [dict(customerId=cid_, split=split[cid_], numberOfAccounts=n_acc[cid_]) for cid_, _ in own_ids]

    # ------------------------------------------------------------------ write
    mcc_rows = [dict(merchantCategoryCode=m[0], merchantCategoryName=m[1], merchantCategoryGroupCode=m[2],
                     merchantCategoryGroupName=GROUPS[m[2]]) for m in sorted(MCCS)]
    tt_rows = [dict(issuerCode=iss, transactionTypeCode=t[0], debit_credit_code=t[3], type_group=t[2]) for iss in issuers for t in TXN_TYPES]
    for r in customers:
        r["birthDate"] = r["birthDate"].isoformat()
        if R.random() < .01:
            r["branchCode"] = ""                                        # dirty data: a few missing branches
    ref_rows = [dict(acceptorId=m["id"], acceptorName=m["name"], acceptorCity=m["city"], acceptorCountryCode=m["country"],
                     merchantCategoryCode=m["mcc"], isOnline=int(m["online"])) for m in sorted(used_acceptors.values(), key=lambda m: m["id"])]
    tables = [
        ("customers", ["customerId", "firstName", "familyName", "birthDate", "languageCode", "genderCode", "branchCode", "mainContactId"], customers),
        ("cards", ["cardId", "accountId", "customerId", "cardStatus", "productCode", "pan", "cardNumberHash", "embosserName", "validTo", "currencyCode",
                   "spendingLimit", "cashLimit", "availableAmt", "transferableCreditAmt", "cardBrand", "firstName", "familyName", "dateOfBirth",
                   "enrollmentStatus3DS", "isVirtual"], cards_rows),
        ("accounts", ["accountId", "issuer", "financialStatus", "currencyCode", "customerId", "segmentCode", "firstName", "familyName", "dateOfBirth",
                      "balance", "limit", "cashLimit", "transactionsCycleNr", "lastTransactionAmount", "lastTransactionDate", "lastCycleStartDate",
                      "lastCycleEndDate", "numberOfActiveCards", "openDate", "latestBalanceForward", "paymentHistory", "unpaidMinimumAmountDue",
                      "hasActiveTravelInsurance"], accounts),
        ("statements", ["statementId", "accountId", "statementType", "balanceForward", "minimumAmountDue", "statementDate", "statementDueDate",
                        "periodStartDate", "periodEndDate", "confirmedInvoiceFlag", "totalCredit", "totalDebit", "totalBalance", "creditLimit",
                        "bonusProgrammPoints", "invoiceStatus", "overdraftAmountAtPeriodEnd"], stmt_rows),
        ("merchant_categories", ["merchantCategoryCode", "merchantCategoryName", "merchantCategoryGroupCode", "merchantCategoryGroupName"], mcc_rows),
        ("transaction_type_codes", ["issuerCode", "transactionTypeCode", "debit_credit_code", "type_group"], tt_rows),
        ("_reference_merchants", ["acceptorId", "acceptorName", "acceptorCity", "acceptorCountryCode", "merchantCategoryCode", "isOnline"], ref_rows),
        ("_split_customers", ["customerId", "split", "numberOfAccounts"], split_rows),
        ("_ground_truth_accounts", list(truth[0].keys()), truth),
    ]
    for name, cols, rows in tables:
        with open(os.path.join(args.out, f"{name}.csv"), "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=cols)
            w.writeheader()
            w.writerows(rows)
        print(f"{name:26s}{len(rows):>9,d} rows")
    print(f"{'cleared_transactions':26s}{n_tx:>9,d} rows")


if __name__ == "__main__":
    main()
