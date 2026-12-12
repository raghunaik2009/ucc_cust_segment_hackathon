#!/usr/bin/env python3
"""
Synthetic credit-card data generator for a Swiss card issuer   (v3, standard library only)
=========================================================================================
Follows the ORIGINAL data model (customers, cards, accounts, statements, cleared_transactions,
merchant_categories, transaction_type_codes) with these deliberate differences:
  * 4 additions:  cleared_transactions.transactionCurrencyCode, .exchangeRate, .terminalId
                  and the financialStatus value CLOSED
  * spelling normalised (description, pan, debitCreditCode, acceptorCountryCode, numberOfActiveCards ...)
  * accounts.accountTypeCode is called currencyCode (it holds CHF / EUR / GBP)
  * all amounts are decimal CHF / account currency with 2 decimals (no rappen integers)

Method: customer BEHAVIOUR is simulated first (lifestyle mix, payment habits, trips, decline,
growth, switch from "pays in full" to "pays part", defaults), then every table is DERIVED
from that behaviour so keys, balances, statements and paymentHistory reconcile.
Segments are assigned by QUOTA so that rare groups exist in a small dataset.

How ATM / POS / E-COMMERCE can be told apart (no extra column):
    transactionTypeCode = 1040                 -> ATM  (cash withdrawal: ATM or bank counter)
    transactionTypeCode in (1030, 1050)
         and terminalId is empty               -> ECOM (card not present, no physical terminal)
         and terminalId is filled              -> POS  (card present)
  corroborating signals: web-style acceptorName (.EXAMPLE / PAYPAL *), online MCCs, virtual cards.

  python generate_card_data_v3.py --customers 300 --months 12 --end 2026-11 --seed 2026 --out synthetic_cards_v3

Hidden labels for validating a segmentation are written to _ground_truth_accounts.csv.
NEVER feed that file to a model.
"""
import argparse
import bisect
import calendar
import csv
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
    "GRO": "Groceries & Supermarkets", "DIN": "Dining & Bars", "FUE": "Fuel, Parking & Auto",
    "TRN": "Local Transport & Taxi", "AIR": "Airlines & Travel Agencies", "LOD": "Lodging",
    "CAR": "Car Rental", "ENT": "Entertainment & Leisure", "CLO": "Clothing & Accessories",
    "RET": "General Retail", "ELE": "Electronics & Software", "DIG": "Digital Goods & Online Services",
    "HLT": "Health & Pharmacy", "HOM": "Home & Garden", "TEL": "Telecom & Utilities",
    "SVC": "Personal & Business Services", "LUX": "Luxury & Jewelry", "CSH": "Cash & ATM",
}
GCODES = list(GROUPS)
# mcc, name, group, median CHF ticket, sigma, weight in group, online probability
MCCS = [
    ("5411", "Grocery Stores, Supermarkets", "GRO", 42, .75, 10, .05), ("5499", "Misc. Food Stores, Convenience", "GRO", 12, .6, 4, 0),
    ("5462", "Bakeries", "GRO", 9, .4, 3, 0), ("5921", "Package Stores, Beer, Wine, Liquor", "GRO", 35, .6, 1, .03),
    ("5812", "Eating Places, Restaurants", "DIN", 58, .6, 8, .02), ("5814", "Fast Food Restaurants", "DIN", 16, .45, 5, .15),
    ("5813", "Bars, Taverns, Nightclubs", "DIN", 42, .65, 2, 0),
    ("5541", "Service Stations", "FUE", 85, .4, 5, 0), ("5542", "Automated Fuel Dispensers", "FUE", 72, .4, 3, 0),
    ("7523", "Parking Lots & Garages", "FUE", 11, .5, 3, .05), ("7538", "Automotive Service Shops", "FUE", 320, .7, 1, 0),
    ("4784", "Tolls & Bridge Fees", "FUE", 40, .1, .3, .3),
    ("4111", "Local Commuter Transport", "TRN", 12, .6, 6, .2), ("4112", "Passenger Railways", "TRN", 48, .8, 4, .4),
    ("4121", "Taxicabs & Rideshare", "TRN", 28, .5, 3, .6),
    ("4511", "Airlines & Air Carriers", "AIR", 480, .7, 5, .95), ("4722", "Travel Agencies & Tour Operators", "AIR", 950, .7, 1, .6),
    ("7011", "Hotels, Motels, Resorts", "LOD", 260, .6, 1, .5), ("7512", "Car Rental Agencies", "CAR", 240, .6, 1, .6),
    ("7832", "Motion Picture Theaters", "ENT", 38, .3, 3, .3), ("7922", "Theatrical Producers & Ticket Agencies", "ENT", 120, .5, 2, .8),
    ("7941", "Sports Clubs & Promoters", "ENT", 65, .5, 1, .3), ("7991", "Tourist Attractions & Exhibits", "ENT", 55, .5, 2, .3),
    ("7997", "Membership Clubs, Fitness", "ENT", 95, .3, 2, .4),
    ("5651", "Family Clothing Stores", "CLO", 105, .6, 4, .25), ("5661", "Shoe Stores", "CLO", 125, .5, 2, .25),
    ("5691", "Men's & Women's Clothing", "CLO", 130, .6, 3, .25),
    ("5311", "Department Stores", "RET", 95, .7, 4, .15), ("5399", "General Merchandise", "RET", 52, .7, 3, .1),
    ("5942", "Book Stores", "RET", 32, .5, 1, .2), ("5945", "Hobby, Toy & Game Shops", "RET", 48, .6, 1, .2),
    ("5947", "Gift, Card & Novelty Shops", "RET", 45, .6, 1, .1),
    ("5732", "Electronics Stores", "ELE", 260, .9, 2, .4), ("5734", "Computer Software Stores", "ELE", 65, .7, 1, .7),
    ("5815", "Digital Media: Books, Movies, Music", "DIG", 12, .4, 4, 1), ("5816", "Digital Games", "DIG", 16, .6, 2, 1),
    ("5818", "Large Digital Goods Merchants", "DIG", 14, .5, 4, 1), ("5964", "Direct Marketing: Catalog Merchants", "DIG", 90, .7, 3, 1),
    ("5965", "Direct Marketing: Combination", "DIG", 75, .7, 3, 1), ("5969", "Direct Marketing: Other", "DIG", 80, .7, 2, 1),
    ("5912", "Drug Stores & Pharmacies", "HLT", 38, .6, 6, .05), ("8011", "Doctors", "HLT", 190, .6, 1, 0),
    ("8021", "Dentists & Orthodontists", "HLT", 260, .6, 1, 0), ("8062", "Hospitals", "HLT", 520, .8, .3, 0),
    ("5977", "Cosmetic Stores", "HLT", 58, .5, 2, .2),
    ("5200", "Home Supply Warehouse Stores", "HOM", 85, .8, 2, .1), ("5712", "Furniture & Home Furnishings", "HOM", 420, .8, 1, .2),
    ("5251", "Hardware Stores", "HOM", 52, .7, 2, .05),
    ("4814", "Telecommunication Services", "TEL", 68, .4, 3, .7), ("4899", "Cable, Satellite & Streaming", "TEL", 26, .3, 3, 1),
    ("4900", "Utilities: Electric, Gas, Water", "TEL", 135, .4, 2, .5),
    ("7230", "Beauty & Barber Shops", "SVC", 80, .4, 3, 0), ("7298", "Health & Beauty Spas", "SVC", 125, .5, 1, .1),
    ("7399", "Business Services", "SVC", 130, .7, 1, .4),
    ("5944", "Jewelry, Watch & Clock Stores", "LUX", 950, .9, 2, .1), ("5621", "Women's Ready-to-Wear", "LUX", 420, .7, 2, .2),
    ("5631", "Women's Accessory & Specialty", "LUX", 320, .7, 1, .2), ("5948", "Luggage & Leather Goods", "LUX", 380, .7, 1, .2),
    ("6011", "ATM Cash Withdrawal", "CSH", 250, .5, 4, 0), ("6010", "Manual Cash Disbursement (Bank Counter)", "CSH", 450, .5, 1, 0),
]
MCC_INFO = {m[0]: dict(name=m[1], g=m[2], med=m[3], sig=m[4], ecom=m[6]) for m in MCCS}
GROUP_MCCS = {}
for _g in GCODES:
    _l = [m for m in MCCS if m[2] == _g]
    GROUP_MCCS[_g] = ([m[0] for m in _l], [m[5] for m in _l])
GROUP_MED = {g: sum(MCC_INFO[m]["med"] * w for m, w in zip(*GROUP_MCCS[g])) / sum(GROUP_MCCS[g][1]) for g in GCODES}
ONLINE_ONLY = {m for m, i in MCC_INFO.items() if i["ecom"] >= 1}
PHYS_MCC = [m for m, i in MCC_INFO.items() if i["ecom"] < 1]
FOREIGN_GROUPS = {"GRO", "DIN", "TRN", "LOD", "CAR", "ENT", "CLO", "RET", "LUX", "CSH", "FUE"}
FOREIGN_MCC = {m for m in PHYS_MCC if MCC_INFO[m]["g"] in FOREIGN_GROUPS} - {"4784", "7538"}
FOREIGN_MASK = [1.0 if g in FOREIGN_GROUPS else 0.0 for g in GCODES]
BORDER_MASK = [1.0 if g in {"GRO", "FUE", "RET", "DIN", "CLO"} else 0.0 for g in GCODES]

CHAINS = {
    "GRO": ["ALPEN MARKT", "FRESHPOINT", "LAC PRIMEUR", "BERGFRISCH", "MARCHE CENTRAL", "PIAZZA FRESCA"],
    "DIN": ["CAFE ROSENGARTEN", "BRASSERIE DU LAC", "TRATTORIA BELLA", "STADTKELLER", "BISTRO EDELWEISS", "QUICK BITE", "BURGER BERG"],
    "FUE": ["ALPFUEL", "SWISSGAS", "ECOCHARGE STOP", "PARKHAUS CITY", "AUTO SERVICE PLUS"],
    "TRN": ["STADTVERKEHR", "RAIL EXPRESS", "TAXINOW", "RIDEGO", "METRO PASS"],
    "AIR": ["HELVETIC AIR", "ALPJET", "SKYBRIDGE TRAVEL", "GLOBETROTTER REISEN"],
    "LOD": ["GRAND HOTEL ALPINA", "HOTEL DU PARC", "SEEBLICK RESORT", "BOUTIQUE HOTEL LUNA", "CITY INN"],
    "CAR": ["DRIVEEASY RENTAL", "AUTOMIETE", "ALPINE CARS"],
    "ENT": ["KINO PALACE", "CINEMAX", "FITLIFE CLUB", "TICKET CORNER", "MUSEUM PASS", "ALPIN SPORT"],
    "CLO": ["MODE ATELIER", "URBANTHREAD", "CHAUSSURES BEAU", "STYLEHAUS", "BOUTIQUE ALINE"],
    "RET": ["KAUFHAUS HELVETIA", "MEGAMARKT", "BUCHHANDLUNG NORD", "SPIELWELT", "GIFTBOX"],
    "ELE": ["TECHWORLD", "BYTESTORE", "DIGITALHAUS", "MEDIAPOINT"],
    "DIG": ["STREAMBOX", "PLAYZONE", "APPIFY", "SHOPONLINE", "WEBBAZAAR", "MARKTPLATZ"],
    "HLT": ["APOTHEKE ZENTRUM", "PHARMACIE DU LAC", "PRAXIS DR MEIER", "ZAHNARZT ZENTRUM", "KLINIK SONNENBERG", "BEAUTYLAB"],
    "HOM": ["BAUHAUS DEPOT", "WOHNWELT", "GARTENCENTER GRUEN", "EISENWAREN KERN"],
    "TEL": ["SWISSTEL", "MOBILEONE", "STROM AG", "WASSERWERK", "STREAMPLUS TV"],
    "SVC": ["SALON ELEGANCE", "SPA LAGO", "COIFFEUR MARC", "OFFICE PARTNER"],
    "LUX": ["HORLOGERIE ROYALE", "MAISON OR", "BOUTIQUE PRESTIGE", "CUIR DE LUXE"],
    "CSH": ["ATM BANK", "CASH POINT", "BANK COUNTER"],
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
ONLINE_HQ = ["ZURICH", "LAUSANNE", "ZUG", "BASEL"]

# transactionTypeCode lookup: code, name, type_group, debit/credit.   (name is documentation only, not a column)
TXN_TYPES = [
    ("1010", "Debit interest", "INTR", "DEBT"), ("1020", "Credit interest", "INTR", "CRED"),
    ("1030", "Retail purchase (POS and e-commerce)", "PRES", "DEBT"), ("1040", "Cash withdrawal (ATM / bank counter)", "PRES", "DEBT"),
    ("1050", "Merchant refund", "PRES", "CRED"), ("1060", "Annual card fee", "NO", "DEBT"),
    ("1070", "Cash withdrawal fee", "NO", "DEBT"), ("1080", "Payment received", "PYMT", "CRED"),
    ("1090", "Payment reversal", "PYMT", "DEBT"), ("1100", "Fee reversal", "NO", "CRED"),
]

# --------------------------------------------------------------------------- lifestyle personas
LIFESTYLES = ["HIGH_VALUE", "EVERYDAY", "TRAVELER", "DINING", "DIGITAL", "CASH", "FAMILY", "LOW_ACTIVITY"]
LSHARE = [.12, .22, .12, .11, .12, .06, .10, .15]
BASE_TXN = {"HIGH_VALUE": 30, "EVERYDAY": 22, "TRAVELER": 16, "DINING": 19, "DIGITAL": 15, "CASH": 14, "FAMILY": 26, "LOW_ACTIVITY": 6}
TICKET = {"HIGH_VALUE": 1.9, "EVERYDAY": .9, "TRAVELER": 1.2, "DINING": 1.0, "DIGITAL": .9, "CASH": .9, "FAMILY": 1.0, "LOW_ACTIVITY": .8}
WALLET_P = {"HIGH_VALUE": .25, "EVERYDAY": .12, "TRAVELER": .25, "DINING": .15, "DIGITAL": .5, "CASH": .04, "FAMILY": .12, "LOW_ACTIVITY": .05}
TRIP_P = {"HIGH_VALUE": .18, "EVERYDAY": .04, "TRAVELER": .35, "DINING": .07, "DIGITAL": .05, "CASH": .03, "FAMILY": .06, "LOW_ACTIVITY": .02}
BORDER_P = {"HIGH_VALUE": .03, "EVERYDAY": .05, "TRAVELER": .03, "DINING": .03, "DIGITAL": .02, "CASH": .04, "FAMILY": .06, "LOW_ACTIVITY": .02}
AGE_MU = {"HIGH_VALUE": (52, 10), "EVERYDAY": (45, 13), "TRAVELER": (47, 12), "DINING": (38, 9), "DIGITAL": (32, 8),
          "CASH": (58, 14), "FAMILY": (42, 7), "LOW_ACTIVITY": (52, 18)}
TIER_P = {"HIGH_VALUE": [0, .1, .45, .45], "EVERYDAY": [.45, .35, .2, 0], "TRAVELER": [.2, .3, .4, .1], "DINING": [.2, .35, .35, .1],
          "DIGITAL": [.5, .35, .15, 0], "CASH": [.55, .35, .1, 0], "FAMILY": [.3, .4, .25, .05], "LOW_ACTIVITY": [.7, .3, 0, 0]}
ADD_CARD_P = {"HIGH_VALUE": .3, "FAMILY": .7}
#        GRO DIN FUE TRN AIR LOD CAR ENT CLO RET ELE DIG HLT HOM TEL SVC LUX CSH
GW = {
    "HIGH_VALUE":   [8, 16, 3, 2, 1.5, 1.5, .4, 6, 10, 5, 4, 3, 4, 3, 2, 5, 14, 1],
    "EVERYDAY":     [32, 9, 12, 7, .3, .3, .1, 3, 5, 6, 2, 3, 7, 4, 4, 3, .2, 3],
    "TRAVELER":     [10, 16, 4, 9, 2.5, 3, 1.2, 5, 5, 4, 2, 3, 2, 1, 2, 2, 3, 4],
    "DINING":       [12, 38, 3, 5, .5, .5, .1, 12, 4, 3, 1, 4, 2, 1, 1.5, 4, .8, 3],
    "DIGITAL":      [10, 8, 2, 4, .5, .3, .1, 4, 8, 8, 10, 22, 2, 3, 3, 1, .5, .5],
    "CASH":         [20, 8, 8, 4, .2, .1, .1, 2, 3, 3, 1, 1, 5, 2, 3, 1, .1, 32],
    "FAMILY":       [30, 9, 6, 3, .4, .4, .1, 6, 8, 10, 2, 3, 10, 8, 4, 2, .2, 2],
    "LOW_ACTIVITY": [30, 8, 12, 6, .2, .1, .1, 2, 3, 3, 1, 2, 8, 2, 8, 2, .1, 6],
}
GW = {k: [x / sum(v) for x in v] for k, v in GW.items()}
SEASON = {1: .92, 2: .90, 3: .98, 4: 1, 5: 1, 6: 1, 7: 1.03, 8: 1.03, 9: .98, 10: 1, 11: 1.08, 12: 1.25}
TRIP_SEASON = {1: .6, 2: .7, 3: .8, 4: 1.3, 5: .8, 6: .9, 7: 1.6, 8: 1.6, 9: .7, 10: 1.3, 11: .6, 12: 1.5}
W3 = {1: [1], 2: [.65, .35], 3: [.5, .3, .2]}

# --------------------------------------------------------------------------- merchants (acceptors live inside transactions, there is no merchant table)
M_PHYS, M_ONLINE, M_ONLINE_FOR = {}, {}, {}
_used_mid, _used_term = set(), set()


def new_merchant(name, city, country, ccy, mcc, online):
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
    return dict(id=mid, name=name, city=city, country=country, ccy=ccy, mcc=mcc, terminals=terms, online=online)


def web_name(brand, style):
    b = brand.replace(" ", "")[:10]                 # keeps every web name <= 22 characters so it never touches the city field
    return [f"{b}.EXAMPLE", f"WWW.{b}.EXAMPLE", f"PAYPAL *{b}"][style]


def build_merchants():
    for city in DOM_CITIES:
        for mcc in PHYS_MCC:
            chains = CHAINS[MCC_INFO[mcc]["g"]]
            for ch in R.sample(chains, min(3, len(chains))):
                M_PHYS.setdefault((city, mcc), []).append(new_merchant(ch, city, "CHE", "CHF", mcc, False))
    for city, (iso, ccy) in FOREIGN.items():
        for mcc in FOREIGN_MCC:
            ch = R.choice(CHAINS[MCC_INFO[mcc]["g"]])
            M_PHYS.setdefault((city, mcc), []).append(new_merchant(ch, city, iso, ccy, mcc, False))
    for mcc, info in MCC_INFO.items():
        if info["ecom"] <= 0:
            continue
        chains = CHAINS[info["g"]]
        brands = R.sample(chains, min(3, len(chains)))
        for b in brands:
            M_ONLINE.setdefault(mcc, []).append(new_merchant(web_name(b, R.randrange(3)), R.choice(ONLINE_HQ), "CHE", "CHF", mcc, True))
        if info["g"] == "DIG":
            for b in brands[:2]:
                city, iso, ccy = R.choice(ONLINE_FOREIGN)
                M_ONLINE_FOR.setdefault(mcc, []).append(new_merchant(web_name(b, R.randrange(3)), city, iso, ccy, mcc, True))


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
    n = window if (R.random() < .45 or window < 4) else R.randint(2, window - 1)
    return dict(i=i, l1=l1, l2=l2, mix=R.uniform(.6, .85), n=n, off=0, closing=False, L=0, fpd=False, k0=None, switcher=False, k_s=None,
                risky=False, stretched=False, revolver=False, lsv=False, declining=False, growing=False, newacct=False,
                upgrade=False, underutil=False)


def build_profiles(N, window):
    counts = apportion(N, LSHARE)
    ls = [LIFESTYLES[j] for j, k in enumerate(counts) for _ in range(k)]
    R.shuffle(ls)
    P = [base_profile(i, ls[i], window) for i in range(N)]
    sc = lambda b: max(1, round(b * N / 300))
    pay_free, trend_free = set(range(N)), set(range(N))

    def pick(pool, k, ok=lambda c: True):
        cand = sorted(i for i in pool if ok(P[i]))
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
        for i in pick(pay_free & trend_free, sc(cnt) if cnt > 1 else cnt):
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
    for i in pick(pay_free, sc(39)):                                                # plain revolvers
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
    for i in pick(trend_free, sc(24), lambda c: c["l1"] != "LOW_ACTIVITY"):
        c = P[i]
        c["declining"] = True
        clamp(c, 8)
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
    for i in pick(range(N), sc(10), lambda c: c["l1"] in ("HIGH_VALUE", "TRAVELER", "DINING", "FAMILY") and not c["closing"]):
        P[i]["upgrade"] = True
    for i in pick(range(N), sc(15), lambda c: c["l1"] != "LOW_ACTIVITY" and not c["upgrade"] and not c["closing"]):
        P[i]["underutil"] = True
    for c in P:
        c["profile"] = ("defaulter" if (c["L"] or c["fpd"]) else "switcher" if c["switcher"] else "risky" if c["risky"]
                        else "revolver" if (c["revolver"] or c["stretched"]) else "transactor")
        c["pre"] = R.choice(["transactor", "revolver"]) if c["profile"] == "defaulter" else c["profile"]
        c["pay_frac"] = R.uniform(.05, .25) if c["profile"] == "risky" else R.uniform(.2, .6)
        mixf = lambda d, c=c: c["mix"] * d[c["l1"]] + (1 - c["mix"]) * d[c["l2"]]
        gw = [c["mix"] * a + (1 - c["mix"]) * b for a, b in zip(GW[c["l1"]], GW[c["l2"]])]
        c["gw"] = [x / sum(gw) for x in gw]
        c["base_txn"], c["ticket"], c["wallet_p"] = mixf(BASE_TXN), mixf(TICKET), mixf(WALLET_P)
        c["trip_p"], c["border_p"] = mixf(TRIP_P), mixf(BORDER_P)
        c["vol"] = R.lognormvariate(0, .2)
        c["digital_boost"] = .3 if c["l1"] == "DIGITAL" else .1 if c["l2"] == "DIGITAL" else 0.0
        if c["underutil"]:
            c["base_txn"] *= .35
        if c["upgrade"]:
            c["base_txn"] *= 1.15
            c["ticket"] *= 1.4
        c["lsv"] = c["lsv"] and c["profile"] == "transactor"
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


def pick_time(g, online):
    if R.random() < .6:                              # many networks send no time of day
        return "00:00:00"
    r = R.random()
    if online:
        h = R.randint(8, 16) if r < .4 else R.randint(17, 23)
    elif g == "DIN":
        h = R.randint(11, 14) if r < .45 else R.randint(18, 23)
    elif g == "ENT":
        h = R.randint(14, 23)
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


def make_txn(c, a, day, foreign_city, w, force_mcc=None, nights=1):
    if force_mcc:
        mcc = force_mcc
        g = MCC_INFO[mcc]["g"]
    else:
        g = wchoice(GCODES, w)
        mccs, mw = GROUP_MCCS[g]
        if foreign_city:
            keep = [j for j, m in enumerate(mccs) if m in FOREIGN_MCC]
            if not keep:
                return None
            mccs, mw = [mccs[j] for j in keep], [mw[j] for j in keep]
        mcc = wchoice(mccs, mw)
    info = MCC_INFO[mcc]
    atm = info["g"] == "CSH"
    online = False
    if not atm and not foreign_city and info["ecom"] > 0:
        p = min(1.0, info["ecom"] + (c["digital_boost"] if info["ecom"] < 1 else 0))
        online = R.random() < p
    card = pick_card(a, day, online, atm)
    if card is None and online and mcc not in ONLINE_ONLY:        # no 3-D Secure card: customer pays in a shop instead
        online = False
        card = pick_card(a, day, False, atm)
    if card is None or (not online and mcc in ONLINE_ONLY):
        return None
    if online:
        lst = M_ONLINE_FOR[mcc] if (mcc in M_ONLINE_FOR and R.random() < .25) else M_ONLINE[mcc]
    elif foreign_city:
        lst = M_PHYS[(foreign_city, mcc)]
    else:
        city = c["home_city"] if R.random() < .65 else R.choice(DOM_CITIES)
        lst = M_PHYS[(city, mcc)]
    m = R.choices(lst, W3[len(lst)])[0]

    limit_chf = a["limit"] / 100.0 * FX_BASE[a["ccy"]]
    if atm:
        amt_chf = float(wchoice([100, 200, 300, 400, 500, 600], [.2, .3, .2, .15, .1, .05]))
    else:
        amt_chf = R.lognormvariate(math.log(info["med"] * c["ticket"]), info["sig"])
        if mcc == "7011":
            amt_chf *= nights
        x = R.random()
        if x < .004:
            amt_chf = R.uniform(.5, 3.0)                       # dirty data: very small
        elif x > .9985:
            amt_chf = R.uniform(2500, 9000)                    # dirty data: very large
    amt_chf = min(max(amt_chf, .5), .35 * limit_chf)
    ccy = m["ccy"]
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
    return dict(eid=next(_eid), kind="PURCH", dir="DEBT", txn_date=day, time=pick_time(g, online), pdate=day + timedelta(days=delay),
                post=post, code="1040" if atm else "1030", m=m, mname=nm, mcc=mcc, group=g, ccy=ccy, txn_c=txn_c, rate=rate,
                card=card, terminal="" if online else R.choice(m["terminals"]), wallet=wallet,
                channel="ATM" if atm else "ECOM" if online else "POS", foreign=m["country"] != "CHE", atm=atm,
                seq=R.random(), ref=None)


def gen_events(c, a, periods):
    out, n_all = [], len(periods)
    for k, (ps, pe, closed) in enumerate(periods):
        d0 = max(ps, a["open_date"])
        days = [d0 + timedelta(i) for i in range((pe - d0).days + 1)]
        if not days or (c["closing"] and closed and k == n_all - 1):
            continue
        lam = c["base_txn"] * SEASON[pe.month] * c["vol"] * lifecycle(c, k, n_all) * len(days) / 30.4
        cnt = min(poisson(lam), 40)
        trip = None
        if cnt >= 4 and len(days) >= 10 and R.random() < c["trip_p"] * TRIP_SEASON[pe.month]:
            nights = R.randint(3, 9)
            i0 = R.randint(0, max(0, len(days) - nights - 1))
            trip = (wchoice(TRIP_CITIES, TRIP_W), days[i0:i0 + nights + 1], nights)
        n_for = int(round(cnt * .55)) if trip else 0
        evs = []
        for _ in range(cnt - n_for):
            day = R.choice(days)
            if R.random() < c["border_p"]:
                evs.append(make_txn(c, a, day, R.choice(BORDER), [g * b for g, b in zip(c["gw"], BORDER_MASK)]))
            else:
                evs.append(make_txn(c, a, day, None, c["gw"]))
        if trip:
            city, tdays, nights = trip
            fw = [g * b for g, b in zip(c["gw"], FOREIGN_MASK)]
            for _ in range(n_for):
                evs.append(make_txn(c, a, R.choice(tdays), city, fw))
            evs.append(make_txn(c, a, tdays[0], city, None, force_mcc="7011", nights=nights))
            evs.append(make_txn(c, a, R.choice(days), None, None, force_mcc="4511"))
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
def main():
    global R
    ap = argparse.ArgumentParser()
    ap.add_argument("--customers", type=int, default=300)
    ap.add_argument("--months", type=int, default=12)
    ap.add_argument("--end", default="2026-11")
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--out", default="synthetic_cards_v3")
    args = ap.parse_args()
    R = random.Random(args.seed)
    ey, em = map(int, args.end.split("-"))
    snapshot = eom(ey, em)
    window = args.months
    N = args.customers
    build_merchants()
    P = build_profiles(N, window)

    used_c, used_a, used_card, used_hash, used_pan, used_tx = set(), set(), set(), set(), set(), set()
    customers, accounts, cards_rows, stmt_rows, txn_rows, truth = [], [], [], [], [], []
    issuers = ["UBS1", "TC", "PF"]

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

    for c in P:
        mu, sd = AGE_MU[c["l1"]]
        owner = person(age=R.gauss(mu, sd))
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
        newacct = c["newacct"] or n < window or R.random() < .3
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
        enr = lambda: R.random() < (.97 if c["l1"] == "DIGITAL" else .88)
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
        has_virtual = R.random() < (.4 if c["l1"] == "DIGITAL" else .08)
        if has_virtual:
            vf = max(open_date, win_start) + timedelta(days=R.randint(0, 40))
            recs.append(make_card_record(a, owner, "virtual", vf, None, "READY", vf, used_card, used_hash, used_pan, brand, True,
                                         limit_frac=.5, virtual=True))
        a["cards"] = recs

        # ---- behaviour -> events -> billing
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

        # ---- transactions
        c_by_hash = {x["row"]["cardNumberHash"]: x for x in recs}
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
            else:
                row["description"] = {"PAY": "PAYMENT RECEIVED - THANK YOU", "INT": "INTEREST CHARGED", "FEE": "ANNUAL CARD FEE",
                                      "ATMFEE": "CASH WITHDRAWAL FEE"}[e["kind"]]
            txn_rows.append(row)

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
        customers.append(owner)
        if partner:
            customers.append(partner)
        truth.append(dict(
            accountId=aid, _lifestyle_primary=c["l1"], _lifestyle_secondary=c["l2"], _primary_weight=round(c["mix"], 2),
            _is_revolver=int(c["profile"] == "revolver"), _is_stretched_overlimit_prone=int(c["stretched"]),
            _is_minimum_payer_risky=int(c["risky"]), _is_switcher_full_to_partial=int(c["switcher"]),
            _switch_statement_index=c["k_s"] if c["switcher"] and c["k_s"] is not None else "", _target_delinquency_level=c["L"] or "",
            _is_first_payment_default=int(c["fpd"]), _is_declining=int(c["declining"]), _is_growing=int(c["growing"]),
            _is_new_account=int((snapshot - open_date).days < 183), _is_closing=int(c["closing"]), _is_underutilizer=int(c["underutil"]),
            _is_upgrade_candidate=int(c["upgrade"]), _is_direct_debit=int(a["lsv"]), _has_additional_holder=int(has_add),
            _has_virtual_card=int(has_virtual), _statements_in_window=len(stmts), _productCode=tier, _final_financialStatus=status))

    # ------------------------------------------------------------------ write
    mcc_rows = [dict(merchantCategoryCode=m[0], merchantCategoryName=m[1], merchantCategoryGroupCode=m[2],
                     merchantCategoryGroupName=GROUPS[m[2]]) for m in MCCS]
    tt_rows = [dict(issuerCode=iss, transactionTypeCode=t[0], debit_credit_code=t[3], type_group=t[2]) for iss in issuers for t in TXN_TYPES]
    for r in customers:
        r["birthDate"] = r["birthDate"].isoformat()
        if R.random() < .01:
            r["branchCode"] = ""                                        # dirty data: a few missing branches
    txn_rows.sort(key=lambda r: (r["accountId"], r["transactionTimestamp"], r["transactionId"]))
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
        ("cleared_transactions", ["transactionId", "accountId", "description", "transactionTimestamp", "transactionAmount", "transactionCurrencyCode",
                                  "postingDate", "postingAmount", "debitCreditCode", "pan", "cardNumberHash", "merchantCategoryCode",
                                  "merchantCategoryGroupCode", "transactionTypeCode", "acceptorId", "terminalId", "acceptorName", "acceptorCity",
                                  "acceptorCountryCode", "dccFlag", "exchangeRate", "walletProviderCode", "isSettled"], txn_rows),
        ("merchant_categories", ["merchantCategoryCode", "merchantCategoryName", "merchantCategoryGroupCode", "merchantCategoryGroupName"], mcc_rows),
        ("transaction_type_codes", ["issuerCode", "transactionTypeCode", "debit_credit_code", "type_group"], tt_rows),
        ("_ground_truth_accounts", list(truth[0].keys()), truth),
    ]
    os.makedirs(args.out, exist_ok=True)
    for name, cols, rows in tables:
        with open(os.path.join(args.out, f"{name}.csv"), "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=cols)
            w.writeheader()
            w.writerows(rows)
        print(f"{name:26s}{len(rows):>9,d} rows")


if __name__ == "__main__":
    main()
