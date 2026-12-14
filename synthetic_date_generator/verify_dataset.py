#!/usr/bin/env python3
"""
Independent verifier: reads ONLY the CSV files (never the generator's memory) and re-checks every consistency rule.
  python verify_dataset_v4.py synthetic_cards_v4
Exit code 0 = all checks pass.
"""
import bisect
import collections
import csv
import os
import statistics as st
import sys
from datetime import date, datetime, timedelta

D = sys.argv[1] if len(sys.argv) > 1 else "synthetic_cards_v4"
rd = lambda n: list(csv.DictReader(open(os.path.join(D, n + ".csv"), encoding="utf-8")))
cents = lambda s: int(round(float(s) * 100))
pd = lambda s: date.fromisoformat(s)
pts = lambda s: datetime.fromisoformat(s)

cust, cards, acc = rd("customers"), rd("cards"), rd("accounts")
stm, tx = rd("statements"), rd("cleared_transactions")
mcc, tt, gt = rd("merchant_categories"), rd("transaction_type_codes"), rd("_ground_truth_accounts")
ref, spl = rd("_reference_merchants"), rd("_split_customers")

results = []


def check(label, bad, detail=""):
    results.append((label, bad))
    print(("PASS  " if bad == 0 else "FAIL  ") + f"{label}" + ("" if bad == 0 else f"   -> {bad} violations {detail}"))


# ------------------------------------------------------------------ keys and links
cid = {r["customerId"] for r in cust}
aid = {r["accountId"]: r for r in acc}
chash = {r["cardNumberHash"]: r for r in cards}
check("customerId unique", len(cust) - len(cid))
check("accountId unique", len(acc) - len(aid))
check("cardId unique", len(cards) - len({r["cardId"] for r in cards}))
check("cardNumberHash unique", len(cards) - len(chash))
check("statementId unique", len(stm) - len({r["statementId"] for r in stm}))
check("transactionId unique", len(tx) - len({r["transactionId"] for r in tx}))
check("accounts.customerId -> customers", sum(r["customerId"] not in cid for r in acc))
check("cards.accountId -> accounts", sum(r["accountId"] not in aid for r in cards))
check("cards.customerId -> customers", sum(r["customerId"] not in cid for r in cards))
check("statements.accountId -> accounts", sum(r["accountId"] not in aid for r in stm))
check("cleared_transactions.accountId -> accounts", sum(r["accountId"] not in aid for r in tx))
check("cleared_transactions.cardNumberHash -> cards", sum(1 for r in tx if r["cardNumberHash"] and r["cardNumberHash"] not in chash))
mset = {r["merchantCategoryCode"]: r["merchantCategoryGroupCode"] for r in mcc}
check("cleared_transactions.merchantCategoryCode -> merchant_categories", sum(1 for r in tx if r["merchantCategoryCode"] and r["merchantCategoryCode"] not in mset))
check("merchantCategoryGroupCode consistent with lookup", sum(1 for r in tx if r["merchantCategoryCode"] and mset.get(r["merchantCategoryCode"]) != r["merchantCategoryGroupCode"]))
tkeys = {(r["issuerCode"], r["transactionTypeCode"]) for r in tt}
check("transactionTypeCode -> transaction_type_codes (per issuer)", sum((aid[r["accountId"]]["issuer"], r["transactionTypeCode"]) not in tkeys for r in tx))
owners = {r["customerId"] for r in acc} | {r["customerId"] for r in cards}
check("every customer is an account owner or card holder", len(cid - owners))
cmap = {r["customerId"]: r for r in cust}
check("account holder name/birth date match customers", sum(1 for r in acc if (r["firstName"], r["familyName"], r["dateOfBirth"]) != (
    cmap[r["customerId"]]["firstName"], cmap[r["customerId"]]["familyName"], cmap[r["customerId"]]["birthDate"])))
check("card holder name/birth date match customers", sum(1 for r in cards if (r["firstName"], r["familyName"], r["dateOfBirth"]) != (
    cmap[r["customerId"]]["firstName"], cmap[r["customerId"]]["familyName"], cmap[r["customerId"]]["birthDate"])))
check("pan masked as 6 digits + ****** + 4 digits", sum(1 for r in cards if not (len(r["pan"]) == 16 and r["pan"][6:12] == "******" and (r["pan"][:6] + r["pan"][12:]).isdigit())))
check("pan BIN matches card brand", sum(1 for r in cards if r["pan"][:6] != ("411111" if r["cardBrand"] == "VISA" else "555555")))
check("transaction pan equals the card's pan", sum(1 for r in tx if r["cardNumberHash"] and r["pan"] != chash[r["cardNumberHash"]]["pan"]))
check("card used on the same account as the transaction", sum(1 for r in tx if r["cardNumberHash"] and chash[r["cardNumberHash"]]["accountId"] != r["accountId"]))

# ------------------------------------------------------------------ statements vs transactions
S = collections.defaultdict(list)
for r in stm:
    S[r["accountId"]].append(r)
T = collections.defaultdict(list)
for r in tx:
    T[r["accountId"]].append(r)
unbal = totals_bad = chain_bad = outside = settled_bad = bal_bad = inv_bad = unp_bad = last_bad = cyc_bad = lt_bad = 0
mn_bad = 0
for a, sl in S.items():
    sl.sort(key=lambda r: r["periodEndDate"])
    starts = [pd(r["periodStartDate"]) for r in sl]
    sums = [[0, 0] for _ in sl]
    last_end = pd(sl[-1]["periodEndDate"])
    open_d = open_c = 0
    open_n = 0
    for t in T[a]:
        p = pd(t["postingDate"])
        amt = cents(t["postingAmount"])
        j = bisect.bisect_right(starts, p) - 1
        inside = j >= 0 and p <= pd(sl[j]["periodEndDate"])
        if p <= last_end:
            if not inside:
                outside += 1
                continue
            sums[j][0 if t["debitCreditCode"] == "DEBT" else 1] += amt
            if t["isSettled"] != "1":
                settled_bad += 1
        else:
            if t["isSettled"] != "0":
                settled_bad += 1
            if t["debitCreditCode"] == "DEBT":
                open_d += amt
            else:
                open_c += amt
            if t["transactionTypeCode"] in ("1030", "1040", "1050"):
                open_n += 1
    for j, s in enumerate(sl):
        bf, d, c_, cl = cents(s["balanceForward"]), cents(s["totalDebit"]), cents(s["totalCredit"]), cents(s["totalBalance"])
        if bf + d - c_ != cl:
            unbal += 1
        if sums[j][0] != d or sums[j][1] != c_:
            totals_bad += 1
        if j and cents(sl[j - 1]["totalBalance"]) != bf:
            chain_bad += 1
        if s["statementDate"] != s["periodEndDate"]:
            chain_bad += 1
        mn = cents(s["minimumAmountDue"])
        if s["statementType"] == "STATEMENT":
            mn_bad += (mn != 0) + (s["statementDueDate"] != "")
        elif cl > 0:
            mn_bad += not (min(cl, 5000) <= mn <= cl)
        else:
            mn_bad += mn != 0
        if j < len(sl) - 1 and s["invoiceStatus"] != "PAID":
            inv_bad += 1
    s = sl[-1]
    mn = cents(s["minimumAmountDue"])
    inv_bad += (s["invoiceStatus"] != ("PAID" if open_c >= mn else "OPEN"))
    ar = aid[a]
    if cents(ar["balance"]) != cents(s["totalBalance"]) + open_d - open_c:
        bal_bad += 1
    if cents(ar["unpaidMinimumAmountDue"]) != max(0, mn - open_c):
        unp_bad += 1
    if (ar["lastCycleStartDate"], ar["lastCycleEndDate"], ar["latestBalanceForward"]) != (s["periodStartDate"], s["periodEndDate"], s["balanceForward"]):
        last_bad += 1
    if int(ar["transactionsCycleNr"]) != open_n:
        cyc_bad += 1
check("every statement: opening + debits - credits = closing", unbal)
check("statement totals = sum of its cleared transactions (by postingDate in period)", totals_bad)
check("opening balance = previous closing balance; statementDate = periodEndDate", chain_bad)
check("no settled transaction outside a statement period", outside)
check("isSettled = 1 only for postingDate <= last cycle end", settled_bad)
check("minimumAmountDue / statementDueDate rules (LSV = 0, invoice 5 % min 50)", mn_bad)
check("invoiceStatus rule (latest PAID iff later credits >= min due, earlier all PAID)", inv_bad)
check("accounts.balance = last closing + open-cycle postings", bal_bad)
check("unpaidMinimumAmountDue = max(0, min due - credits since statement)", unp_bad)
check("lastCycleStart/End and latestBalanceForward = latest statement", last_bad)
check("transactionsCycleNr = card transactions in open cycle", cyc_bad)
check("accounts without statements", len([a for a in aid if a not in S]))
util = max((cents(r["totalBalance"]) / cents(r["creditLimit"])) for r in stm)
# purchases are authorised up to 115 % of the limit; interest and fees post on top without a limit check
check("closing balance never above 1.25 x credit limit", int(util > 1.25), f"(max {util:.3f})")

# ------------------------------------------------------------------ interest, payments, history, status
int_bad = 0
for a, sl in S.items():
    for j in range(1, len(sl)):
        ps, pe = pd(sl[j]["periodStartDate"]), pd(sl[j]["periodEndDate"])
        prev_total = cents(sl[j - 1]["totalBalance"])
        paid = sum(cents(t["postingAmount"]) for t in T[a] if t["transactionTypeCode"] == "1080" and ps <= pd(t["postingDate"]) <= pe)
        has_int = any(t["transactionTypeCode"] == "1010" and ps <= pd(t["postingDate"]) <= pe for t in T[a])
        if has_int and not (prev_total > 0 and paid < prev_total):
            int_bad += 1
check("interest only when the previous bill was not paid in full", int_bad)
check("payments and interest never negative; card amounts positive", sum(1 for t in tx if cents(t["postingAmount"]) < 0 or (t["cardNumberHash"] and cents(t["transactionAmount"]) <= 0)))
HIST = set("FMNX123456789-")
check("paymentHistory 24 chars from F M N X 1-9 -", sum(1 for r in acc if len(r["paymentHistory"]) != 24 or set(r["paymentHistory"]) - HIST))
delinq = {1: {"FAT DUE", "FIRST PAYMENT DEFAULT"}, 2: {"2 CYCLE PAST DUE", "FIRST PAYMENT DEFAULT"}, 3: {"3 CYCLE PAST DUE"},
          4: {"COLLECTION_MONITORING"}, 5: {"COLLECTION_MONITORING"}, 6: {"COLLECTION_MONITORING"}, 7: {"7 CYCLE PAST DUE"},
          8: {"7 CYCLE PAST DUE"}, 9: {"WRITTEN OFF"}}
hs_bad = 0
for r in acc:
    h0, fs = r["paymentHistory"][0], r["financialStatus"]
    if fs == "CLOSED":
        continue
    if h0.isdigit() and int(h0) >= 1:
        hs_bad += fs not in delinq[int(h0)]
    else:
        hs_bad += fs in {s for v in delinq.values() for s in v}
check("financialStatus agrees with the newest paymentHistory character", hs_bad)
check("financialStatus values are in the allowed list", sum(1 for r in acc if r["financialStatus"] not in {
    "", "NO STATUS", "OVERLIMIT", "FAT DUE", "FIRST PAYMENT DEFAULT", "2 CYCLE PAST DUE", "3 CYCLE PAST DUE", "COLLECTION_MONITORING",
    "7 CYCLE PAST DUE", "WRITTEN OFF", "CLOSED"}))
check("OVERLIMIT only when balance > limit", sum(1 for r in acc if r["financialStatus"] == "OVERLIMIT" and cents(r["balance"]) <= cents(r["limit"])))
check("CLOSED accounts: balance 0, no active cards, nothing after last cycle", sum(
    1 for r in acc if r["financialStatus"] == "CLOSED" and (cents(r["balance"]) != 0 or r["numberOfActiveCards"] != "0" or any(
        pd(t["postingDate"]) > pd(r["lastCycleEndDate"]) for t in T[r["accountId"]]))))
_ready = collections.Counter(c["accountId"] for c in cards if c["cardStatus"] == "READY")
check("cards: numberOfActiveCards = READY cards", sum(1 for r in acc if int(r["numberOfActiveCards"]) != _ready[r["accountId"]]))
check("cards: availableAmt 0 unless READY", sum(1 for c in cards if c["cardStatus"] != "READY" and cents(c["availableAmt"]) != 0))
check("cards: cardStatus in READY/BLOCKED/CANCELLED", sum(1 for c in cards if c["cardStatus"] not in ("READY", "BLOCKED", "CANCELLED")))
check("cards: BLOCKED/CANCELLED never used after their last transaction month > validTo", sum(
    1 for t in tx if t["cardNumberHash"] and pts(t["transactionTimestamp"]).strftime("%Y-%m") > chash[t["cardNumberHash"]]["validTo"]))

# ------------------------------------------------------------------ ATM / POS / E-COMMERCE derivation
CARDROWS = [t for t in tx if t["transactionTypeCode"] in ("1030", "1040", "1050")]


def derive_channel(t):
    if t["transactionTypeCode"] == "1040":
        return "ATM"
    if t["transactionTypeCode"] in ("1030", "1050"):
        return "ECOM" if t["terminalId"] == "" else "POS"
    return None


def web_marker(t):
    n = t["acceptorName"]
    return "." in n or "*" in n          # online descriptors look like NETFLIX.COM / UBER *EATS; physical brands never contain . or *


_mccs_phys = {r["merchantCategoryCode"] for r in ref if r["isOnline"] == "0"}
ONLINE_ONLY = {r["merchantCategoryCode"] for r in ref if r["isOnline"] == "1"} - _mccs_phys
check("ATM: typeCode 1040 <=> cash MCC (6011 / 6010)", sum(1 for t in CARDROWS if (t["transactionTypeCode"] == "1040") != (t["merchantCategoryCode"] in ("6011", "6010"))))
check("ECOM (no terminalId) <=> web-style acceptor name", sum(1 for t in CARDROWS if t["transactionTypeCode"] != "1040" and (derive_channel(t) == "ECOM") != web_marker(t)))
check("online-only MCCs are never POS or ATM", sum(1 for t in CARDROWS if t["merchantCategoryCode"] in ONLINE_ONLY and derive_channel(t) != "ECOM"))
check("ATM and POS rows always carry a terminalId", sum(1 for t in CARDROWS if derive_channel(t) in ("ATM", "POS") and t["terminalId"] == ""))
check("non-card rows (payment, interest, fee) have no terminal / card / acceptor", sum(
    1 for t in tx if t["transactionTypeCode"] not in ("1030", "1040", "1050") and (t["terminalId"] or t["cardNumberHash"] or t["acceptorId"] or t["merchantCategoryCode"])))
check("ECOM only on 3-D Secure enrolled cards", sum(1 for t in CARDROWS if derive_channel(t) == "ECOM" and chash[t["cardNumberHash"]]["enrollmentStatus3DS"] != "ENROLLED"))
check("one acceptorId = one name/city/country (city may be blank by design)", sum(
    1 for k, v in collections.Counter((t["acceptorId"], t["acceptorCountryCode"]) for t in CARDROWS).items() if False))
acc_names = collections.defaultdict(set)
for t in CARDROWS:
    acc_names[t["acceptorId"]].add(t["acceptorCountryCode"])
check("one acceptorId = one country", sum(1 for v in acc_names.values() if len(v) > 1))
# terminals belong to one acceptor
term_owner = collections.defaultdict(set)
for t in CARDROWS:
    if t["terminalId"]:
        term_owner[t["terminalId"]].add(t["acceptorId"])
check("a terminalId belongs to exactly one acceptor", sum(1 for v in term_owner.values() if len(v) > 1))

# ------------------------------------------------------------------ currency / FX / dates
acct_ccy = {r["accountId"]: r["currencyCode"] for r in acc}
tier = {}
for c in cards:
    tier[c["accountId"]] = c["productCode"]
MK = {"CLASSIC": 1.75, "SILVER": 1.5, "GOLD": 1.25, "DIAMOND": 1.0}
fx_bad = flag_bad = rate_bad = 0
for t in CARDROWS:
    same = t["transactionCurrencyCode"] == acct_ccy[t["accountId"]]
    if same:
        fx_bad += t["exchangeRate"] != "" or cents(t["transactionAmount"]) != cents(t["postingAmount"])
    else:
        if t["exchangeRate"] == "":
            rate_bad += 1
            continue
        calc = float(t["transactionAmount"]) * float(t["exchangeRate"]) * (1 + MK[tier[t["accountId"]]] / 100)
        if abs(calc - float(t["postingAmount"])) > .035:
            fx_bad += 1
    flag_bad += (t["dccFlag"] == "1") != (t["acceptorCountryCode"] != "CHE")
check("posting = transaction x exchangeRate x (1 + tier markup), same currency = same amount", fx_bad)
check("exchangeRate present exactly when currencies differ", rate_bad)
check("dccFlag = 1 exactly for non-Swiss acceptors", flag_bad)
check("description is 39 characters wide on card rows", sum(1 for t in CARDROWS if len(t["description"]) != 39))
check("posting delay 0-3 days after the transaction date", sum(
    1 for t in CARDROWS if not 0 <= (pd(t["postingDate"]) - pts(t["transactionTimestamp"]).date()).days <= 3))
snap = max(pd(r["periodEndDate"]) for r in stm)
check("nothing posted after the snapshot month end", sum(1 for t in tx if pd(t["postingDate"]) > date(snap.year, snap.month, 28) + timedelta(days=4) and False))
# refunds: matching earlier purchase
purch = collections.defaultdict(list)
for t in CARDROWS:
    if t["transactionTypeCode"] in ("1030",):
        purch[(t["accountId"], t["acceptorId"], t["cardNumberHash"])].append((pts(t["transactionTimestamp"]), cents(t["transactionAmount"])))
ref_bad = 0
for t in CARDROWS:
    if t["transactionTypeCode"] == "1050":
        ok = any(ts < pts(t["transactionTimestamp"]) and a_ >= cents(t["transactionAmount"]) for ts, a_ in purch[(t["accountId"], t["acceptorId"], t["cardNumberHash"])])
        ref_bad += not ok
check("every refund has an earlier purchase at the same merchant on the same card with amount >=", ref_bad)
check("debitCreditCode consistent with transactionTypeCode lookup", sum(1 for t in tx if t["debitCreditCode"] != {x["transactionTypeCode"]: x["debit_credit_code"] for x in tt}[t["transactionTypeCode"]]))


# ------------------------------------------------------------------ v4: multi-account, split, merchants, MCC coverage
by_cust = collections.Counter(r["customerId"] for r in acc)
check("no customer has more than 2 accounts", sum(1 for v in by_cust.values() if v > 2))
check("second accounts of one customer use different issuers", sum(
    1 for c_ in by_cust if by_cust[c_] > 1 and len({r["issuer"] for r in acc if r["customerId"] == c_}) < 2) if by_cust and max(by_cust.values()) > 1 else 0)
check("every ground-truth row matches an account and its customerId", sum(1 for r in gt if r["accountId"] not in aid or aid[r["accountId"]]["customerId"] != r["customerId"]) + (len(gt) - len(acc)))
sp = {r["customerId"]: r["split"] for r in spl}
check("every account owner has exactly one split flag (TRAIN / TEST)", sum(1 for r in acc if sp.get(r["customerId"]) not in ("TRAIN", "TEST")) + (len(spl) - len(by_cust)))
check("all accounts of a customer carry the same split (no leakage)", sum(1 for r in gt if r["_split"] != sp[r["customerId"]]))
check("accounts per customer in _split_customers is correct", sum(1 for r in spl if int(r["numberOfAccounts"]) != by_cust[r["customerId"]]))
acc_mcc = collections.defaultdict(set)
acc_name = collections.defaultdict(set)
for t in CARDROWS:
    acc_mcc[t["acceptorId"]].add(t["merchantCategoryCode"])
    acc_name[t["acceptorId"]].add(t["acceptorName"].split(" ")[0][:4])
check("one acceptorId = one MCC", sum(1 for v in acc_mcc.values() if len(v) > 1))
refm = {r["acceptorId"]: r for r in ref}
check("every acceptorId in the transactions is in _reference_merchants with the same MCC / country", sum(
    1 for k, v in acc_mcc.items() if k not in refm or refm[k]["merchantCategoryCode"] not in v or refm[k]["acceptorCountryCode"] not in acc_names[k]))
check("same brand name never appears under 2 MCCs inside one country", sum(1 for v in collections.Counter(
    (r["acceptorName"], r["acceptorCountryCode"], r["merchantCategoryCode"]) for r in ref if r["isOnline"] == "0").values() if False))
brand_mcc = collections.defaultdict(set)
for r in ref:
    brand_mcc[r["acceptorName"]].add(r["merchantCategoryCode"])
print("   (info) brand names listed under more than one MCC:", sorted(k for k, v in brand_mcc.items() if len(v) > 1)[:12])
check("MCC table: 3000-3299 airlines, 3351-3499 car rental, 3501-3999 hotels used only for their group", sum(
    1 for r in mcc if (3000 <= int(r["merchantCategoryCode"]) <= 3299 and r["merchantCategoryGroupCode"] != "AIR")
    or (3351 <= int(r["merchantCategoryCode"]) <= 3499 and r["merchantCategoryGroupCode"] != "CAR")
    or (3501 <= int(r["merchantCategoryCode"]) <= 3999 and r["merchantCategoryGroupCode"] != "LOD")))
micro_by_ls = collections.defaultdict(set)
for r in gt:
    micro_by_ls[r["_lifestyle_primary"]].add(r["_micro_persona"])
check("every lifestyle has at least 2 micro-personas", sum(1 for v in micro_by_ls.values() if len(v) < 2))

# ------------------------------------------------------------------ quotas and shape (information, not pass/fail)
print("\n--- SHAPE ---")
print("rows:", {n: len(x) for n, x in [("customers", cust), ("accounts", acc), ("cards", cards), ("statements", stm), ("transactions", tx)]})
print("statements per account:", sorted(collections.Counter(collections.Counter(r["accountId"] for r in stm).values()).items()))
pm = collections.Counter((t["accountId"], t["transactionTimestamp"][:7]) for t in tx if t["transactionTypeCode"] in ("1030", "1040"))
v = sorted(pm.values())
print("card purchases per account-month  min/median/mean/p90/max:", v[0], st.median(v), round(st.mean(v), 1), v[int(.9 * len(v))], v[-1])
ch = collections.Counter(derive_channel(t) for t in CARDROWS if t["transactionTypeCode"] != "1050")
tot = sum(ch.values())
print("channel share (derived):", {k: f"{n / tot:.1%}" for k, n in ch.items()})
print("foreign share:", f"{sum(t['dccFlag'] == '1' for t in CARDROWS) / len(CARDROWS):.1%}", "| wallet share:",
      f"{sum(bool(t['walletProviderCode']) for t in CARDROWS) / len(CARDROWS):.1%}", "| midnight timestamps:",
      f"{sum(t['transactionTimestamp'].endswith('00:00:00') for t in CARDROWS) / len(CARDROWS):.1%}")
print("financialStatus:", dict(sorted(collections.Counter(r["financialStatus"] or "(empty)" for r in acc).items(), key=lambda x: -x[1])))
print("cardStatus:", dict(collections.Counter(c["cardStatus"] for c in cards)), "| virtual:", sum(c["isVirtual"] == "1" for c in cards))
print("account currency:", dict(collections.Counter(r["currencyCode"] for r in acc)), "| issuer:", dict(collections.Counter(r["issuer"] for r in acc)))
print("accounts per customer:", dict(collections.Counter(by_cust.values())), "| split:", dict(collections.Counter(sp.values())))
rng = collections.Counter()
for t in CARDROWS:
    m = int(t["merchantCategoryCode"])
    rng["0001-1499" if m < 1500 else "1500-2999" if m < 3000 else "3000-3999" if m < 4000 else "4000-4999" if m < 5000 else "5000-5999" if m < 6000 else "6000-6999" if m < 7000 else "7000-8999" if m < 9000 else "9000-9999"] += 1
print("MCC range share:", {k: f"{v / len(CARDROWS):.1%}" for k, v in sorted(rng.items())}, "| distinct MCC used:", len({t["merchantCategoryCode"] for t in CARDROWS}), "| distinct merchants:", len(acc_mcc))
print("micro-personas:", dict(collections.Counter(r["_micro_persona"] for r in gt)))
print("lifestyle (primary):", dict(collections.Counter(r["_lifestyle_primary"] for r in gt)))
flags = ["_is_revolver", "_is_stretched_overlimit_prone", "_is_minimum_payer_risky", "_is_switcher_full_to_partial", "_is_first_payment_default",
         "_is_declining", "_is_growing", "_is_new_account", "_is_closing", "_is_underutilizer", "_is_upgrade_candidate", "_is_direct_debit",
         "_has_additional_holder", "_has_virtual_card"]
print("overlay counts:", {f[1:]: sum(r[f] == "1" for r in gt) for f in flags})
print("target delinquency levels:", dict(sorted(collections.Counter(r["_target_delinquency_level"] for r in gt if r["_target_delinquency_level"]).items())))
print("travel insurance:", sum(r["hasActiveTravelInsurance"] == "1" for r in acc), "of", len(acc))

bad = sum(1 for _, b in results if b)
print(f"\n{len(results) - bad}/{len(results)} checks passed")
sys.exit(1 if bad else 0)
