"""
Channel (ATM / POS / ECOM) from the columns that really exist in cleared_transactions.
No extra column is stored: this is feature engineering.

    channel = derive_channel(row)          # row = dict from csv.DictReader

Rule, in priority order
  1. transactionTypeCode == '1040'                      -> 'ATM'   (cash withdrawal: ATM or bank counter, MCC 6011 / 6010)
  2. transactionTypeCode in ('1030', '1050')
        terminalId is empty                             -> 'ECOM'  (card not present: no physical terminal)
        terminalId is filled                            -> 'POS'   (card present)
  3. anything else (payment 1080, interest 1010, fees 1060 / 1070) -> None (not a card transaction)

Corroborating signals (use them as a sanity check or a confidence score):
  * web_style_name(row): acceptorName contains '.EXAMPLE' or starts with 'PAYPAL *'
  * online_only_mcc(row): MCC 5815 5816 5818 5964 5965 5969 4899
  * virtual card, 3-D Secure enrolled card, evening time stamps

Same thing in SQL:
  CASE WHEN transactionTypeCode = '1040' THEN 'ATM'
       WHEN transactionTypeCode IN ('1030','1050') AND COALESCE(terminalId,'') = '' THEN 'ECOM'
       WHEN transactionTypeCode IN ('1030','1050') THEN 'POS' END
"""

ONLINE_ONLY_MCC = {"5815", "5816", "5818", "5964", "5965", "5969", "4899"}


def derive_channel(row):
    code = row["transactionTypeCode"]
    if code == "1040":
        return "ATM"
    if code in ("1030", "1050"):
        return "ECOM" if (row.get("terminalId") or "") == "" else "POS"
    return None


def web_style_name(row):
    n = row.get("acceptorName") or ""
    return ".EXAMPLE" in n or n.startswith("PAYPAL *")


def online_only_mcc(row):
    return row.get("merchantCategoryCode") in ONLINE_ONLY_MCC


def foreign_kind(row):
    """'domestic' | 'foreign_online' | 'foreign_physical' - keeps online purchases at foreign web shops out of the travel signal"""
    if row.get("acceptorCountryCode") in ("", "CHE", None):
        return "domestic"
    return "foreign_online" if derive_channel(row) == "ECOM" else "foreign_physical"


if __name__ == "__main__":
    import collections
    import csv
    import sys
    d = sys.argv[1] if len(sys.argv) > 1 else "."
    c = collections.Counter()
    for r in csv.DictReader(open(f"{d}/cleared_transactions.csv", encoding="utf-8")):
        ch = derive_channel(r)
        if ch:
            c[(ch, web_style_name(r))] += 1
    print("channel x web-style-name:", dict(c))
