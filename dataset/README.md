# Synthetic Swiss credit-card dataset v4 (all data is invented)

Generated with `generate_card_data_v4.py --customers 6000 --test 1000 --months 12 --end 2026-11 --seed 2026`
Checked with `verify_dataset_v4.py` (74 checks, reads only the CSV files).

## Model tables (original model and column names)
| file | rows | note |
|---|---|---|
| customers.csv | 7,300 | 6,000 account owners + 1,300 additional card holders |
| accounts.csv | 6,300 | 5,700 customers have 1 account, 300 (5 %) have 2 (different issuer) |
| cards.csv | 13,153 | |
| statements.csv | 63,133 | |
| cleared_transactions.csv [dataset_part*.csv] | 1,271,185 | |
| merchant_categories.csv | 123 MCCs | 0742 ... 9402; airlines 3000-3299, car rental 3351-3499, hotels 3501-3999 are brand-specific |
| transaction_type_codes.csv | 30 | |

Additions to the original model: `transactionCurrencyCode`, `exchangeRate`, `terminalId`, financialStatus `CLOSED`.

## Helper and hidden files (start with `_`)
* `_ground_truth_accounts.csv` - hidden labels per account: lifestyle (6 macro), micro-persona (17), overlays, split. **Never give to a model.**
* `_split_customers.csv` - TRAIN (5,000) / TEST (1,000) per customer. All accounts of one customer are in the same split.
* `_reference_merchants.csv` - the 4,309 acceptors that appear in the transactions (name, city, country, MCC, online flag). The original model has no merchant table.

## Macro lifestyles (hidden) and overlays
HIGH_VALUE (stable, high spend), SHOPPER (retail + e-commerce), TRAVELER, DINING_EVERYDAY, DIGITAL, LOW_ACTIVITY.
Revolver and Declining are payment / trend overlays, not lifestyles: they are visible in paymentHistory, balance vs limit, interest and the transaction-count trend.

## Channel
ATM / POS / ECOM are derived, see `derive_channel.py`. Account currency and card-holder rules are as in v3.

## Merchants
Real brands (Migros, Coop, SBB, Lufthansa, Hilton ...) were assigned the standard MCC of their business type. Real merchants may use other MCCs in practice. All amounts, customers, balances and transactions are simulated.
