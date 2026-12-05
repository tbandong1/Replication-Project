################################################################################
# FoodAidReg_dplyr.R
#
# dplyr version of FoodAidReg.R -- R translation of FoodAidReg.do, the
# replication code for
#   Nunn, N. and N. Qian (2014). "US Food Aid and Civil Conflict."
#   American Economic Review 104(6): 1630-1666.
#
# Same estimates as FoodAidReg.R. The difference is style: all data
# construction uses dplyr verbs (mutate, filter, group_by, arrange, case_when,
# across, ...) instead of base-R indexing, and output tables are built with
# dplyr/tidyr. Estimation still uses fixest (dplyr does not estimate models).
#
# Packages: haven, dplyr, tidyr, fixest, sandwich
#   install.packages(c("haven", "dplyr", "tidyr", "fixest", "sandwich"))
#
# Output: .csv tables and a log in R_output_dplyr/ (FoodAidReg.R's R_output/
# and the original Stata files are not touched).
#
# See FoodAidReg.R's header for translation notes and for how the results
# compare with the original Stata output.
################################################################################

suppressPackageStartupMessages({
  library(haven)
  library(dplyr)
  library(tidyr)
  library(fixest)
  library(sandwich)
})

## ---- Paths & options --------------------------------------------------------
data_dir <- "~/Documents/ECON565-Project/replication-data/Replication-Files"
out_dir  <- file.path(data_dir, "R_output_dplyr")
dir.create(out_dir, showWarnings = FALSE)

tables_to_run <- 1:13          # e.g. c(2, 6) to run only Tables 2 and 6
write_log     <- TRUE          # mirror console output to R_output_dplyr/FoodAidReg_R.log

if (write_log) sink(file.path(out_dir, "FoodAidReg_R.log"), split = TRUE)
run <- function(t) t %in% tables_to_run

## Small-sample corrections (to match Stata)
SSC_REG <- ssc(adj = TRUE,  fixef.K = "full", cluster.adj = TRUE)  # reg, cluster()
SSC_IV2 <- ssc(adj = FALSE, fixef.K = "full", cluster.adj = FALSE) # ivreg2, cluster() w/o small

FE_MAIN <- "risocode + year^wb_region"   # i.risocode i.year*i.wb_region
FE_T3   <- "risocode"                    # i.risocode ...
TREND   <- "i(wb_region, year)"          # ... i.wb_region*year (region-specific linear trends)

################################################################################
## Helper functions: data construction
################################################################################

# Stata's ln(): missing for x <= 0 (R would give -Inf / NaN)
stata_ln <- function(x) if_else(!is.na(x) & x > 0, log(x), NA_real_)

# NA-safe logical (Stata treats a missing condition as false)
lg <- function(x) !is.na(x) & x

# Time-series lag (k > 0) / lead (k < 0), like Stata's L.x / F.x.
# Use inside a mutate() grouped by panel id: gaps in 'time' give NA, as in Stata.
tlag <- function(x, time, k = 1) x[match(time - k, time)]

# bysort g: egen v = mean(x) if cond  -- use inside a mutate() grouped by g
cond_mean <- function(x, cond) {
  m <- mean(x[lg(cond)], na.rm = TRUE)
  if_else(lg(cond) & !is.nan(m), m, NA_real_)
}

# Max over the past K years of x (NA only if all K lags are missing)
past_max <- function(x, time, K) {
  as.numeric(do.call(pmax, c(lapply(1:K, function(k) tlag(x, time, k)), na.rm = TRUE)))
}

in_window <- function(d) between(d$year, 1971, 2006)

# Stata -summarize- (optionally with -detail- percentiles)
ssum <- function(d, vars, cond = TRUE, detail = FALSE, label = NULL) {
  long <- d %>%
    filter(lg(rep_len(cond, n()))) %>%
    select(all_of(vars)) %>%
    pivot_longer(everything(), names_to = "variable") %>%
    filter(!is.na(value)) %>%
    mutate(variable = factor(variable, levels = vars))
  res <- long %>%
    group_by(variable) %>%
    summarise(Obs = n(), Mean = mean(value), Std.Dev = sd(value),
              Min = min(value), Max = max(value), .groups = "drop")
  if (detail) {
    probs <- c(p1 = .01, p5 = .05, p10 = .10, p25 = .25, p50 = .5, p75 = .75, p90 = .90, p95 = .95, p99 = .99)
    pct <- long %>%
      group_by(variable) %>%
      reframe(stat = names(probs), q = quantile(value, probs, type = 2, names = FALSE)) %>%
      pivot_wider(names_from = stat, values_from = q)
    res <- left_join(res, pct, by = "variable")
  }
  if (!is.null(label)) cat("\n--", label, "--\n")
  res_print <- res %>% mutate(across(where(is.numeric), ~ signif(.x, 6)))
  print(data.frame(select(res_print, -variable), row.names = res_print$variable))
  invisible(res)
}

################################################################################
## Helper functions: estimation (fixest)
################################################################################

# Build and estimate a regression.
#   x    : exogenous regressors (character vector)
#   endo : endogenous regressors;  inst : excluded instruments
#   type : "reg" (Stata reg) or "iv2" (ivreg2) for the SE correction
est <- function(d, y, x = NULL, endo = NULL, inst = NULL, fe = FE_MAIN,
                subset = TRUE, type = if (is.null(endo)) "reg" else "iv2", cluster = TRUE) {
  rhs <- if (length(x)) paste(x, collapse = " + ") else "1"
  f <- paste(y, "~", rhs)
  if (!is.null(fe)) f <- paste(f, "|", fe)
  if (!is.null(endo)) f <- paste(f, "|", paste(endo, collapse = " + "), "~", paste(inst, collapse = " + "))
  subset <- lg(rep_len(subset, nrow(d)))
  vc <- if (cluster) ~risocode else "iid"
  # fixef.rm = "none": keep singleton FE observations, as Stata does
  # fixef.tol: tight demeaning tolerance (some specifications are ill-conditioned)
  m <- feols(as.formula(f), data = d, subset = subset, fixef.rm = "none", fixef.tol = 1e-10,
             notes = FALSE, warn = FALSE)
  # vcov_fix = FALSE: raw cluster-robust VCOV like Stata (not forced positive definite)
  summary(m, cluster = vc, ssc = if (type == "reg") SSC_REG else SSC_IV2, vcov_fix = FALSE)
}

# Row indicator for e(sample)
esample <- function(m, d) seq_len(nrow(d)) %in% obs(m)

# Coefficient name in a fixest model (IV endogenous vars are prefixed "fit_")
cn <- function(m, v) ifelse(paste0("fit_", v) %in% names(coef(m)), paste0("fit_", v), v)

# Kleibergen-Paap rk Wald F (one endogenous regressor, one instrument), with
# ivreg2's scaling (N-L)/N * (G-1)/G. See FoodAidReg.R for details.
kpF <- function(m) {
  refs <- suppressMessages(attr(fixef(m), "references"))
  L <- sum(!is.na(coef(m))) + sum(m$fixef_sizes) - sum(refs) - 1
  N <- nobs(m); G <- m$fixef_sizes[["risocode"]]
  unname(fitstat(m, "ivwald1")[[1]]$stat) * (N - L) / N * (G - 1) / G
}

# R-squared as reported by Stata (for IV: centered R2 of the structural residuals)
stata_r2 <- function(m) {
  if (isTRUE(m$is_iv)) {
    r <- resid(m); y <- drop(model.matrix(m, type = "lhs"))
    1 - sum(r^2) / sum((y - mean(y))^2)
  } else unname(r2(m, "r2"))
}

# lincom b1 + b2 + ...
lincom <- function(m, vars) {
  nm <- sapply(vars, function(v) cn(m, v))
  b <- coef(m)[nm]; V <- vcov(m)[nm, nm]
  est <- sum(b); se <- sqrt(sum(V))
  cat(sprintf("lincom %s = %.6f (se %.6f, z = %.3f, p = %.4f)\n",
              paste(vars, collapse = " + "), est, se, est / se, 2 * pnorm(-abs(est / se))))
  c(estimate = est, se = se)
}

# Standardized ("beta") coefficient: b * sd(x) / sd(y) on e(sample)
beta_coef <- function(m, d, v) {
  y  <- as.character(formula(m, "lhs")[[2]])
  es <- d %>% slice(obs(m))
  unname(coef(m)[cn(m, v)] * sd(es[[v]]) / sd(es[[y]]))
}

# -rivtest, ci level(90)-: Anderson-Rubin test & analytic CI for one endogenous
# regressor and one instrument, cluster-robust (controls & FE partialled out).
ar_ci <- function(m, d, y, endo, inst, x = NULL, fe = FE_MAIN, level = 0.90) {
  dd  <- d %>% slice(obs(m))
  rhs <- if (length(x)) paste(x, collapse = " + ") else "1"
  partial <- function(v) resid(feols(as.formula(paste(v, "~", rhs, "|", fe)), data = dd,
                                     fixef.rm = "none", fixef.tol = 1e-10, notes = FALSE, warn = FALSE))
  r <- tibble(risocode = dd$risocode, yt = partial(y), xt = partial(endo), zt = partial(inst))
  szz <- sum(r$zt^2)
  py <- sum(r$zt * r$yt) / szz; px <- sum(r$zt * r$xt) / szz
  sc <- r %>%                                     # cluster-level scores
    group_by(risocode) %>%
    summarise(sy = sum(zt * (yt - py * zt)) / szz, sx = sum(zt * (xt - px * zt)) / szz)
  Vyy <- sum(sc$sy^2); Vxx <- sum(sc$sx^2); Vyx <- sum(sc$sy * sc$sx)   # no G/(G-1), as rivtest
  cc <- qchisq(level, 1)
  A <- px^2 - cc * Vxx; B <- -2 * (py * px - cc * Vyx); C <- py^2 - cc * Vyy
  disc <- B^2 - 4 * A * C
  if (disc < 0) {
    ci <- if (A > 0) "empty set" else "(-inf, +inf)"
  } else {
    rt <- sort((-B + c(-1, 1) * sqrt(disc)) / (2 * A))
    ci <- if (A > 0) sprintf("[%.6f, %.6f]", rt[1], rt[2])
          else sprintf("(-inf, %.6f] U [%.6f, +inf)", rt[1], rt[2])
  }
  ar0 <- py^2 / Vyy
  cat(sprintf("Anderson-Rubin: chi2(1) = %.3f, p = %.4f;  %d%% AR conf. set for %s: %s\n",
              ar0, pchisq(ar0, 1, lower.tail = FALSE), round(100 * level), endo, ci))
  invisible(list(stat = ar0, ci = ci))
}

# -logit ..., cluster(risocode); margins, dydx(v) atmeans-
logit_me_atmeans <- function(d, y, x, v) {
  vars <- unique(c(y, setdiff(x, "factor(wb_region)"), "risocode",
                   if ("factor(wb_region)" %in% x) "wb_region"))
  dd <- d %>% filter(if_all(all_of(vars), ~ !is.na(.x)))
  m  <- glm(as.formula(paste(y, "~", paste(x, collapse = " + "))), family = binomial, data = dd)
  V  <- vcovCL(m, cluster = dd$risocode, type = "HC0", cadjust = TRUE)  # Stata: G/(G-1)
  b  <- coef(m); ok <- !is.na(b); b <- b[ok]
  xb <- colMeans(model.matrix(m))[ok]
  p  <- plogis(sum(xb * b)); s <- p * (1 - p)
  me <- unname(b[v] * s)
  g  <- b[v] * s * (1 - 2 * p) * xb; g[v] <- g[v] + s
  se <- sqrt(drop(t(g) %*% V %*% g))
  cat(sprintf("  logit N = %d;  coef(%s) = %.6f (se %.6f);  dy/dx at means = %.6f (se %.6f)\n",
              nobs(m), v, b[v], sqrt(V[v, v]), me, se))
  list(me = me, se = se, n = nobs(m))
}

## ---- Output tables (replaces outreg2) ----------------------------------------
# Results are collected in one long tibble (table, column, row, value) and
# pivoted to wide format when a table is written.
.tab_rows <- tibble(table = character(), col = integer(), title = character(),
                    row = character(), value = double())

add_col <- function(tab, m = NULL, keep = NULL, title = NULL, b = NULL, se = NULL,
                    n = NULL, r2 = NULL, extra = NULL, show_r2 = TRUE) {
  if (!is.null(m)) {
    nm <- sapply(keep, function(v) cn(m, v))
    b  <- setNames(coef(m)[nm], keep); se <- setNames(se(m)[nm], keep)
    n  <- nobs(m); if (show_r2) r2 <- stata_r2(m)
  }
  v <- names(b)   # coefficient row, then its standard-error row, for each variable
  coefs <- tibble(row   = c(rbind(v, paste0("  se(", v, ")"))),
                  value = c(rbind(unname(b), unname(se[v]))))
  stats <- tibble(row = c("Observations", if (!is.null(r2)) "R-squared", names(extra)),
                  value = c(n, r2, unlist(extra)))
  i <- n_distinct(.tab_rows$col[.tab_rows$table == tab]) + 1
  .tab_rows <<- bind_rows(.tab_rows,
    bind_rows(coefs, stats) %>%
      mutate(table = tab, col = i, title = if (is.null(title)) sprintf("(%d)", i) else title, .before = 1))
}

write_tab <- function(tab) {
  rows <- .tab_rows %>%
    filter(table == tab) %>%
    mutate(order = case_when(row == "Observations"         ~ 2,
                             row == "R-squared"            ~ 3,
                             grepl("^(KP|Joint)", row)     ~ 4,
                             .default                      = 1),
           first = match(row, unique(row)),
           fmt = case_when(is.na(value)          ~ "",
                           row == "Observations" ~ as.character(value),
                           .default = formatC(signif(value, 8), format = "fg", digits = 8)))
  titles <- rows %>% distinct(col, title) %>% arrange(col)
  wide <- rows %>%
    arrange(order, first) %>%
    select(row, col, fmt) %>%
    pivot_wider(names_from = col, values_from = fmt, values_fill = "") %>%
    rename_with(~ titles$title[match(.x, titles$col)], -row)
  write.csv(wide, file.path(out_dir, paste0(tab, ".csv")), row.names = FALSE)
  cat("\n=====", tab, "=====\n"); print(as.data.frame(wide), row.names = FALSE)
  .tab_rows <<- .tab_rows %>% filter(table != tab)
}

################################################################################
## Basic coding & cleaning (-> in-sample data set)
################################################################################
raw <- read_dta(file.path(data_dir, "FAid_Final.dta")) %>% zap_labels()

months <- c("jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec")
wvars  <- c(paste0("all_Precip_", months), paste0("all_Temp_", months))
crops  <- c("Oranges", "Grapes", "Lettuce", "Cotton_lint", "Onions_dry", "Grapefruit",
            "Cabbages", "Watermelons", "Carrots_turnips", "Peaches_nectarines")
yr <- function(p) paste0(p, "_y", 2:36)

# x_y2..x_y36: time-invariant country characteristic x interacted with year dummies
add_year_ints <- function(d, years = 1971:2006) {
  specs <- c(gdp = "ln_rgdpch_avg", usmil = "real_usmilaid_avg", usec = "real_us_nonfoodaid_ecaid_avg",
             rcereal = "recipient_pc_cereals_prod_avg", rimport = "cereal_pc_import_quantity_avg")
  ints <- lapply(names(specs), function(p) {
    cols <- lapply(2:length(years), function(k) d[[specs[[p]]]] * (d$year == years[k]))
    as_tibble(setNames(cols, paste0(p, "_y", 2:length(years))))
  })
  bind_cols(d, ints)
}

add_US_controls <- function(d) {
  d %>%
    mutate(USA_ln_income = stata_ln(USA_rgdpch)) %>%
    group_by(risocode) %>%
    mutate(ln_rgdpch_avg = cond_mean(ln_rgdpch, between(year, 1971, 2006))) %>%
    ungroup() %>%
    add_year_ints() %>%
    mutate(oil_fadum_avg           = oil_price_2011_USD * fadum_avg,
           US_income_fadum_avg     = USA_ln_income * fadum_avg,
           US_democ_pres_fadum_avg = US_president_democ * fadum_avg)
}

US_controls            <- c("oil_fadum_avg", "US_income_fadum_avg", "US_democ_pres_fadum_avg")
weather_controls       <- c(wvars, paste0(wvars, "_faavg"))
country_chars_controls <- c(yr("gdp"), yr("usmil"), yr("usec"))
cereals_controls       <- c(yr("rcereal"), yr("rimport"))
baseline_controls      <- c(US_controls, country_chars_controls, cereals_controls, weather_controls)

rescale_vars <- c("wheat_aid", "US_wheat_production", "recipient_wheat_prod", "recipient_cereals_prod",
                  "real_usmilaid", "real_us_nonfoodaid_ecaid", "non_us_oda_net", "non_us_oda_net2",
                  "world_wheat_aid", "world_cereals_aid", "non_US_wheat_aid", "non_US_cereals_aid")

insample0 <- raw %>%
  # Convert to thousands of tonnes - coefficients are easier to read
  mutate(across(all_of(rescale_vars), ~ .x / 1000)) %>%
  # Weather x average food aid probability
  mutate(across(all_of(wvars), ~ .x * fadum_avg, .names = "{.col}_faavg")) %>%
  group_by(obs) %>%
  mutate(
    # LDVs
    l_any_war             = tlag(any_war, year),
    l_inter_state         = tlag(inter_state, year),
    l_intra_state         = tlag(intra_state, year),
    l_US_wheat_production = tlag(US_wheat_production, year),
    # Lags and leads of wheat aid
    l_wheat_aid  = tlag(wheat_aid, year, 1),
    l2_wheat_aid = tlag(wheat_aid, year, 2),
    l3_wheat_aid = tlag(wheat_aid, year, 3),
    l4_wheat_aid = tlag(wheat_aid, year, 4),
    l5_wheat_aid = tlag(wheat_aid, year, 5),
    f_wheat_aid  = tlag(wheat_aid, year, -1),
    f2_wheat_aid = tlag(wheat_aid, year, -2),
    f3_wheat_aid = tlag(wheat_aid, year, -3),
    f4_wheat_aid = tlag(wheat_aid, year, -4),
    f5_wheat_aid = tlag(wheat_aid, year, -5),
    # Instruments
    instrument    = tlag(US_wheat_production, year, 1) * fadum_avg,  # baseline: US wheat prod (t-1) x avg food aid prob
    instrument2   = tlag(US_wheat_production, year, 1),              # uninteracted: US wheat prod (t-1)
    l_instrument  = tlag(US_wheat_production, year, 2) * fadum_avg,
    l2_instrument = tlag(US_wheat_production, year, 3) * fadum_avg,
    l3_instrument = tlag(US_wheat_production, year, 4) * fadum_avg,
    l4_instrument = tlag(US_wheat_production, year, 5) * fadum_avg,
    l5_instrument = tlag(US_wheat_production, year, 6) * fadum_avg,
    f_instrument  = US_wheat_production * fadum_avg,
    f2_instrument = tlag(US_wheat_production, year, -1) * fadum_avg,
    f3_instrument = tlag(US_wheat_production, year, -2) * fadum_avg,
    f4_instrument = tlag(US_wheat_production, year, -3) * fadum_avg,
    f5_instrument = tlag(US_wheat_production, year, -4) * fadum_avg,
    instrument3   = stata_ln(tlag(US_wheat_production, year, 1)) * fadum_avg,  # log version
    # Lagged US production of placebo crops
    across(all_of(paste0("USprod_", crops)), ~ tlag(.x, year), .names = "l_{.col}")
  ) %>%
  ungroup() %>%
  # Sample period
  filter(between(year, 1971, 2006)) %>%
  add_US_controls() %>%
  arrange(risocode, year)        # == "in_sample.dta" (kept in memory; original .dta not overwritten)

# in_sample indicator from the full-controls baseline IV regression
mark_in_sample <- function(d, y = "intra_state", x = baseline_controls, inst = "instrument", fe = FE_MAIN) {
  d %>% mutate(in_sample = esample(est(d, y, x, "wheat_aid", inst, fe = fe, subset = in_window(d)), d))
}

# Outcomes x 1000 (reduced-form panels)
times1000 <- function(d) mutate(d, across(c(any_war, intra_state, inter_state), ~ .x * 1000))

################################################################################
## TABLE 1: Summary statistics
################################################################################
if (run(1)) {
  d <- insample0 %>% mark_in_sample()
  ssum(d, c("any_war", "intra_state", "inter_state", "wheat_aid", "fadum_avg", "instrument2",
            "recipient_cereals_prod", "recipient_wheat_prod"), d$in_sample, label = "TABLE 1")
}

################################################################################
## TABLE 2: Baseline OLS & IV
################################################################################
all_controls <- c(cereals_controls, country_chars_controls, weather_controls, US_controls)
specs_T2 <- list(
  list(y = "any_war",     c = NULL),
  list(y = "any_war",     c = US_controls),
  list(y = "any_war",     c = c(weather_controls, US_controls)),
  list(y = "any_war",     c = c(country_chars_controls, weather_controls, US_controls)),
  list(y = "any_war",     c = all_controls),
  list(y = "intra_state", c = all_controls),
  list(y = "inter_state", c = all_controls))

if (run(2)) {
  d  <- insample0 %>% mark_in_sample()
  d1 <- times1000(d)
  # Panel A: OLS
  for (s in specs_T2) add_col("T2_PanelA_ols", est(d, s$y, c("wheat_aid", s$c), subset = d$in_sample), "wheat_aid")
  write_tab("T2_PanelA_ols")
  # Panel B: reduced form (outcomes x 1000)
  for (s in specs_T2) add_col("T2_PanelB_rf", est(d1, s$y, c("instrument", s$c), subset = d1$in_sample), "instrument")
  write_tab("T2_PanelB_rf")
  # Panel C: 2SLS
  for (s in specs_T2) {
    m <- est(d, s$y, s$c, "wheat_aid", "instrument", subset = d$in_sample)
    add_col("T2_PanelC_iv_second", m, "wheat_aid", extra = list(`KP F-Stat` = kpF(m)))
  }
  write_tab("T2_PanelC_iv_second")
  # Panel D: first stage
  for (s in specs_T2) add_col("T2_PanelD_iv_first", est(d, "wheat_aid", c("instrument", s$c), subset = d$in_sample), "instrument")
  write_tab("T2_PanelD_iv_first")
}

################################################################################
## TABLE 3: Uninteracted IV (region-specific linear trends)
################################################################################
if (run(3)) {
  US_controls2            <- c("oil_price_2011_USD", "USA_ln_income", "US_president_democ")
  weather_controls2       <- wvars
  country_chars_controls2 <- c("x1", "x2", "x3")
  cereals_controls2       <- c("x4", "x5")
  all2 <- c(cereals_controls2, country_chars_controls2, weather_controls2, US_controls2)
  specs <- list(
    list(y = "any_war",     c = NULL),
    list(y = "any_war",     c = US_controls2),
    list(y = "any_war",     c = c(weather_controls2, US_controls2)),
    list(y = "any_war",     c = c(country_chars_controls2, weather_controls2, US_controls2)),
    list(y = "any_war",     c = all2),
    list(y = "intra_state", c = all2),
    list(y = "inter_state", c = all2))
  specs <- lapply(specs, function(s) { s$c <- c(TREND, s$c); s })   # add region trends

  d <- insample0 %>%
    mutate(x1 = year * real_usmilaid_avg,
           x2 = year * real_us_nonfoodaid_ecaid_avg,
           x3 = year * ln_rgdpch_avg,
           x4 = year * recipient_pc_cereals_prod_avg,
           x5 = year * cereal_pc_import_quantity_avg) %>%
    mark_in_sample(y = "any_war", x = c(TREND, all2), inst = "instrument2", fe = FE_T3)
  d1 <- times1000(d)

  for (s in specs) add_col("T3_uninteracted_PanelA_ols",
                           est(d, s$y, c("wheat_aid", s$c), fe = FE_T3, subset = d$in_sample), "wheat_aid")
  write_tab("T3_uninteracted_PanelA_ols")

  for (s in specs) add_col("T3_uninteracted_PanelB_rf",
                           est(d1, s$y, c("instrument2", s$c), fe = FE_T3, subset = d1$in_sample), "instrument2")
  write_tab("T3_uninteracted_PanelB_rf")

  cat("\n-- Table 3 Panel C: Anderson-Rubin weak-IV-robust inference (rivtest) --\n")
  for (s in specs) {
    m <- est(d, s$y, s$c, "wheat_aid", "instrument2", fe = FE_T3, subset = d$in_sample)
    cat(s$y, ": "); ar_ci(m, d, s$y, "wheat_aid", "instrument2", s$c, fe = FE_T3)
    add_col("T3_uninteracted_PanelC_iv_second", m, "wheat_aid", extra = list(`KP F-Stat` = kpF(m)))
  }
  write_tab("T3_uninteracted_PanelC_iv_second")

  for (s in specs) add_col("T3_uninteracted_PanelD_iv_first",
                           est(d, "wheat_aid", c("instrument2", s$c), fe = FE_T3,
                               subset = d$in_sample & !is.na(d$any_war)), "instrument2")
  write_tab("T3_uninteracted_PanelD_iv_first")
}

################################################################################
## TABLE 4: Baseline with a lagged dependent variable
################################################################################
if (run(4)) {
  d  <- insample0 %>% mark_in_sample(x = c("l_intra_state", baseline_controls))
  d1 <- times1000(d)
  ldv <- c(rep("l_any_war", 5), "l_intra_state", "l_inter_state")

  for (i in seq_along(specs_T2)) { s <- specs_T2[[i]]
    add_col("T4_ldv_PanelA_ols", est(d, s$y, c(ldv[i], "wheat_aid", s$c), subset = d$in_sample),
            c("wheat_aid", ldv[i])) }
  write_tab("T4_ldv_PanelA_ols")

  for (i in seq_along(specs_T2)) { s <- specs_T2[[i]]
    add_col("T4_ldv_PanelB_rf", est(d1, s$y, c(ldv[i], "instrument", s$c), subset = d1$in_sample),
            c("instrument", ldv[i])) }
  write_tab("T4_ldv_PanelB_rf")

  for (i in seq_along(specs_T2)) { s <- specs_T2[[i]]
    m <- est(d, s$y, c(ldv[i], s$c), "wheat_aid", "instrument", subset = d$in_sample)
    add_col("T4_ldv_PanelC_iv_second", m, c("wheat_aid", ldv[i]), extra = list(`KP F-Stat` = kpF(m))) }
  write_tab("T4_ldv_PanelC_iv_second")

  # NOTE (original code): in Panel D, columns 6 and 7 use l_inter_state and
  # l_intra_state respectively (swapped relative to Panels A-C). Reproduced as is.
  ldv_D <- c(rep("l_any_war", 5), "l_inter_state", "l_intra_state")
  for (i in seq_along(specs_T2)) { s <- specs_T2[[i]]
    add_col("T4_ldv_PanelD_iv_first", est(d, "wheat_aid", c(ldv_D[i], "instrument", s$c), subset = d$in_sample),
            c("instrument", ldv_D[i])) }
  write_tab("T4_ldv_PanelD_iv_first")
}

################################################################################
## TABLE 5: Reduced-form placebo tests
################################################################################
if (run(5)) {
  d <- insample0 %>%
    mutate(intra_state     = intra_state * 1000,
           instrument_orig = instrument)
  smp <- in_window(d) & !is.na(d$wheat_aid)

  m <- est(d, "intra_state", c("instrument", baseline_controls), subset = smp)
  add_col("T5_Falsification_rf", m, "instrument", title = "Wheat/Baseline")
  add_col("T5_Falsification_rf_betas", b = c(instrument = beta_coef(m, d, "instrument")),
          se = c(instrument = NA), n = nobs(m), title = "Wheat/Baseline")

  for (x in crops) {
    # placebo instrument in thousands of MT, like the wheat instrument
    dx <- d %>% mutate(instrument = (.data[[paste0("l_USprod_", x)]] / 1000) * fadum_avg)
    m <- est(dx, "intra_state", c("instrument_orig", "instrument", baseline_controls), subset = smp)
    add_col("T5_Falsification_rf", m, c("instrument_orig", "instrument"), title = x)
    add_col("T5_Falsification_rf_betas",
            b = c(instrument_orig = beta_coef(m, dx, "instrument_orig"), instrument = beta_coef(m, dx, "instrument")),
            se = c(instrument_orig = NA, instrument = NA), n = nobs(m), title = x)
  }
  write_tab("T5_Falsification_rf")
  write_tab("T5_Falsification_rf_betas")

  # Summary statistics
  d <- d %>% mark_in_sample()
  ssum(d, paste0("USprod_", crops), d$in_sample, label = "TABLE 5: US production of placebo crops")
}

################################################################################
## TABLE 6: Alternative specifications
################################################################################
if (run(6)) {
  T6 <- function(m, dd, title, keep = "wheat_aid", kp = TRUE) {
    add_col("T6_alt_specs", m, keep, title = title, extra = if (kp) list(`KP F-Stat` = kpF(m)))
    add_col("T6_alt_specs_beta", b = setNames(sapply(keep, function(v) beta_coef(m, dd, v)), keep),
            se = setNames(rep(NA, length(keep)), keep), n = nobs(m), title = title)
  }

  # Col 1: baseline
  d <- insample0
  m <- est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = in_window(d))
  d <- d %>% mutate(in_sample = esample(m, d))
  T6(m, d, "baseline")

  # Lags of FAdum used in cols 2-4
  dlag <- d %>%
    group_by(obs) %>%
    mutate(l1_fadum = tlag(fadum, year, 1), l2_fadum = tlag(fadum, year, 2),
           l3_fadum = tlag(fadum, year, 3), l4_fadum = tlag(fadum, year, 4)) %>%
    ungroup()

  # Col 2: lagged FAdum
  dd <- dlag %>% mutate(l_fadum = l1_fadum, instrument = l_US_wheat_production * l_fadum)
  T6(est(dd, "intra_state", c("l_fadum", baseline_controls), "wheat_aid", "instrument", subset = dd$in_sample),
     dd, "using lagged FAdum")

  # Col 3: 2-year average of lagged FAdum (+ its square)
  dd <- dlag %>% mutate(xx = (l1_fadum + l2_fadum) / 2, instrument = l_US_wheat_production * xx, xx2 = xx^2)
  T6(est(dd, "intra_state", c("xx", "xx2", baseline_controls), "wheat_aid", "instrument", subset = dd$in_sample),
     dd, "using 2-year lagged FAdum")

  # Col 4: 4-year average of lagged FAdum (+ its square)
  dd <- dlag %>% mutate(xx = (l1_fadum + l2_fadum + l3_fadum + l4_fadum) / 4,
                        instrument = l_US_wheat_production * xx, xx2 = xx^2)
  m <- est(dd, "intra_state", c("xx", "xx2", baseline_controls), "wheat_aid", "instrument", subset = dd$in_sample)
  cat("\nTable 6 col 4 (first stage is weak): ")
  ar_ci(m, dd, "intra_state", "wheat_aid", "instrument", c("xx", "xx2", baseline_controls))
  T6(m, dd, "using 4-year lagged FAdum")

  # Col 5: wheat aid per capita (kg/person)
  dd <- d %>% mutate(wheat_aid = wheat_aid * 1000 * 1000 / total_population)
  T6(est(dd, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = dd$in_sample), dd, "normalize by pop")

  # Col 6: logs
  dd <- d %>% mutate(wheat_aid = stata_ln(1 + wheat_aid))
  T6(est(dd, "intra_state", baseline_controls, "wheat_aid", "instrument3", subset = dd$in_sample), dd, "logs")

  # Col 7: drop former Soviet countries
  soviet <- c("RUS", "ARM", "AZE", "BLR", "EST", "GEO", "KAZ", "KGZ", "LVA", "LTU", "MDA", "TJK", "TKM", "UKR", "UZB")
  dd <- d %>% filter(!risocode %in% soviet)
  T6(est(dd, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = dd$in_sample), dd, "No Soviet")

  # Col 8: drop 1971-1973
  T6(est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = d$in_sample & d$year >= 1974),
     d, "Dropping early yrs")

  # Col 9: add lagged wheat aid
  T6(est(d, "intra_state", baseline_controls, c("wheat_aid", "l_wheat_aid"), c("instrument", "l_instrument"),
         subset = d$in_sample), d, "Add lag", keep = c("l_wheat_aid", "wheat_aid"), kp = FALSE)

  # Col 10: add lead wheat aid
  T6(est(d, "intra_state", baseline_controls, c("wheat_aid", "f_wheat_aid"), c("instrument", "f_instrument"),
         subset = d$in_sample), d, "Add lead", keep = c("f_wheat_aid", "wheat_aid"), kp = FALSE)

  write_tab("T6_alt_specs")
  write_tab("T6_alt_specs_beta")
}

################################################################################
## TABLE 7: Onset & duration
################################################################################
if (run(7)) {
  # NOTE (original code): Table 7 starts again from FAid_Final.dta and only
  # rescales wheat aid & US production; the weather x FAdum variables are the
  # ones stored in the .dta (not regenerated as in the main cleaning block).
  d <- raw %>%
    group_by(obs) %>%
    mutate(l_intra_state       = tlag(intra_state, year),
           l_any_war           = tlag(any_war, year),
           wheat_aid           = wheat_aid / 1000,
           US_wheat_production = US_wheat_production / 1000,
           instrument          = tlag(US_wheat_production, year, 1) * fadum_avg) %>%
    ungroup() %>%
    filter(between(year, 1971, 2006)) %>%
    add_US_controls() %>%
    arrange(risocode, year) %>%
    mark_in_sample()

  # Col 1: onset, dropping years following a conflict year
  dd <- d %>% filter(!l_intra_state %in% 1)
  m <- est(dd, "intra_state_onset", baseline_controls, "wheat_aid", "instrument", subset = dd$in_sample)
  add_col("T7_onset_dur", m, "wheat_aid", title = "(1) onset, post-conflict yrs dropped", extra = list(`KP F-Stat` = kpF(m)))
  ssum(dd, "intra_state_onset", esample(m, dd), label = "Table 7 col 1 sample")

  # Col 2: onset, all years
  m <- est(d, "intra_state_onset", baseline_controls, "wheat_aid", "instrument", subset = d$in_sample)
  add_col("T7_onset_dur", m, "wheat_aid", title = "(2) onset", extra = list(`KP F-Stat` = kpF(m)))
  ssum(d, "intra_state_onset", esample(m, d), label = "Table 7 col 2 sample")

  # Cols 3-8: duration models, control-function IV with logit; marginal effects at means
  dur_controls <- c("real_usmilaid_avg", "real_us_nonfoodaid_ecaid_avg", "recipient_pc_cereals_prod_avg",
                    "cereal_pc_import_quantity_avg", "ln_rgdpch_avg")
  cf <- function(dd, y, dur, fs_ctrl, lg_ctrl, title) {
    dd <- dd %>% mutate("{dur}2" := .data[[dur]]^2, "{dur}3" := .data[[dur]]^3)
    durs <- paste0(dur, c("", "2", "3"))
    fs <- est(dd, "wheat_aid", c("instrument", durs, fs_ctrl), fe = NULL, subset = !is.na(dd[[y]]))
    w <- wald(fs, keep = "^instrument$", print = FALSE)
    cat(sprintf("\n%s\n  first stage: test instrument  F = %.3f, p = %.4f, N = %d\n", title, w$stat, w$p, nobs(fs)))
    dd <- dd %>% mutate(aid_hat = replace(rep(NA_real_, n()), obs(fs), resid(fs)))   # predict, resid
    r <- logit_me_atmeans(dd, y, c("wheat_aid", "aid_hat", durs, lg_ctrl), "wheat_aid")
    add_col("T7_onset_dur", b = c(wheat_aid = r$me), se = c(wheat_aid = r$se), n = r$n, title = title)
    invisible(list(dd = dd, r = r))
  }
  reg_fe <- "factor(wb_region)"

  peace    <- d %>% filter(!l_intra_state %in% 1)     # at risk of onset: not at war last year
  peace_nm <- peace %>% filter(if_all(all_of(dur_controls), ~ !is.na(.x)))
  cf(peace_nm, "intra_state_onset", "peace_dur", NULL, NULL, "(3) onset logit-CF, duration only [dy/dx]")
  cf(peace, "intra_state_onset", "peace_dur", dur_controls, dur_controls, "(4) onset logit-CF, + country chars [dy/dx]")
  cf(peace, "intra_state_onset", "peace_dur", c(dur_controls, reg_fe), c(dur_controls, reg_fe),
     "(5) onset logit-CF, + region FE [dy/dx]")

  war    <- d %>% filter(!l_intra_state %in% 0)       # at risk of offset: at war last year
  war_nm <- war %>% filter(if_all(all_of(dur_controls), ~ !is.na(.x)))
  cf(war_nm, "intra_state_offset", "intra_state_dur", NULL, NULL, "(6) offset logit-CF, duration only [dy/dx]")
  cf(war, "intra_state_offset", "intra_state_dur", dur_controls, dur_controls, "(7) offset logit-CF, + country chars [dy/dx]")
  # NOTE (original code): column 8's first stage uses the undefined local
  # `controls' (expands to nothing), so it omits dur_controls. Reproduced as is.
  cf(war, "intra_state_offset", "intra_state_dur", reg_fe, c(dur_controls, reg_fe),
     "(8) offset logit-CF, + region FE [dy/dx]")
  write_tab("T7_onset_dur")
}

################################################################################
## TABLE 8: Size of conflict
################################################################################
if (run(8)) {
  # 1 = conflict of the given size, 0 = no conflict or conflict of the other size
  size_var <- function(base, intensity, small) {
    case_when(base %in% 0                     ~ 0,
              base %in% 1 & intensity %in% 1 ~ as.numeric(small),
              base %in% 1 & intensity %in% 2 ~ as.numeric(!small),
              .default = NA_real_)
  }
  d <- insample0 %>%
    mark_in_sample(y = "any_war") %>%
    mutate(small_any_war         = size_var(any_war,     intensity, TRUE),
           small_civil_war       = size_var(intra_state, intensity, TRUE),
           small_inter_state_war = size_var(inter_state, intensity, TRUE),
           big_any_war           = size_var(any_war,     intensity, FALSE),
           big_civil_war         = size_var(intra_state, intensity, FALSE),
           big_inter_state_war   = size_var(inter_state, intensity, FALSE))

  # NOTE (original code): columns 2 and 4 restrict on the year window rather than in_sample.
  cols <- tribble(
    ~y,                      ~smp, ~title,
    "small_any_war",         "in", "Small any war",
    "small_civil_war",       "yr", "Small intra state",
    "small_inter_state_war", "in", "Small inter state",
    "big_any_war",           "yr", "Big any war",
    "big_civil_war",         "in", "Big intra state",
    "big_inter_state_war",   "in", "Big inter state")
  for (i in seq_len(nrow(cols))) {
    m <- est(d, cols$y[i], baseline_controls, "wheat_aid", "instrument",
             subset = if (cols$smp[i] == "in") d$in_sample else in_window(d))
    add_col("T8_Size_estimates", m, "wheat_aid", title = cols$title[i], extra = list(`KP F-Stat` = kpF(m)))
  }
  write_tab("T8_Size_estimates")
  ssum(d, cols$y, d$in_sample, label = "Table 8 means")
}

################################################################################
## TABLE 9: Aid crowd-out
################################################################################
if (run(9)) {
  yv <- c("world_wheat_aid", "world_cereals_aid", "non_US_wheat_aid", "non_US_cereals_aid", "real_usmilaid",
          "real_us_nonfoodaid_ecaid", "non_us_oda_net", "non_us_oda_net2")
  d <- insample0 %>%
    mark_in_sample() %>%
    mutate(across(all_of(yv), ~ if_else(is.na(.x) & in_sample, 0, .x)))   # fill missing with 0
  for (v in yv) {
    m <- est(d, v, baseline_controls, "wheat_aid", "instrument", subset = d$in_sample)
    add_col("T9_aid_crowdout", m, "wheat_aid", title = v, extra = list(`KP F-Stat` = kpF(m)))
  }
  write_tab("T9_aid_crowdout")
  ssum(d, c("wheat_aid", yv), d$in_sample, label = "Table 9 means")
}

################################################################################
## TABLE 10: Domestic production & prices
################################################################################
if (run(10)) {
  d <- insample0
  t10 <- function(dd, y, title) {
    m <- est(dd, y, baseline_controls, "wheat_aid", "instrument", subset = in_window(dd))
    add_col("T10_Prices_and_production", m, "wheat_aid", title = title, extra = list(`KP F-Stat` = kpF(m)))
    ssum(dd, y, esample(m, dd), label = title)
  }
  t10(d, "recipient_wheat_prod", "wheat production")
  t10(d, "recipient_cereals_prod", "cereal production")
  ssum(d, "wheat_price_xrat_US_curr", detail = TRUE, label = "wheat price (before winsorizing)")
  # winsorize at 1000
  dd <- d %>% mutate(wheat_price_xrat_US_curr = if_else(lg(wheat_price_xrat_US_curr > 1000), 1000,
                                                        wheat_price_xrat_US_curr))
  t10(dd, "wheat_price_xrat_US_curr", "wheat price")
  dd <- d %>% mutate(ln_wheat_price_xrat_US_curr = stata_ln(wheat_price_xrat_US_curr))
  t10(dd, "ln_wheat_price_xrat_US_curr", "ln wheat price")
  write_tab("T10_Prices_and_production")
}

################################################################################
## TABLE 11: Heterogeneity by past conflict
################################################################################
if (run(11)) {
  # Needs pre-1971 years to construct lagged conflict, so start from FAid_Final.dta
  d <- raw %>%
    mutate(across(c(wheat_aid, US_wheat_production, recipient_wheat_prod, recipient_cereals_prod,
                    real_usmilaid, real_us_nonfoodaid_ecaid), ~ .x / 1000)) %>%
    mutate(across(all_of(wvars), ~ .x * fadum_avg, .names = "{.col}_faavg")) %>%
    group_by(obs) %>%
    mutate(instrument  = tlag(US_wheat_production, year, 1) * fadum_avg,
           instrument2 = tlag(US_wheat_production, year, 1)) %>%
    ungroup() %>%
    add_US_controls()   # i.year*x controls == x_y2..x_y36 (+ country FE)
  baseline_controls3 <- baseline_controls

  past_conflict <- function(d, K) {
    d %>%
      group_by(obs) %>%
      mutate(xx = past_max(intra_state, year, K)) %>%
      ungroup() %>%
      mutate(xx = if_else(between(year, 1971, 2006), xx, NA_real_),
             Pastconflict = 1 - xx,                 # = 1 if NO conflict in the past K years
             wheat_aid_x_Pastconflict         = wheat_aid * Pastconflict,
             l_US_wheat_production_faavg_int1 = instrument * Pastconflict,
             x1 = fadum_avg * Pastconflict,
             x2 = instrument2 * Pastconflict)
  }
  het_endo <- c("wheat_aid", "wheat_aid_x_Pastconflict")
  het_inst <- c("instrument", "l_US_wheat_production_faavg_int1", "x2")
  het_x    <- c("x1", "Pastconflict", baseline_controls3)

  # Baseline regression on the smaller (20-year) sample
  d20 <- past_conflict(d, 20)
  d20 <- d20 %>% mutate(in_sample = esample(est(d20, "intra_state", het_x, het_endo, het_inst,
                                                subset = in_window(d20)), d20))
  m <- est(d20, "intra_state", baseline_controls3, "wheat_aid", "instrument", subset = d20$in_sample)
  add_col("T11_hetero_past_conflict", m, "wheat_aid", title = "baseline (20yr sample)")
  cat("\nTable 11 baseline: "); ar_ci(m, d20, "intra_state", "wheat_aid", "instrument", baseline_controls3)

  for (K in c(20, 15, 10, 5)) {
    dk <- past_conflict(d, K)
    m <- est(dk, "intra_state", het_x, het_endo, het_inst, subset = in_window(dk))
    lc <- lincom(m, het_endo)
    add_col("T11_hetero_past_conflict", m, het_endo, title = paste0(K, "yr conflict"),
            extra = list(Joint_coeff = lc[["estimate"]], Joint_se = lc[["se"]]))
  }
  write_tab("T11_hetero_past_conflict")
}

################################################################################
## TABLE 12: Heterogeneity by country characteristics
################################################################################
# Interact wheat aid and the instruments with group indicator 'grp' and estimate
het_group <- function(d, tab, grp, k, title) {
  ex <- paste0("wheat_aid_x_", grp)
  d <- d %>% mutate("{ex}" := wheat_aid * .data[[grp]],
                    "l_US_wheat_production_faavg_int{k}" := instrument * .data[[grp]],
                    "x{k}" := instrument2 * .data[[grp]])
  m <- est(d, "intra_state", baseline_controls, c("wheat_aid", ex),
           c("instrument", paste0("l_US_wheat_production_faavg_int", k), paste0("x", k)), subset = in_window(d))
  lc <- lincom(m, c("wheat_aid", ex))
  add_col(tab, m, c("wheat_aid", ex), title = title,
          extra = list(Joint_coeff = lc[["estimate"]], Joint_se = lc[["se"]]))
  d
}

if (run(12)) {
  d <- insample0
  add_col("T12_hetero", est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = in_window(d)),
          "wheat_aid", title = "Baseline")

  d <- d %>%
    group_by(risocode) %>%
    mutate(rgdpch_avg             = cond_mean(rgdpch, between(year, 1971, 2006)),
           resource_share_GDP_avg = cond_mean(resource_share_GDP, between(year, 1971, 2006)),
           polity2_avg            = cond_mean(polity2_from_P4, between(year, 1971, 2006)),
           polrqnew_avg           = cond_mean(polrqnew, between(year, 1971, 2006))) %>%
    ungroup()

  # High average income
  ssum(d, "rgdpch_avg", d$year == 2000, detail = TRUE, label = "rgdpch_avg (year 2000)")
  d <- d %>% mutate(HighIncome = case_when(rgdpch_avg <  3801.282 ~ 0,
                                           rgdpch_avg >= 3801.282 ~ 1))
  d <- het_group(d, "T12_hetero", "HighIncome", 1, "High income")

  # High resource dependence
  ssum(d, "resource_share_GDP_avg", d$year == 2000, detail = TRUE, label = "resource_share_GDP_avg (year 2000)")
  d <- d %>% mutate(HighResource = case_when(resource_share_GDP_avg <  4.953968 ~ 0,
                                             resource_share_GDP_avg >= 4.953968 ~ 1))
  d <- het_group(d, "T12_hetero", "HighResource", 2, "High resource")

  # High Polity2
  ssum(d, "polity2_avg", d$year == 2000, detail = TRUE, label = "polity2_avg (year 2000)")
  d <- d %>% mutate(HighPolity = case_when(polity2_avg <= -1.833333 ~ 0,
                                           polity2_avg >  -1.833333 ~ 1))
  d <- het_group(d, "T12_hetero", "HighPolity", 3, "High polity")

  # EPR ethnic polarization
  ssum(d, "polrqnew_avg", d$year == 2000, detail = TRUE, label = "polrqnew_avg (year 2000)")
  d <- d %>% mutate(LowEPOL = case_when(polrqnew_avg >  .7364611 ~ 0,
                                        polrqnew_avg <= .7364611 ~ 1))
  d <- het_group(d, "T12_hetero", "LowEPOL", 4, "Low EPOL")

  # Low ethnic fractionalization (Alesina)
  ssum(d, "alesina_ethnic", d$year == 2000, detail = TRUE, label = "alesina_ethnic (year 2000)")
  d <- d %>% mutate(LowEthnic = case_when(alesina_ethnic <  .5416 ~ 1,
                                          alesina_ethnic >= .5416 ~ 0))
  d <- het_group(d, "T12_hetero", "LowEthnic", 5, "Low ethnic")

  # Both ethnic interactions together.
  # NOTE (original code): the Stata ranges  int4-int5  and  x4-x5  expand by
  # dataset column order and pull in x4, LowEthnic, wheat_aid_x_LowEthnic as
  # instruments. ivreg2 drops the duplicates/endogenous variable, and
  # LowEthnic is time-invariant (absorbed by country FE), so the effective
  # excluded instruments are exactly those below.
  endo <- c("wheat_aid", "wheat_aid_x_LowEPOL", "wheat_aid_x_LowEthnic")
  m <- est(d, "intra_state", baseline_controls, endo,
           c("instrument", "l_US_wheat_production_faavg_int4", "x4", "l_US_wheat_production_faavg_int5", "x5"),
           subset = in_window(d))
  lc <- lincom(m, endo)
  add_col("T12_hetero", m, endo, title = "Ethnic both",
          extra = list(Joint_coeff = lc[["estimate"]], Joint_se = lc[["se"]]))
  write_tab("T12_hetero")
}

################################################################################
## TABLE 13: Heterogeneity -- understanding channels
################################################################################
if (run(13)) {
  d <- insample0
  add_col("T13_hetero_channels", est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = in_window(d)),
          "wheat_aid", title = "Baseline")

  d <- d %>%
    mutate(pc_cereal_prod = recipient_cereals_prod / total_population) %>%
    group_by(risocode) %>%
    mutate(pc_cereal_prod_avg   = cond_mean(pc_cereal_prod, between(year, 1971, 2006)),
           roads_per_capita_avg = cond_mean(roads_per_capita, between(year, 1971, 2006)),
           s2unUSA_avg          = cond_mean(s2unUSA, between(year, 1971, 2006))) %>%
    ungroup()

  # Low per-capita cereal production countries
  # NOTE (original code): Stata treats missing as +infinity, so
  # "replace LowCereals=0 if x>.1371454" also sets LowCereals=0 when x is missing.
  ssum(d, "recipient_pc_cereals_prod_avg", d$year == 2000, detail = TRUE, label = "recipient_pc_cereals_prod_avg (2000)")
  d <- d %>% mutate(LowCereals = case_when(recipient_pc_cereals_prod_avg <= .1371454 ~ 1,
                                           .default = 0))
  d <- het_group(d, "T13_hetero_channels", "LowCereals", 1, "Low cereals")

  # Years of below-mean per-capita cereal production
  ssum(d, "pc_cereal_prod_avg", d$year == 2000, detail = TRUE, label = "pc_cereal_prod_avg (2000)")
  d <- d %>% mutate(Below_mean_prod = case_when(pc_cereal_prod >= pc_cereal_prod_avg ~ 0,
                                                pc_cereal_prod <  pc_cereal_prod_avg ~ 1))
  d <- het_group(d, "T13_hetero_channels", "Below_mean_prod", 2, "Below-mean production yrs")

  # High road density
  ssum(d, "roads_per_capita_avg", d$year == 2000, detail = TRUE, label = "roads_per_capita_avg (2000)")
  d <- d %>% mutate(Road = case_when(roads_per_capita_avg >  .003408 ~ 1,
                                     roads_per_capita_avg <= .003408 ~ 0))
  d <- het_group(d, "T13_hetero_channels", "Road", 3, "High roads")

  # Cold War -- NOTE (original code): here the 3rd instrument is fadum_avg x CW, not instrument2 x CW
  d <- d %>% mutate(CW = if_else(year > 1947 & year < 1991, 1, 0),
                    wheat_aid_x_CW = wheat_aid * CW,
                    l_US_wheat_production_faavg_int4 = instrument * CW,
                    x4 = fadum_avg * CW)
  m <- est(d, "intra_state", baseline_controls, c("wheat_aid", "wheat_aid_x_CW"),
           c("instrument", "l_US_wheat_production_faavg_int4", "x4"), subset = in_window(d))
  lc <- lincom(m, c("wheat_aid", "wheat_aid_x_CW"))
  add_col("T13_hetero_channels", m, c("wheat_aid", "wheat_aid_x_CW"), title = "Cold War",
          extra = list(Joint_coeff = lc[["estimate"]], Joint_se = lc[["se"]]))

  # UN voting alignment with the USA
  ssum(d, "s2unUSA_avg", d$year == 2000, detail = TRUE, label = "s2unUSA_avg (2000)")
  d <- d %>% mutate(Align = case_when(s2unUSA_avg >  .5672459 ~ 1,
                                      s2unUSA_avg <= .5672459 ~ 0))
  d <- het_group(d, "T13_hetero_channels", "Align", 5, "Aligned with US")
  write_tab("T13_hetero_channels")
}

if (write_log) sink()

