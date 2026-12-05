################################################################################
# FoodAidReg.R
#
# R translation of FoodAidReg.do -- replication code for
#   Nunn, N. and N. Qian (2014). "US Food Aid and Civil Conflict."
#   American Economic Review 104(6): 1630-1666.
#
# Packages: haven, fixest, sandwich   (install.packages(c("haven","fixest","sandwich")))
#
# Translation notes
#   * Stata's  xi: ... i.risocode i.year*i.wb_region  is estimated with fixest
#     fixed effects  risocode + year^wb_region  (identical column space).
#     Table 3's  i.wb_region*year  (region-specific linear trends) becomes
#     country FE + i(wb_region, year).
#   * Standard errors are clustered by risocode. Finite-sample corrections are
#     set to mimic Stata:  -reg, cluster()-  and  -ivreg2, cluster()-  (no
#     -small-) -- see SSC_REG / SSC_IV2 below.
#   * outreg2 .xls files are replaced by .csv files written to R_output/.
#     The original Stata outputs (.xls/.txt/.dta/.log) are NOT overwritten.
#   * e(rkf) (Kleibergen-Paap rk Wald F) is reported for the just-identified
#     specifications where the original exports it; in that case it equals the
#     cluster-robust first-stage Wald F.
#   * -rivtest, ci level(90)- (Anderson-Rubin weak-IV-robust CI) is implemented
#     analytically in ar_ci().
#   * -logit ... ; margins, dydx() atmeans- is implemented with glm() + a
#     delta-method SE (logit_me_atmeans()).
#   * Quirks of the original code are reproduced faithfully and flagged with
#     "NOTE (original code)" comments.
#   * Unused objects in the .do file (cont*_y* and cdum* dummies) are skipped.
#
# Verification against the original Stata output (.txt tables & FoodAidReg.log)
#   Exact match (coefficients, SEs, N, R2, KP F): Tables 2, 4, 5, 7 (incl. the
#   logit marginal effects), 8, 9, 10, 13, and Table 3 Panels A, B, D.
#   Known differences, all traced to numerical problems in Stata's ivreg2 on
#   ill-conditioned specifications (several hundred dummies alongside
#   time-series controls), not to the translation:
#   - Table 3 Panel C (cols 2-5, 7): Stata's IV estimate is not equal to its own
#     reduced form / first stage ratio (e.g. col 2: 0.00254/0.000670 = 0.00379,
#     but Stata reports 0.00405). The R estimate satisfies the identity.
#   - Table 6 col 4: same sample (TSS identical), same first stage (KP F = 1.804)
#     and same Anderson-Rubin statistic as Stata, but ivreg2 reports 0.00284
#     while an exact QR-based 2SLS gives 0.00203 (as does this script).
#   - Table 12 col 7: ivreg2 drops 24 country dummies as collinear, but only 19
#     are redundant (18 countries not in the sample + LowEthnic), so Stata's
#     column omits about 5 country fixed effects.
#   - Table 11 and Table 6 cols 2-3: differences in the 3rd-4th significant
#     digit (Stata stores generated variables as 4-byte floats).
################################################################################

suppressPackageStartupMessages({
  library(haven)
  library(fixest)
  library(sandwich)
})

## ---- Paths & options --------------------------------------------------------
data_dir <- "~/Documents/ECON565-Project/replication-data/Replication-Files"
out_dir  <- file.path(data_dir, "R_output")
dir.create(out_dir, showWarnings = FALSE)

tables_to_run <- 1:13          # e.g. c(2, 6) to run only Tables 2 and 6
write_log     <- TRUE          # mirror console output to R_output/FoodAidReg_R.log

if (write_log) sink(file.path(out_dir, "FoodAidReg_R.log"), split = TRUE)
run <- function(t) t %in% tables_to_run

## Small-sample corrections (to match Stata)
SSC_REG <- ssc(adj = TRUE,  fixef.K = "full", cluster.adj = TRUE)  # reg, cluster()
SSC_IV2 <- ssc(adj = FALSE, fixef.K = "full", cluster.adj = FALSE) # ivreg2, cluster() w/o small

FE_MAIN <- "risocode + year^wb_region"   # i.risocode i.year*i.wb_region
FE_T3   <- "risocode"                      # i.risocode ...
TREND   <- "i(wb_region, year)"            # ... i.wb_region*year (region-specific linear trends,
                                           # entered as regressors: more accurate than slope FEs)

################################################################################
## Helper functions
################################################################################

# Stata's ln(): missing for x <= 0 (R would give -Inf / NaN)
stata_ln <- function(x) ifelse(!is.na(x) & x > 0, log(x), NA_real_)

# Time-series lag (k > 0) / lead (k < 0) within panel id 'obs', like L.x / F.x
tlag <- function(d, var, k = 1) {
  d[[var]][match(paste(d$obs, d$year - k), paste(d$obs, d$year))]
}

# bysort risocode: egen v = mean(x) if cond
grp_mean <- function(x, g, cond) {
  out <- rep(NA_real_, length(x))
  idx <- which(cond)
  m <- tapply(x[idx], g[idx], function(v) if (all(is.na(v))) NA_real_ else mean(v, na.rm = TRUE))
  out[idx] <- m[as.character(g[idx])]
  out
}

# NA-safe logical (Stata treats a missing condition as false)
lg <- function(x) !is.na(x) & x

# Stata -summarize- (optionally with -detail- percentiles)
ssum <- function(d, vars, cond = TRUE, detail = FALSE, label = NULL) {
  cond <- lg(rep_len(cond, nrow(d)))
  res <- t(sapply(vars, function(v) {
    x <- d[[v]][cond]; x <- x[!is.na(x)]
    r <- c(Obs = length(x), Mean = mean(x), Std.Dev = sd(x), Min = min(x), Max = max(x))
    if (detail) r <- c(r, setNames(quantile(x, c(.01, .05, .10, .25, .5, .75, .90, .95, .99), type = 2),
                                   c("p1", "p5", "p10", "p25", "p50", "p75", "p90", "p95", "p99")))
    r
  }))
  if (!is.null(label)) cat("\n--", label, "--\n")
  print(signif(res, 6))
  invisible(res)
}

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
  # vcov_fix = FALSE: report the raw cluster-robust VCOV like Stata, without
  # forcing it to be positive definite (it is rank-deficient when #params > #clusters)
  summary(m, cluster = vc, ssc = if (type == "reg") SSC_REG else SSC_IV2, vcov_fix = FALSE)
}

# Row indicator for e(sample)
esample <- function(m, d) { s <- rep(FALSE, nrow(d)); s[obs(m)] <- TRUE; s }

# Coefficient name in a fixest model (IV endogenous vars are prefixed "fit_")
cn <- function(m, v) ifelse(paste0("fit_", v) %in% names(coef(m)), paste0("fit_", v), v)

# Kleibergen-Paap rk Wald F (single endogenous regressor, single instrument).
# With one endogenous variable and one instrument it is the cluster-robust
# first-stage Wald statistic, which ivreg2 scales by (N-L)/N * (G-1)/G, where L
# is the rank of the instrument matrix excluding the constant. Redundant FE
# levels (fixest "references") are not counted. Verified against the Stata log.
kpF <- function(m) {
  refs <- suppressMessages(attr(fixef(m), "references"))
  L <- sum(!is.na(coef(m))) + sum(m$fixef_sizes) - sum(refs) - 1
  N <- nobs(m); G <- m$fixef_sizes[["risocode"]]
  unname(fitstat(m, "ivwald1")[[1]]$stat) * (N - L) / N * (G - 1) / G
}

# R-squared as reported by Stata (for IV: centered R2 of the structural residuals)
stata_r2 <- function(m) {
  if (isTRUE(m$is_iv)) { r <- resid(m); y <- drop(model.matrix(m, type = "lhs")); 1 - sum(r^2) / sum((y - mean(y))^2) }
  else unname(r2(m, "r2"))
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
  s <- obs(m); y <- as.character(formula(m, "lhs")[[2]])
  unname(coef(m)[cn(m, v)] * sd(d[[v]][s]) / sd(d[[y]][s]))
}

# -rivtest, ci level(90)-: Anderson-Rubin test & CI for one endogenous regressor
# and one instrument, cluster-robust. Controls and FE are partialled out (FWL).
# The confidence set is solved analytically; Stata's rivtest searches a finite
# grid, so where the true set is unbounded Stata reports the grid endpoints.
ar_ci <- function(m, d, y, endo, inst, x = NULL, fe = FE_MAIN, level = 0.90) {
  dd  <- d[obs(m), ]
  rhs <- if (length(x)) paste(x, collapse = " + ") else "1"
  res <- sapply(c(y, endo, inst), function(v)
    resid(feols(as.formula(paste(v, "~", rhs, "|", fe)), data = dd, fixef.rm = "none",
                 fixef.tol = 1e-10, notes = FALSE, warn = FALSE)))
  yt <- res[, 1]; xt <- res[, 2]; zt <- res[, 3]; szz <- sum(zt^2)
  py <- sum(zt * yt) / szz; px <- sum(zt * xt) / szz
  sy <- tapply(zt * (yt - py * zt), dd$risocode, sum) / szz
  sx <- tapply(zt * (xt - px * zt), dd$risocode, sum) / szz
  a <- 1   # rivtest applies no G/(G-1) correction (verified against the Stata log)
  Vyy <- a * sum(sy^2); Vxx <- a * sum(sx^2); Vyx <- a * sum(sy * sx)
  cc <- qchisq(level, 1)
  A <- px^2 - cc * Vxx; B <- -2 * (py * px - cc * Vyx); C <- py^2 - cc * Vyy
  disc <- B^2 - 4 * A * C
  if (disc < 0) {
    ci <- if (A > 0) "empty set" else "(-inf, +inf)"
  } else {
    r <- sort((-B + c(-1, 1) * sqrt(disc)) / (2 * A))
    ci <- if (A > 0) sprintf("[%.6f, %.6f]", r[1], r[2])
          else sprintf("(-inf, %.6f] U [%.6f, +inf)", r[1], r[2])
  }
  ar0 <- py^2 / Vyy
  cat(sprintf("Anderson-Rubin: chi2(1) = %.3f, p = %.4f;  %d%% AR conf. set for %s: %s\n",
              ar0, pchisq(ar0, 1, lower.tail = FALSE), round(100 * level), endo, ci))
  invisible(list(stat = ar0, ci = ci))
}

# -logit ..., cluster(risocode); margins, dydx(v) atmeans-
logit_me_atmeans <- function(d, y, x, v) {
  vars <- unique(c(y, setdiff(x, "factor(wb_region)"), "risocode", if ("factor(wb_region)" %in% x) "wb_region"))
  dd <- d[complete.cases(d[, vars]), ]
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
.tabs <- list()
add_col <- function(tab, m = NULL, keep = NULL, title = NULL, b = NULL, se = NULL,
                    n = NULL, r2 = NULL, extra = NULL, show_r2 = TRUE) {
  if (!is.null(m)) {
    nm <- sapply(keep, function(v) cn(m, v))
    b  <- setNames(coef(m)[nm], keep); se <- setNames(se(m)[nm], keep)
    n  <- nobs(m); if (show_r2) r2 <- stata_r2(m)
  }
  v <- c()
  for (k in names(b)) v[c(k, paste0("  se(", k, ")"))] <- c(b[[k]], se[[k]])
  v["Observations"] <- n
  if (!is.null(r2)) v["R-squared"] <- r2
  if (length(extra)) v[names(extra)] <- unlist(extra)
  i <- length(.tabs[[tab]]) + 1
  .tabs[[tab]][[i]] <<- list(title = if (is.null(title)) sprintf("(%d)", i) else title, v = v)
}
write_tab <- function(tab) {
  cols  <- .tabs[[tab]]
  rows  <- unique(unlist(lapply(cols, function(c) names(c$v))))
  stats <- c("Observations", "R-squared")
  rows  <- c(setdiff(rows, c(stats, grep("^(KP|Joint|beta)", rows, value = TRUE))),
             intersect(stats, rows), grep("^(KP|Joint)", rows, value = TRUE))
  out <- sapply(cols, function(c) { x <- c$v[rows]; names(x) <- rows; x })
  out <- matrix(out, nrow = length(rows), dimnames = list(rows, sapply(cols, `[[`, "title")))
  fmt <- ifelse(is.na(out), "", formatC(signif(out, 8), format = "fg", digits = 8))
  fmt["Observations", ] <- ifelse(is.na(out["Observations", ]), "", format(out["Observations", ]))
  write.csv(fmt, file.path(out_dir, paste0(tab, ".csv")))
  cat("\n=====", tab, "=====\n"); print(noquote(fmt))
  .tabs[[tab]] <<- NULL
}

################################################################################
## Basic coding & cleaning (-> in-sample data set)
################################################################################
raw <- as.data.frame(zap_labels(read_dta(file.path(data_dir, "FAid_Final.dta"))))

months <- c("jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec")
wvars  <- c(paste0("all_Precip_", months), paste0("all_Temp_", months))
crops  <- c("Oranges", "Grapes", "Lettuce", "Cotton_lint", "Onions_dry", "Grapefruit",
            "Cabbages", "Watermelons", "Carrots_turnips", "Peaches_nectarines")
yr <- function(p) paste0(p, "_y", 2:36)

# x_y2..x_y36: time-invariant country characteristic x interacted with year dummies
add_year_ints <- function(d, years = 1971:2006) {
  specs <- c(gdp = "ln_rgdpch_avg", usmil = "real_usmilaid_avg", usec = "real_us_nonfoodaid_ecaid_avg",
             rcereal = "recipient_pc_cereals_prod_avg", rimport = "cereal_pc_import_quantity_avg")
  for (p in names(specs)) for (k in 2:length(years))
    d[[paste0(p, "_y", k)]] <- d[[specs[[p]]]] * (d$year == years[k])
  d
}
add_US_controls <- function(d) {
  d$USA_ln_income <- stata_ln(d$USA_rgdpch)
  d$ln_rgdpch_avg <- grp_mean(d$ln_rgdpch, d$risocode, d$year >= 1971 & d$year <= 2006)
  d <- add_year_ints(d)
  d$oil_fadum_avg           <- d$oil_price_2011_USD * d$fadum_avg
  d$US_income_fadum_avg     <- d$USA_ln_income * d$fadum_avg
  d$US_democ_pres_fadum_avg <- d$US_president_democ * d$fadum_avg
  d
}

US_controls            <- c("oil_fadum_avg", "US_income_fadum_avg", "US_democ_pres_fadum_avg")
weather_controls       <- c(wvars, paste0(wvars, "_faavg"))
country_chars_controls <- c(yr("gdp"), yr("usmil"), yr("usec"))
cereals_controls       <- c(yr("rcereal"), yr("rimport"))
baseline_controls      <- c(US_controls, country_chars_controls, cereals_controls, weather_controls)

d <- raw
# Convert to thousands of tonnes - coefficients are easier to read
for (v in c("wheat_aid", "US_wheat_production", "recipient_wheat_prod", "recipient_cereals_prod",
            "real_usmilaid", "real_us_nonfoodaid_ecaid", "non_us_oda_net", "non_us_oda_net2",
            "world_wheat_aid", "world_cereals_aid", "non_US_wheat_aid", "non_US_cereals_aid"))
  d[[v]] <- d[[v]] / 1000

# LDVs
d$l_any_war             <- tlag(d, "any_war")
d$l_inter_state         <- tlag(d, "inter_state")
d$l_intra_state         <- tlag(d, "intra_state")
d$l_US_wheat_production <- tlag(d, "US_wheat_production")
# Lags and leads of wheat aid
d$l_wheat_aid <- tlag(d, "wheat_aid", 1)
for (k in 2:5) d[[paste0("l", k, "_wheat_aid")]] <- tlag(d, "wheat_aid", k)
d$f_wheat_aid <- tlag(d, "wheat_aid", -1)
for (k in 2:5) d[[paste0("f", k, "_wheat_aid")]] <- tlag(d, "wheat_aid", -k)

for (v in wvars) d[[paste0(v, "_faavg")]] <- d[[v]] * d$fadum_avg

# Instruments
d$instrument   <- tlag(d, "US_wheat_production", 1) * d$fadum_avg  # baseline: US wheat prod (t-1) x avg food aid prob
d$instrument2  <- tlag(d, "US_wheat_production", 1)                # uninteracted: US wheat prod (t-1)
d$l_instrument <- tlag(d, "US_wheat_production", 2) * d$fadum_avg
for (k in 2:5) d[[paste0("l", k, "_instrument")]] <- tlag(d, "US_wheat_production", k + 1) * d$fadum_avg
d$f_instrument <- d$US_wheat_production * d$fadum_avg
for (k in 2:5) d[[paste0("f", k, "_instrument")]] <- tlag(d, "US_wheat_production", -(k - 1)) * d$fadum_avg
d$instrument3  <- stata_ln(tlag(d, "US_wheat_production", 1)) * d$fadum_avg  # log version

# Lagged US production of placebo crops
for (x in crops) d[[paste0("l_USprod_", x)]] <- tlag(d, paste0("USprod_", x))

# Sample period
d <- d[d$year >= 1971 & d$year <= 2006, ]
d <- add_US_controls(d)
d <- d[order(d$risocode, d$year), ]
rownames(d) <- NULL
insample0 <- d          # == "in_sample.dta" (kept in memory; original .dta not overwritten)

window <- function(d) d$year >= 1971 & d$year <= 2006

################################################################################
## TABLE 1: Summary statistics
################################################################################
if (run(1)) {
  d <- insample0
  m <- est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = window(d))
  d$in_sample <- esample(m, d)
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
  d <- insample0
  d$in_sample <- esample(est(d, "intra_state", baseline_controls, "wheat_aid", "instrument",
                             subset = window(d)), d)
  # Panel A: OLS
  for (s in specs_T2) add_col("T2_PanelA_ols", est(d, s$y, c("wheat_aid", s$c), subset = d$in_sample), "wheat_aid")
  write_tab("T2_PanelA_ols")
  # Panel B: reduced form (outcomes x 1000)
  d1 <- d; for (v in c("any_war", "intra_state", "inter_state")) d1[[v]] <- d1[[v]] * 1000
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
  d <- insample0
  d$x1 <- d$year * d$real_usmilaid_avg
  d$x2 <- d$year * d$real_us_nonfoodaid_ecaid_avg
  d$x3 <- d$year * d$ln_rgdpch_avg
  d$x4 <- d$year * d$recipient_pc_cereals_prod_avg
  d$x5 <- d$year * d$cereal_pc_import_quantity_avg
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

  d$in_sample <- esample(est(d, "any_war", c(TREND, all2), "wheat_aid", "instrument2", fe = FE_T3,
                             subset = window(d)), d)

  for (s in specs) add_col("T3_uninteracted_PanelA_ols",
                           est(d, s$y, c("wheat_aid", s$c), fe = FE_T3, subset = d$in_sample), "wheat_aid")
  write_tab("T3_uninteracted_PanelA_ols")

  d1 <- d; for (v in c("any_war", "intra_state", "inter_state")) d1[[v]] <- d1[[v]] * 1000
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
  d <- insample0
  d$in_sample <- esample(est(d, "intra_state", c("l_intra_state", baseline_controls), "wheat_aid",
                             "instrument", subset = window(d)), d)
  ldv <- c(rep("l_any_war", 5), "l_intra_state", "l_inter_state")

  for (i in seq_along(specs_T2)) { s <- specs_T2[[i]]
    add_col("T4_ldv_PanelA_ols", est(d, s$y, c(ldv[i], "wheat_aid", s$c), subset = d$in_sample),
            c("wheat_aid", ldv[i])) }
  write_tab("T4_ldv_PanelA_ols")

  d1 <- d; for (v in c("any_war", "intra_state", "inter_state")) d1[[v]] <- d1[[v]] * 1000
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
  d <- insample0
  d$intra_state <- d$intra_state * 1000
  smp <- window(d) & !is.na(d$wheat_aid)

  m <- est(d, "intra_state", c("instrument", baseline_controls), subset = smp)
  add_col("T5_Falsification_rf", m, "instrument", title = "Wheat/Baseline")
  add_col("T5_Falsification_rf_betas", b = c(instrument = beta_coef(m, d, "instrument")),
          se = c(instrument = NA), n = nobs(m), title = "Wheat/Baseline")

  d$instrument_orig <- d$instrument
  for (x in crops) {
    dx <- d
    dx$instrument <- (dx[[paste0("l_USprod_", x)]] / 1000) * dx$fadum_avg  # thousands of MT, like wheat
    m <- est(dx, "intra_state", c("instrument_orig", "instrument", baseline_controls), subset = smp)
    add_col("T5_Falsification_rf", m, c("instrument_orig", "instrument"), title = x)
    add_col("T5_Falsification_rf_betas",
            b = c(instrument_orig = beta_coef(m, dx, "instrument_orig"), instrument = beta_coef(m, dx, "instrument")),
            se = c(instrument_orig = NA, instrument = NA), n = nobs(m), title = x)
  }
  write_tab("T5_Falsification_rf")
  write_tab("T5_Falsification_rf_betas")

  # Summary statistics
  d$in_sample <- esample(est(d, "intra_state", baseline_controls, "wheat_aid", "instrument",
                             subset = window(d)), d)
  ssum(d, paste0("USprod_", crops), d$in_sample, label = "TABLE 5: US production of placebo crops")
}

################################################################################
## TABLE 6: Alternative specifications
################################################################################
if (run(6)) {
  d <- insample0
  T6 <- function(m, dd, title, keep = "wheat_aid", kp = TRUE) {
    add_col("T6_alt_specs", m, keep, title = title, extra = if (kp) list(`KP F-Stat` = kpF(m)))
    add_col("T6_alt_specs_beta", b = setNames(sapply(keep, function(v) beta_coef(m, dd, v)), keep),
            se = setNames(rep(NA, length(keep)), keep), n = nobs(m), title = title)
  }

  # Col 1: baseline
  m <- est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = window(d))
  d$in_sample <- esample(m, d)
  T6(m, d, "baseline")

  # Col 2: lagged FAdum
  dd <- d; dd$l_fadum <- tlag(dd, "fadum", 1)
  dd$instrument <- dd$l_US_wheat_production * dd$l_fadum
  T6(est(dd, "intra_state", c("l_fadum", baseline_controls), "wheat_aid", "instrument", subset = dd$in_sample),
     dd, "using lagged FAdum")

  # Col 3: 2-year average of lagged FAdum (+ its square)
  dd <- d; dd$xx <- (tlag(dd, "fadum", 1) + tlag(dd, "fadum", 2)) / 2
  dd$instrument <- dd$l_US_wheat_production * dd$xx; dd$xx2 <- dd$xx^2
  T6(est(dd, "intra_state", c("xx", "xx2", baseline_controls), "wheat_aid", "instrument", subset = dd$in_sample),
     dd, "using 2-year lagged FAdum")

  # Col 4: 4-year average of lagged FAdum (+ its square)
  dd <- d; dd$xx <- (tlag(dd, "fadum", 1) + tlag(dd, "fadum", 2) + tlag(dd, "fadum", 3) + tlag(dd, "fadum", 4)) / 4
  dd$instrument <- dd$l_US_wheat_production * dd$xx; dd$xx2 <- dd$xx^2
  m <- est(dd, "intra_state", c("xx", "xx2", baseline_controls), "wheat_aid", "instrument", subset = dd$in_sample)
  cat("\nTable 6 col 4 (first stage is weak): ")
  ar_ci(m, dd, "intra_state", "wheat_aid", "instrument", c("xx", "xx2", baseline_controls))
  T6(m, dd, "using 4-year lagged FAdum")

  # Col 5: wheat aid per capita (kg/person)
  dd <- d; dd$wheat_aid <- dd$wheat_aid * 1000 * 1000 / dd$total_population
  T6(est(dd, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = dd$in_sample), dd, "normalize by pop")

  # Col 6: logs
  dd <- d; dd$wheat_aid <- stata_ln(1 + dd$wheat_aid)
  T6(est(dd, "intra_state", baseline_controls, "wheat_aid", "instrument3", subset = dd$in_sample), dd, "logs")

  # Col 7: drop former Soviet countries
  soviet <- c("RUS", "ARM", "AZE", "BLR", "EST", "GEO", "KAZ", "KGZ", "LVA", "LTU", "MDA", "TJK", "TKM", "UKR", "UZB")
  dd <- d[!d$risocode %in% soviet, ]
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
  d <- raw
  d$l_intra_state <- tlag(d, "intra_state")
  d$l_any_war     <- tlag(d, "any_war")
  d$wheat_aid           <- d$wheat_aid / 1000
  d$US_wheat_production <- d$US_wheat_production / 1000
  d$instrument <- tlag(d, "US_wheat_production", 1) * d$fadum_avg
  d <- d[window(d), ]
  d <- add_US_controls(d)
  d <- d[order(d$risocode, d$year), ]; rownames(d) <- NULL

  d$in_sample <- esample(est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = window(d)), d)

  # Col 1: onset, dropping years following a conflict year
  dd <- d[!(d$l_intra_state %in% 1), ]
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
    dd[[paste0(dur, "2")]] <- dd[[dur]]^2; dd[[paste0(dur, "3")]] <- dd[[dur]]^3
    durs <- paste0(dur, c("", "2", "3"))
    fs <- est(dd, "wheat_aid", c("instrument", durs, fs_ctrl), fe = NULL, subset = !is.na(dd[[y]]))
    w <- wald(fs, keep = "^instrument$", print = FALSE)
    cat(sprintf("\n%s\n  first stage: test instrument  F = %.3f, p = %.4f, N = %d\n", title, w$stat, w$p, nobs(fs)))
    dd$aid_hat <- NA_real_; dd$aid_hat[obs(fs)] <- resid(fs)
    r <- logit_me_atmeans(dd, y, c("wheat_aid", "aid_hat", durs, lg_ctrl), "wheat_aid")
    add_col("T7_onset_dur", b = c(wheat_aid = r$me), se = c(wheat_aid = r$se), n = r$n, title = title)
    invisible(list(dd = dd, r = r))
  }
  reg_fe <- "factor(wb_region)"

  peace <- d[!(d$l_intra_state %in% 1), ]          # at risk of onset: not at war last year
  peace_nm <- peace[complete.cases(peace[, dur_controls]), ]
  cf(peace_nm, "intra_state_onset", "peace_dur", NULL, NULL, "(3) onset logit-CF, duration only [dy/dx]")
  cf(peace, "intra_state_onset", "peace_dur", dur_controls, dur_controls, "(4) onset logit-CF, + country chars [dy/dx]")
  cf(peace, "intra_state_onset", "peace_dur", c(dur_controls, reg_fe), c(dur_controls, reg_fe),
     "(5) onset logit-CF, + region FE [dy/dx]")

  war <- d[!(d$l_intra_state %in% 0), ]            # at risk of offset: at war last year
  war_nm <- war[complete.cases(war[, dur_controls]), ]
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
  d <- insample0
  d$in_sample <- esample(est(d, "any_war", baseline_controls, "wheat_aid", "instrument", subset = window(d)), d)
  size_var <- function(base, small) {
    out <- rep(NA_real_, nrow(d))
    out[base %in% 0] <- 0
    out[base %in% 1 & d$intensity %in% 1] <- as.numeric(small)
    out[base %in% 1 & d$intensity %in% 2] <- as.numeric(!small)
    out
  }
  d$small_any_war         <- size_var(d$any_war, TRUE)
  d$small_civil_war       <- size_var(d$intra_state, TRUE)
  d$small_inter_state_war <- size_var(d$inter_state, TRUE)
  d$big_any_war           <- size_var(d$any_war, FALSE)
  d$big_civil_war         <- size_var(d$intra_state, FALSE)
  d$big_inter_state_war   <- size_var(d$inter_state, FALSE)
  # NOTE (original code): columns 2 and 4 restrict on the year window rather than in_sample.
  cols <- list(c("small_any_war", "in", "Small any war"), c("small_civil_war", "yr", "Small intra state"),
               c("small_inter_state_war", "in", "Small inter state"), c("big_any_war", "yr", "Big any war"),
               c("big_civil_war", "in", "Big intra state"), c("big_inter_state_war", "in", "Big inter state"))
  for (cc in cols) {
    m <- est(d, cc[1], baseline_controls, "wheat_aid", "instrument",
             subset = if (cc[2] == "in") d$in_sample else window(d))
    add_col("T8_Size_estimates", m, "wheat_aid", title = cc[3], extra = list(`KP F-Stat` = kpF(m)))
  }
  write_tab("T8_Size_estimates")
  ssum(d, sapply(cols, `[`, 1), d$in_sample, label = "Table 8 means")
}

################################################################################
## TABLE 9: Aid crowd-out
################################################################################
if (run(9)) {
  d <- insample0
  d$in_sample <- esample(est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = window(d)), d)
  yv <- c("world_wheat_aid", "world_cereals_aid", "non_US_wheat_aid", "non_US_cereals_aid", "real_usmilaid",
          "real_us_nonfoodaid_ecaid", "non_us_oda_net", "non_us_oda_net2")
  for (v in yv) d[[v]][is.na(d[[v]]) & d$in_sample] <- 0   # fill missing with 0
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
    m <- est(dd, y, baseline_controls, "wheat_aid", "instrument", subset = window(dd))
    add_col("T10_Prices_and_production", m, "wheat_aid", title = title, extra = list(`KP F-Stat` = kpF(m)))
    ssum(dd, y, esample(m, dd), label = title)
  }
  t10(d, "recipient_wheat_prod", "wheat production")
  t10(d, "recipient_cereals_prod", "cereal production")
  ssum(d, "wheat_price_xrat_US_curr", detail = TRUE, label = "wheat price (before winsorizing)")
  dd <- d; dd$wheat_price_xrat_US_curr[lg(dd$wheat_price_xrat_US_curr > 1000)] <- 1000   # winsorize
  t10(dd, "wheat_price_xrat_US_curr", "wheat price")
  dd <- d; dd$ln_wheat_price_xrat_US_curr <- stata_ln(dd$wheat_price_xrat_US_curr)
  t10(dd, "ln_wheat_price_xrat_US_curr", "ln wheat price")
  write_tab("T10_Prices_and_production")
}

################################################################################
## TABLE 11: Heterogeneity by past conflict
################################################################################
if (run(11)) {
  # Needs pre-1971 years to construct lagged conflict, so start from FAid_Final.dta
  d <- raw
  for (v in c("wheat_aid", "US_wheat_production", "recipient_wheat_prod", "recipient_cereals_prod",
              "real_usmilaid", "real_us_nonfoodaid_ecaid")) d[[v]] <- d[[v]] / 1000
  d$instrument  <- tlag(d, "US_wheat_production", 1) * d$fadum_avg
  d$instrument2 <- tlag(d, "US_wheat_production", 1)
  for (v in wvars) d[[paste0(v, "_faavg")]] <- d[[v]] * d$fadum_avg
  d <- add_US_controls(d)   # i.year*x controls == x_y2..x_y36 (+ country FE)
  baseline_controls3 <- baseline_controls

  past_conflict <- function(d, K) {
    L <- sapply(1:K, function(k) tlag(d, "intra_state", k))
    xx <- apply(L, 1, function(r) if (all(is.na(r))) NA_real_ else max(r, na.rm = TRUE))
    xx[!window(d)] <- NA
    d$Pastconflict <- 1 - xx           # = 1 if NO conflict in the past K years
    d$wheat_aid_x_Pastconflict <- d$wheat_aid * d$Pastconflict
    d$l_US_wheat_production_faavg_int1 <- d$instrument * d$Pastconflict
    d$x1 <- d$fadum_avg * d$Pastconflict
    d$x2 <- d$instrument2 * d$Pastconflict
    d
  }
  het_endo <- c("wheat_aid", "wheat_aid_x_Pastconflict")
  het_inst <- c("instrument", "l_US_wheat_production_faavg_int1", "x2")
  het_x    <- c("x1", "Pastconflict", baseline_controls3)

  # Baseline regression on the smaller (20-year) sample
  d20 <- past_conflict(d, 20)
  d20$in_sample <- esample(est(d20, "intra_state", het_x, het_endo, het_inst, subset = window(d20)), d20)
  m <- est(d20, "intra_state", baseline_controls3, "wheat_aid", "instrument", subset = d20$in_sample)
  add_col("T11_hetero_past_conflict", m, "wheat_aid", title = "baseline (20yr sample)")
  cat("\nTable 11 baseline: "); ar_ci(m, d20, "intra_state", "wheat_aid", "instrument", baseline_controls3)

  for (K in c(20, 15, 10, 5)) {
    dk <- past_conflict(d, K)
    m <- est(dk, "intra_state", het_x, het_endo, het_inst, subset = window(dk))
    lc <- lincom(m, het_endo)
    add_col("T11_hetero_past_conflict", m, het_endo, title = paste0(K, "yr conflict"),
            extra = list(Joint_coeff = lc[["estimate"]], Joint_se = lc[["se"]]))
  }
  write_tab("T11_hetero_past_conflict")
}

################################################################################
## TABLE 12: Heterogeneity by country characteristics
################################################################################
het_group <- function(d, tab, grp, k, title) {
  ex <- paste0("wheat_aid_x_", grp)
  d[[ex]] <- d$wheat_aid * d[[grp]]
  d[[paste0("l_US_wheat_production_faavg_int", k)]] <- d$instrument * d[[grp]]
  d[[paste0("x", k)]] <- d$instrument2 * d[[grp]]
  m <- est(d, "intra_state", baseline_controls, c("wheat_aid", ex),
           c("instrument", paste0("l_US_wheat_production_faavg_int", k), paste0("x", k)), subset = window(d))
  lc <- lincom(m, c("wheat_aid", ex))
  add_col(tab, m, c("wheat_aid", ex), title = title,
          extra = list(Joint_coeff = lc[["estimate"]], Joint_se = lc[["se"]]))
  d
}

if (run(12)) {
  d <- insample0
  add_col("T12_hetero", est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = window(d)),
          "wheat_aid", title = "Baseline")

  # High average income
  d$rgdpch_avg <- grp_mean(d$rgdpch, d$risocode, window(d))
  ssum(d, "rgdpch_avg", d$year == 2000, detail = TRUE, label = "rgdpch_avg (year 2000)")
  d$HighIncome <- NA_real_
  d$HighIncome[lg(d$rgdpch_avg < 3801.282)]  <- 0
  d$HighIncome[lg(d$rgdpch_avg >= 3801.282)] <- 1
  d <- het_group(d, "T12_hetero", "HighIncome", 1, "High income")

  # High resource dependence
  d$resource_share_GDP_avg <- grp_mean(d$resource_share_GDP, d$risocode, window(d))
  ssum(d, "resource_share_GDP_avg", d$year == 2000, detail = TRUE, label = "resource_share_GDP_avg (year 2000)")
  d$HighResource <- NA_real_
  d$HighResource[lg(d$resource_share_GDP_avg < 4.953968)]  <- 0
  d$HighResource[lg(d$resource_share_GDP_avg >= 4.953968)] <- 1
  d <- het_group(d, "T12_hetero", "HighResource", 2, "High resource")

  # High Polity2
  d$polity2_avg <- grp_mean(d$polity2_from_P4, d$risocode, window(d))
  ssum(d, "polity2_avg", d$year == 2000, detail = TRUE, label = "polity2_avg (year 2000)")
  d$HighPolity <- NA_real_
  d$HighPolity[lg(d$polity2_avg <= -1.833333)] <- 0
  d$HighPolity[lg(d$polity2_avg > -1.833333)]  <- 1
  d <- het_group(d, "T12_hetero", "HighPolity", 3, "High polity")

  # EPR ethnic polarization
  d$polrqnew_avg <- grp_mean(d$polrqnew, d$risocode, window(d))
  ssum(d, "polrqnew_avg", d$year == 2000, detail = TRUE, label = "polrqnew_avg (year 2000)")
  d$LowEPOL <- NA_real_
  d$LowEPOL[lg(d$polrqnew_avg > .7364611)]  <- 0
  d$LowEPOL[lg(d$polrqnew_avg <= .7364611)] <- 1
  d <- het_group(d, "T12_hetero", "LowEPOL", 4, "Low EPOL")

  # Low ethnic fractionalization (Alesina)
  ssum(d, "alesina_ethnic", d$year == 2000, detail = TRUE, label = "alesina_ethnic (year 2000)")
  d$LowEthnic <- NA_real_
  d$LowEthnic[lg(d$alesina_ethnic < .5416)]  <- 1
  d$LowEthnic[lg(d$alesina_ethnic >= .5416)] <- 0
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
           subset = window(d))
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
  add_col("T13_hetero_channels", est(d, "intra_state", baseline_controls, "wheat_aid", "instrument", subset = window(d)),
          "wheat_aid", title = "Baseline")

  # Low per-capita cereal production countries
  ssum(d, "recipient_pc_cereals_prod_avg", d$year == 2000, detail = TRUE, label = "recipient_pc_cereals_prod_avg (2000)")
  d$LowCereals <- NA_real_
  # NOTE (original code): Stata treats missing as +infinity, so
  # "replace LowCereals=0 if x>.1371454" also sets LowCereals=0 when x is missing.
  d$LowCereals[is.na(d$recipient_pc_cereals_prod_avg) | d$recipient_pc_cereals_prod_avg > .1371454] <- 0
  d$LowCereals[lg(d$recipient_pc_cereals_prod_avg <= .1371454)] <- 1
  d <- het_group(d, "T13_hetero_channels", "LowCereals", 1, "Low cereals")

  # Years of below-mean per-capita cereal production
  d$pc_cereal_prod <- d$recipient_cereals_prod / d$total_population
  d$pc_cereal_prod_avg <- grp_mean(d$pc_cereal_prod, d$risocode, window(d))
  ssum(d, "pc_cereal_prod_avg", d$year == 2000, detail = TRUE, label = "pc_cereal_prod_avg (2000)")
  d$Below_mean_prod <- NA_real_
  d$Below_mean_prod[lg(d$pc_cereal_prod >= d$pc_cereal_prod_avg)] <- 0
  d$Below_mean_prod[lg(d$pc_cereal_prod <  d$pc_cereal_prod_avg)] <- 1
  d <- het_group(d, "T13_hetero_channels", "Below_mean_prod", 2, "Below-mean production yrs")

  # High road density
  d$roads_per_capita_avg <- grp_mean(d$roads_per_capita, d$risocode, window(d))
  ssum(d, "roads_per_capita_avg", d$year == 2000, detail = TRUE, label = "roads_per_capita_avg (2000)")
  d$Road <- NA_real_
  d$Road[lg(d$roads_per_capita_avg > .003408)]  <- 1
  d$Road[lg(d$roads_per_capita_avg <= .003408)] <- 0
  d <- het_group(d, "T13_hetero_channels", "Road", 3, "High roads")

  # Cold War -- NOTE (original code): here the 3rd instrument is fadum_avg x CW, not instrument2 x CW
  d$CW <- ifelse(d$year > 1947 & d$year < 1991, 1, 0)
  d$wheat_aid_x_CW <- d$wheat_aid * d$CW
  d$l_US_wheat_production_faavg_int4 <- d$instrument * d$CW
  d$x4 <- d$fadum_avg * d$CW
  m <- est(d, "intra_state", baseline_controls, c("wheat_aid", "wheat_aid_x_CW"),
           c("instrument", "l_US_wheat_production_faavg_int4", "x4"), subset = window(d))
  lc <- lincom(m, c("wheat_aid", "wheat_aid_x_CW"))
  add_col("T13_hetero_channels", m, c("wheat_aid", "wheat_aid_x_CW"), title = "Cold War",
          extra = list(Joint_coeff = lc[["estimate"]], Joint_se = lc[["se"]]))

  # UN voting alignment with the USA
  d$s2unUSA_avg <- grp_mean(d$s2unUSA, d$risocode, window(d))
  ssum(d, "s2unUSA_avg", d$year == 2000, detail = TRUE, label = "s2unUSA_avg (2000)")
  d$Align <- NA_real_
  d$Align[lg(d$s2unUSA_avg > .5672459)]  <- 1
  d$Align[lg(d$s2unUSA_avg <= .5672459)] <- 0
  d <- het_group(d, "T13_hetero_channels", "Align", 5, "Aligned with US")
  write_tab("T13_hetero_channels")
}

if (write_log) sink()
