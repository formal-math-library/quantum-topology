import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The dilogarithm on the negative real axis

For a real number `a ≥ 0` the value `Li₂(-a)` of `Complex.dilog` is the real number
`-∫₀¹ log (1 + t a) / t dt`, and it decreases strictly as `a` grows. In particular `Li₂(-a) < 0`
for `a > 0`.

## Main results

* `Complex.dilog_neg_ofReal`: the value as a real integral.
* `Complex.dilog_neg_ofReal_re_lt`: strict monotonicity.
* `Complex.dilog_neg_ofReal_re_neg`: negativity.
-/

noncomputable section

namespace Complex

open MeasureTheory

/-- For `a ≥ 0` the function `t ↦ log (1 + t a) / t` is integrable over the unit interval: it is
bounded by `a` there. -/
theorem intervalIntegrable_log_one_add_mul_div {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun t : ℝ => Real.log (1 + t * a) / t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := a) measure_Ioc_lt_top.ne ?_ ?_
  · exact ((Real.measurable_log.comp (measurable_const.add (measurable_id.mul_const a))).div
      measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : 0 < 1 + t * a := by nlinarith [ht.1]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (Real.log_nonneg (by nlinarith [ht.1])) ht.1.le), div_le_iff₀ ht.1]
    have := Real.log_le_sub_one_of_pos h1
    nlinarith

/-- For `a ≥ 0` the dilogarithm at `-a` is the real number `-∫₀¹ log (1 + t a) / t dt`. -/
theorem dilog_neg_ofReal {a : ℝ} (ha : 0 ≤ a) :
    dilog (-(a : ℂ)) = ((-∫ t in (0 : ℝ)..1, Real.log (1 + t * a) / t : ℝ) : ℂ) := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      log (1 - (t : ℂ) * -(a : ℂ)) / t = ((Real.log (1 + t * a) / t : ℝ) : ℂ) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : (1 - (t : ℂ) * -(a : ℂ)) = ((1 + t * a : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← ofReal_log (by nlinarith [ht.1]), ofReal_div]
  rw [dilog, intervalIntegral.integral_congr h, intervalIntegral.integral_ofReal, ofReal_neg]

/-- On the negative real axis the dilogarithm is strictly increasing: `Li₂(-b) < Li₂(-a)` for
`0 ≤ a < b`. -/
theorem dilog_neg_ofReal_re_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (dilog (-(b : ℂ))).re < (dilog (-(a : ℂ))).re := by
  have hb : 0 ≤ b := ha.trans hab.le
  rw [dilog_neg_ofReal ha, dilog_neg_ofReal hb, ofReal_re, ofReal_re, neg_lt_neg_iff]
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_log_one_add_mul_div hb).sub (intervalIntegrable_log_one_add_mul_div ha))
    (fun t ht => ?_) zero_lt_one
  · rw [intervalIntegral.integral_sub (intervalIntegrable_log_one_add_mul_div hb)
      (intervalIntegrable_log_one_add_mul_div ha)] at hpos
    linarith
  · have h1 : 0 < 1 + t * a := by nlinarith [ht.1]
    have h2 : 1 + t * a < 1 + t * b := by nlinarith [ht.1]
    rw [← sub_div]
    exact div_pos (sub_pos.2 (Real.log_lt_log h1 h2)) ht.1

/-- The dilogarithm is negative on the open negative real axis. -/
theorem dilog_neg_ofReal_re_neg {a : ℝ} (ha : 0 < a) : (dilog (-(a : ℂ))).re < 0 := by
  have h := dilog_neg_ofReal_re_lt le_rfl ha
  have h0 : dilog (-((0 : ℝ) : ℂ)) = 0 := by simp [dilog]
  rwa [h0, zero_re] at h

/-- The dilogarithm is real on the negative real axis. -/
theorem dilog_neg_ofReal_im {a : ℝ} (ha : 0 ≤ a) : (dilog (-(a : ℂ))).im = 0 := by
  rw [dilog_neg_ofReal ha, ofReal_im]

end Complex
