/-
A smooth concave tent over the interval from `-1` to `1`.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth tent

The tent is a smooth concave function that vanishes at `-1` and `1`, is flat over
`[-9/10, 9/10]` and has slopes `1` and `-1` within `2/25` of the two zeros.

## Main definitions

* `SkeinStructure.GraphBasis.tent`.

## Main results

* `SkeinStructure.GraphBasis.tent_smul`: concavity seen from the middle.
* `SkeinStructure.GraphBasis.tent_eq_one_sub`: the linear pieces.
-/

open Set MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The negative of the slope of the right half of the tent. -/
def tentSlope (t : ℝ) : ℝ := Real.smoothTransition (50 * t - 45)

/-- The slope is smooth. -/
theorem contDiff_tentSlope : ContDiff ℝ ∞ tentSlope :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The slope increases. -/
theorem monotone_tentSlope : Monotone tentSlope := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- In the middle the tent is flat. -/
theorem tentSlope_of_le {t : ℝ} (h : t ≤ 9 / 10) : tentSlope t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Near the rim the slope is one. -/
theorem tentSlope_of_ge {t : ℝ} (h : 23 / 25 ≤ t) : tentSlope t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The right half of the tent, lowered by its height. -/
def tentFall (x : ℝ) : ℝ := -∫ t in (0 : ℝ)..x, tentSlope t

/-- The derivative of the right half. -/
theorem hasDerivAt_tentFall (x : ℝ) : HasDerivAt tentFall (-tentSlope x) x :=
  (integral_hasDerivAt_right (contDiff_tentSlope.continuous.intervalIntegrable _ _)
    contDiff_tentSlope.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    contDiff_tentSlope.continuous.continuousAt).neg

/-- The right half is smooth. -/
theorem contDiff_tentFall : ContDiff ℝ ∞ tentFall := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_tentFall x).differentiableAt, ?_⟩
  rw [funext fun x => (hasDerivAt_tentFall x).deriv]
  exact contDiff_tentSlope.neg

/-- In the middle the right half is zero. -/
theorem tentFall_of_le {x : ℝ} (hx : x ≤ 9 / 10) : tentFall x = 0 := by
  rw [tentFall, integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero, neg_zero]
  intro t ht
  refine tentSlope_of_le ?_
  rcases mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]

/-- Two values of the right half differ by at most their distance, the later being lower. -/
theorem tentFall_sub_mem {x y : ℝ} (h : x ≤ y) :
    tentFall x - tentFall y ∈ Icc 0 (y - x) := by
  have hd : Differentiable ℝ tentFall := fun z => (hasDerivAt_tentFall z).differentiableAt
  have h1 := Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hd.continuous.continuousOn
    hd.differentiableOn (C := -1) (fun z _ => by
      rw [(hasDerivAt_tentFall z).deriv, neg_le_neg_iff]
      exact Real.smoothTransition.le_one _) x (mem_univ _) y (mem_univ _) h
  have h2 : Antitone tentFall := antitone_of_deriv_nonpos hd fun z => by
    rw [(hasDerivAt_tentFall z).deriv, neg_nonpos]
    exact Real.smoothTransition.nonneg _
  exact ⟨sub_nonneg.2 (h2 h), by linarith⟩

/-- Near the rim the right half is affine. -/
theorem tentFall_eq_of_ge {x y : ℝ} (hx : 23 / 25 ≤ x) (hy : 23 / 25 ≤ y) :
    tentFall x - tentFall y = y - x := by
  rw [tentFall, tentFall, neg_sub_neg, integral_interval_sub_left
    (contDiff_tentSlope.continuous.intervalIntegrable _ _)
    (contDiff_tentSlope.continuous.intervalIntegrable _ _),
    integral_congr (g := fun _ => (1 : ℝ)), intervalIntegral.integral_const, smul_eq_mul, mul_one]
  intro t ht
  refine tentSlope_of_ge ?_
  rcases mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]

/-- The tent. -/
def tent (x : ℝ) : ℝ := tentFall x + tentFall (-x) - tentFall 1

/-- The tent is smooth. -/
theorem contDiff_tent : ContDiff ℝ ∞ tent :=
  (contDiff_tentFall.add (contDiff_tentFall.comp contDiff_neg)).sub contDiff_const

/-- The tent is even. -/
theorem tent_neg (x : ℝ) : tent (-x) = tent x := by simp [tent, add_comm]

/-- The tent depends on the distance from the middle. -/
theorem tent_abs (x : ℝ) : tent |x| = tent x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact tent_neg x

/-- The tent ends at height zero. -/
theorem tent_one : tent 1 = 0 := by
  simp [tent, tentFall_of_le (x := -1) (by norm_num)]

/-- The tent on the right half. -/
theorem tent_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : tent x = tentFall x - tentFall 1 := by
  simp [tent, tentFall_of_le (x := -x) (by linarith)]

/-- The tent is not higher than a tenth and not lower than `2/25` in the middle. -/
theorem tent_zero_mem : tent 0 ∈ Icc (2 / 25 : ℝ) (1 / 10) := by
  rw [tent_eq_of_nonneg le_rfl, tentFall_of_le (x := 0) (by norm_num)]
  have h1 := tentFall_sub_mem (show (9 / 10 : ℝ) ≤ 1 by norm_num)
  have h2 := tentFall_sub_mem (show (9 / 10 : ℝ) ≤ 23 / 25 by norm_num)
  have h3 := tentFall_eq_of_ge (x := 23 / 25) (y := 1) le_rfl (by norm_num)
  rw [tentFall_of_le (x := 9 / 10) le_rfl] at h1 h2
  constructor <;> linarith [h1.2, h2.1]

/-- The flat middle. -/
theorem tent_eq_zero {x : ℝ} (hx : |x| ≤ 9 / 10) : tent x = tent 0 := by
  rw [← tent_abs, tent_eq_of_nonneg (abs_nonneg x), tent_eq_of_nonneg le_rfl, tentFall_of_le hx,
    tentFall_of_le (x := 0) (by norm_num)]

/-- The linear pieces. -/
theorem tent_eq_one_sub {x : ℝ} (hx : 23 / 25 ≤ |x|) : tent x = 1 - |x| := by
  rw [← tent_abs, tent_eq_of_nonneg (abs_nonneg x), tentFall_eq_of_ge hx (by norm_num)]

/-- The tent is positive exactly inside. -/
theorem tent_pos {x : ℝ} (hx : |x| < 1) : 0 < tent x := by
  rcases le_or_gt |x| (9 / 10) with h | h
  · rw [tent_eq_zero h]; linarith [tent_zero_mem.1]
  rcases le_or_gt (23 / 25) |x| with h' | h'
  · rw [tent_eq_one_sub h']; linarith
  · rw [← tent_abs, tent_eq_of_nonneg (abs_nonneg x)]
    have h1 := tentFall_sub_mem h'.le
    have h3 := tentFall_eq_of_ge (x := 23 / 25) (y := 1) le_rfl (by norm_num)
    linarith [h1.1]

/-- Inside, the tent is not negative. -/
theorem tent_nonneg {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ tent x := by
  rcases hx.eq_or_lt with h | h
  · rw [← tent_abs, h, tent_one]
  · exact (tent_pos h).le

/-- Outside, the tent is not positive. -/
theorem tent_nonpos {x : ℝ} (hx : 1 ≤ |x|) : tent x ≤ 0 := by
  rw [tent_eq_one_sub (by linarith)]; linarith

/-- The tent is not higher than in the middle. -/
theorem tent_le (x : ℝ) : tent x ≤ tent 0 := by
  rw [← tent_abs, tent_eq_of_nonneg (abs_nonneg x), tent_eq_of_nonneg le_rfl]
  linarith [(tentFall_sub_mem (abs_nonneg x)).1]

/-- The tent has slope at most one. -/
theorem abs_tent_sub_le {x y : ℝ} : |tent x - tent y| ≤ |(|x| - |y|)| := by
  rw [← tent_abs x, ← tent_abs y, tent_eq_of_nonneg (abs_nonneg x),
    tent_eq_of_nonneg (abs_nonneg y), sub_sub_sub_cancel_right]
  rcases le_total |x| |y| with h | h
  · have := tentFall_sub_mem h
    rw [abs_of_nonneg this.1, abs_of_nonpos (sub_nonpos.2 h)]; linarith [this.2]
  · have := tentFall_sub_mem h
    rw [abs_sub_comm, abs_of_nonneg this.1, abs_of_nonneg (sub_nonneg.2 h)]; linarith [this.2]

/-- The tent is concave seen from the middle. -/
theorem tent_smul (x : ℝ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    l * tent x + (1 - l) * tent 0 ≤ tent (l * x) := by
  have hd : ConcaveOn ℝ univ tentFall := by
    refine Antitone.concaveOn_univ_of_deriv (fun z => (hasDerivAt_tentFall z).differentiableAt)
      fun a b h => ?_
    rw [(hasDerivAt_tentFall a).deriv, (hasDerivAt_tentFall b).deriv]
    exact neg_le_neg (monotone_tentSlope h)
  have key : ∀ z : ℝ, l * tentFall z ≤ tentFall (l * z) := fun z => by
    have := hd.2 (mem_univ z) (mem_univ (0 : ℝ)) h0 (sub_nonneg.2 h1) (by ring)
    simpa [tentFall_of_le (x := 0) (by norm_num)] using this
  have ha := key x
  have hb := key (-x)
  rw [mul_neg] at hb
  simp only [tent, neg_zero, tentFall_of_le (x := 0) (by norm_num)]
  linarith

end SkeinStructure.GraphBasis

end
