import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Kontsevich.Dilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.Lemmas.Dilogarithm.GoldenRatio

/-!
# Tests for the dilogarithm, the roots of unity `exp (2πi/N)` and the Lobachevsky function

The dilogarithm is given as an integral over the unit interval, the parametrisation `y = t z`
of the segment from `0` to `z`.  The tests recover the line integral of `log (1 - y) / y` along
that segment and the integral from `0` to `x` for real `x`, compute the values at `0` and at `1`
(Euler's `π² / 6`), prove that on the open unit disc the function is the sum of the series
`∑ zⁿ / n²`, and relate it to the variant with `log (1 + t)`.
-/

namespace DilogarithmCoreSanity

open Complex MeasureTheory

/-! ### The dilogarithm -/

/-- The dilogarithm vanishes at `0`. -/
theorem dilog_zero : dilog 0 = 0 := by
  simp [dilog]

/-- The defining integral is the line integral of `-log (1 - y) / y` along the segment from `0`
to `z`, parametrised by `y = t z` with `dy = z dt`. -/
theorem dilog_eq_neg_integral_segment (z : ℂ) :
    dilog z = -∫ t in (0 : ℝ)..1, log (1 - t * z) / (t * z) * z := by
  rw [dilog]
  congr 2
  funext t
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hz]

/-- For a real number `x` the dilogarithm is minus the integral of `log (1 - y) / y` from `0`
to `x`. -/
theorem dilog_ofReal (x : ℝ) :
    dilog x = -∫ y in (0 : ℝ)..x, log (1 - y) / y := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun y : ℝ => log (1 - y) / y) x
  rw [mul_zero, mul_one] at h
  rw [dilog, ← h, ← intervalIntegral.integral_smul]
  congr 2
  funext t
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [real_smul, ofReal_mul, mul_comm (x : ℂ) t, mul_div_assoc', mul_comm (x : ℂ),
      mul_div_mul_right _ _ (ofReal_ne_zero.2 hx)]

/-- At `1` the dilogarithm takes Euler's value `π² / 6`, the sum of the series `∑ 1 / n²`. -/
theorem dilog_one : dilog 1 = (Real.pi ^ 2 / 6 : ℝ) := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      log (1 - (t : ℂ) * 1) / t = ((Real.log (1 - t) / t : ℝ) : ℂ) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mul_one, ← ofReal_one, ← ofReal_sub, ← ofReal_log (by linarith [ht.2]), ofReal_div]
  rw [dilog, intervalIntegral.integral_congr h, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    Kontsevich.integral_log_one_sub_div, ← ofReal_neg, neg_neg]

/-- On the open unit disc the dilogarithm is the sum of the series `∑ zⁿ⁺¹ / (n + 1)²`. -/
theorem hasSum_dilog_succ {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ 2) (dilog z) := by
  let f : ℕ → C(ℝ, ℂ) := fun n =>
    ⟨fun t => (t : ℂ) ^ n * (z ^ (n + 1) / ((n : ℂ) + 1)), by fun_prop⟩
  have hn : ∀ n : ℕ, (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := fun n => by
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
    exact_mod_cast Nat.le_add_left 1 n
  have hsum : Summable fun n => ‖(f n).restrict
      (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖)
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨t, ht⟩
    rw [TopologicalSpace.Compacts.coe_mk, Set.uIcc_of_le zero_le_one] at ht
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f]
    rw [norm_mul, norm_pow, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t ^ n * (‖z‖ ^ (n + 1) / ‖(n : ℂ) + 1‖) ≤ 1 * (‖z‖ ^ (n + 1) / 1) := by
          gcongr
          · exact pow_le_one₀ ht.1 ht.2
          · exact hn n
      _ = ‖z‖ * ‖z‖ ^ n := by ring
  have key := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  have hint : ∀ n, ∫ t in (0 : ℝ)..1, f n t = z ^ (n + 1) / ((n : ℂ) + 1) ^ 2 := by
    intro n
    simp only [f, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_mul_const]
    simp_rw [← ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_pow]
    have hne : (n : ℂ) + 1 ≠ 0 := fun h => by
      have := hn n
      rw [h, norm_zero] at this
      linarith
    push_cast
    field_simp
    ring
  have hval : ∫ t in (0 : ℝ)..1, ∑' n, f n t = dilog z := by
    rw [dilog, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htz : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < 1 := by rwa [one_mul]
    have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_taylorSeries_neg_log htz)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
      sub_zero] at h1
    have h2 := h1.div_const (t : ℂ)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have h3 : (fun n : ℕ => ((t : ℂ) * z) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) / t) =
        fun n => f n t := by
      funext n
      simp only [f, ContinuousMap.coe_mk]
      push_cast
      field_simp
      ring
    rw [h3] at h2
    rw [h2.tsum_eq, neg_div]
  rw [hval] at key
  simpa only [hint] using key

/-- On the open unit disc the dilogarithm is the sum of its power series `∑ zⁿ / n²`, the term
with `n = 0` being `0`. -/
theorem hasSum_dilog {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n / (n : ℂ) ^ 2) (dilog z) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa using hasSum_dilog_succ hz

/-- The variant with `log (1 + t)` is `x ↦ -Li₂ (-x)`. -/
theorem dilogL2_eq_neg_dilog_neg (x : ℂ) : dilogL2 x = -dilog (-x) := by
  simp [dilogL2, dilog, sub_eq_add_neg]

/-- The variant with `log (1 + t)` takes the value `-π² / 6` at `-1`. -/
theorem dilogL2_neg_one : dilogL2 (-1) = -(Real.pi ^ 2 / 6 : ℝ) := by
  rw [dilogL2_eq_neg_dilog_neg, neg_neg, dilog_one]

open Set in
/-- The variant with `log (1 + t)` takes the value `π² / 12` at `1`: the substitution of `t²`
gives `Li₂ 1 = 2 (Li₂ 1 + Li₂ (-1))`. -/
theorem dilogL2_one : dilogL2 1 = (Real.pi ^ 2 / 12 : ℝ) := by
  have hi : IntegrableOn (fun t : ℝ => Real.log (1 + t) / t) (Ioo 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne ((Real.measurable_log.comp
      (measurable_const_add 1)).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [ht.1])) ht.1.le),
      div_le_one ht.1]
    linarith [Real.log_le_sub_one_of_pos (by linarith [ht.1] : 0 < 1 + t)]
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun t _ => (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun s hs t ht => (pow_left_inj₀ hs.1.le ht.1.le two_ne_zero).1)
    fun u => Real.log (1 - u) / u
  have hs : (fun t : ℝ => t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext u
    refine ⟨?_, fun hu => ⟨√u, ⟨Real.sqrt_pos.2 hu.1, ?_⟩, Real.sq_sqrt hu.1.le⟩⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨pow_pos ht.1 2, pow_lt_one₀ ht.1.le ht.2 two_ne_zero⟩
    · exact (Real.sqrt_lt_sqrt hu.1.le hu.2).trans_eq Real.sqrt_one
  rw [hs, Kontsevich.integral_log_one_sub_div, setIntegral_congr_fun (g := fun t : ℝ =>
    2 * (Real.log (1 - t) / t + Real.log (1 + t) / t)) measurableSet_Ioo fun t ht => ?_,
    integral_const_mul, integral_add Kontsevich.integrableOn_log_one_sub_div hi,
    Kontsevich.integral_log_one_sub_div] at h
  · have hL : dilogL2 1 = ((∫ t in Ioo (0 : ℝ) 1, Real.log (1 + t) / t : ℝ) : ℂ) := by
      rw [dilogL2, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      simp [ofReal_log (by linarith [ht.1] : 0 ≤ 1 + t)]
    exact hL.trans (congrArg _ (by linarith))
  · have e : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    have := ht.1.ne'
    simp only [smul_eq_mul]
    rw [e, Real.log_mul (by linarith [ht.2]) (by linarith [ht.1]), abs_of_pos (by simp [ht.1])]
    field_simp
    push_cast
    ring

/-- Off the half line from `1` the guarded form of the dilogarithm is the dilogarithm. -/
theorem dilogOffCut_eq_dilog (z : ℂ) (hz : z ∉ ofReal '' Set.Ici 1) :
    dilogOffCut z hz = dilog z :=
  rfl

/-- A point off the half line from `1` is a point of the slit plane of `log (1 - z)`. -/
theorem one_sub_mem_slitPlane {z : ℂ} (hz : z ∉ ofReal '' Set.Ici 1) : 1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero, sub_pos]
  by_contra! h
  exact hz ⟨z.re, h.1, Complex.ext rfl h.2.symm⟩

/-- Off the half line from `1` the dilogarithm is holomorphic. -/
theorem differentiableAt_dilog {z : ℂ} (hz : z ∉ ofReal '' Set.Ici 1) :
    DifferentiableAt ℂ dilog z :=
  Complex.differentiableAt_dilog (one_sub_mem_slitPlane hz)

/-- Off the half line from `1` the derivative of the dilogarithm is `-log (1 - z) / z`. -/
theorem hasDerivAt_dilog {z : ℂ} (hz : z ∉ ofReal '' Set.Ici 1) (h0 : z ≠ 0) :
    HasDerivAt dilog (-log (1 - z) / z) z :=
  hasDerivAt_dilog_of_one_sub_mem_slitPlane h0 (one_sub_mem_slitPlane hz)

/-- Landen's formula relates the value at `-2`, outside the unit disc, to the value at `2 / 3`. -/
theorem dilog_neg_two : dilog (-2) = -(Real.log 3 ^ 2 / 2 : ℝ) - dilog (2 / 3) := by
  have h := dilog_landen (x := 3) (by norm_num)
  rw [show ((1 - 3⁻¹ : ℝ) : ℂ) = 2 / 3 by norm_num, show ((1 - 3 : ℝ) : ℂ) = -2 by norm_num] at h
  rw [← sub_eq_of_eq_add' h.symm, ofReal_neg]

/-! ### The root of unity `exp (2πi/N)` -/

/-- For `N = 1` the root of unity is `1`. -/
theorem expPrimitiveRoot_one : expPrimitiveRoot 1 = 1 := by
  rw [expPrimitiveRoot, Nat.cast_one, div_one, exp_two_pi_mul_I]

/-- For `N = 2` the root of unity is `-1`. -/
theorem expPrimitiveRoot_two : expPrimitiveRoot 2 = -1 := by
  have h : (2 * Real.pi * I / ((2 : ℕ) : ℂ) : ℂ) = Real.pi * I := by
    push_cast
    ring
  rw [expPrimitiveRoot, h, exp_pi_mul_I]

/-- For `N = 4` the root of unity is `i`. -/
theorem expPrimitiveRoot_four : expPrimitiveRoot 4 = I := by
  have h : (2 * Real.pi * I / ((4 : ℕ) : ℂ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [expPrimitiveRoot, h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two, ofReal_zero, ofReal_one, zero_add, one_mul]

/-- For `N ≠ 0` the number `exp (2πi/N)` is a primitive `N`-th root of unity. -/
theorem isPrimitiveRoot_expPrimitiveRoot (N : ℕ) (hN : N ≠ 0) :
    IsPrimitiveRoot (expPrimitiveRoot N) N :=
  isPrimitiveRoot_exp N hN

/-- For `N ≥ 3` the root of unity `exp (2πi/N)` lies in the open upper half plane: among the
primitive roots it is the one of least positive argument, not its conjugate. -/
theorem im_expPrimitiveRoot_pos (N : ℕ) (hN : 3 ≤ N) : 0 < (expPrimitiveRoot N).im := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h : (2 * Real.pi * I / (N : ℂ) : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [expPrimitiveRoot, h, exp_ofReal_mul_I_im]
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hN0]
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [Real.pi_pos]

/-- For `N = 0` the value is `1`, as division by zero gives `0`. -/
theorem expPrimitiveRoot_zero : expPrimitiveRoot 0 = 1 := by
  simp [expPrimitiveRoot]

/-- The guarded form is the same number. -/
theorem expPrimitiveRootOfPos_eq (N : ℕ) (hN : 0 < N) :
    expPrimitiveRootOfPos N hN = expPrimitiveRoot N :=
  rfl

/-! ### The Lobachevsky function -/

/-- The Lobachevsky function vanishes at `0`. -/
theorem lobachevsky_zero : Real.lobachevsky 0 = 0 := by
  simp [Real.lobachevsky]

/-- The Lobachevsky function is odd. -/
theorem lobachevsky_neg (θ : ℝ) : Real.lobachevsky (-θ) = -Real.lobachevsky θ := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ)
    fun x => Real.log |2 * Real.sin x|
  simp only [Real.sin_neg, mul_neg, abs_neg, neg_zero] at h
  rw [Real.lobachevsky, Real.lobachevsky, h, intervalIntegral.integral_symm 0 (-θ), neg_neg]

/-- On an interval from `0` inside `[0, π]` the integrand of the Lobachevsky function is
`log 2 + log (sin x)` almost everywhere. -/
theorem lobachevsky_eq_of_le_pi {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) :
    Real.lobachevsky θ = -(θ * Real.log 2 + ∫ x in (0 : ℝ)..θ, Real.log (Real.sin x)) := by
  have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc 0 θ →
      Real.log |2 * Real.sin x| = Real.log 2 + Real.log (Real.sin x) := by
    have hpi : ∀ᵐ x : ℝ, x ≠ Real.pi := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hpi] with x hx hmem
    rw [Set.uIoc_of_le h0] at hmem
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_of_le_of_ne (hmem.2.trans hθ) hx)
    rw [abs_of_pos (by positivity), Real.log_mul two_ne_zero hsin.ne']
  have hsin : IntervalIntegrable (fun x => Real.log (Real.sin x)) volume 0 θ :=
    intervalIntegrable_log_sin
  rw [Real.lobachevsky, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add intervalIntegrable_const hsin,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The Lobachevsky function vanishes at `π / 2`. -/
theorem lobachevsky_pi_div_two : Real.lobachevsky (Real.pi / 2) = 0 := by
  rw [lobachevsky_eq_of_le_pi (by positivity) (by linarith [Real.pi_pos]),
    integral_log_sin_zero_pi_div_two]
  ring

/-- The Lobachevsky function vanishes at `π`. -/
theorem lobachevsky_pi : Real.lobachevsky Real.pi = 0 := by
  rw [lobachevsky_eq_of_le_pi Real.pi_pos.le le_rfl, integral_log_sin_zero_pi]
  ring

/-- The Lobachevsky function is positive at `π / 6`: between `0` and `π / 6` the number
`2 sin x` is less than `1`, so that its logarithm is negative. -/
theorem lobachevsky_pi_div_six_pos : 0 < Real.lobachevsky (Real.pi / 6) := by
  have hpos : 0 < Real.pi / 6 := by positivity
  have hsin : IntervalIntegrable (fun x => Real.log (Real.sin x)) volume 0 (Real.pi / 6) :=
    intervalIntegrable_log_sin
  have hint : IntervalIntegrable (fun x => -(Real.log 2 + Real.log (Real.sin x))) volume 0
      (Real.pi / 6) :=
    (intervalIntegrable_const.add hsin).neg
  have key : ∀ x ∈ Set.Ioo 0 (Real.pi / 6), 0 < -(Real.log 2 + Real.log (Real.sin x)) := by
    intro x hx
    have hs0 : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hs : Real.sin x < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos])
        (by linarith [Real.pi_pos]) hx.2
    rw [← Real.log_mul two_ne_zero hs0.ne', neg_pos]
    exact Real.log_neg (by positivity) (by linarith)
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on hint key hpos
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const hsin,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [lobachevsky_eq_of_le_pi hpos.le (by linarith [Real.pi_pos])]
  exact h

/-! ### The Lobachevsky function and its namesake `Hyperbolic.lobachevsky` -/

/-- The Lobachevsky function of this file and `Hyperbolic.lobachevsky`, which the volume formulas
of hyperbolic geometry use, are one function. -/
theorem lobachevsky_eq_hyperbolic : Real.lobachevsky = Hyperbolic.lobachevsky :=
  rfl

/-- The Lobachevsky function has the period `π`. -/
theorem lobachevsky_add_pi (θ : ℝ) : Real.lobachevsky (θ + Real.pi) = Real.lobachevsky θ := by
  rw [lobachevsky_eq_hyperbolic]
  exact Hyperbolic.lobachevsky_add_pi θ

/-- The duplication formula `Λ(2θ) = 2 Λ(θ) + 2 Λ(θ + π/2)`. -/
theorem lobachevsky_two_mul (θ : ℝ) :
    Real.lobachevsky (2 * θ) =
      2 * Real.lobachevsky θ + 2 * Real.lobachevsky (θ + Real.pi / 2) := by
  rw [lobachevsky_eq_hyperbolic]
  exact Hyperbolic.lobachevsky_two_mul θ

/-- The value at `π / 6` is `3/2` times the value at `π / 3`. -/
theorem lobachevsky_pi_div_six :
    Real.lobachevsky (Real.pi / 6) = 3 / 2 * Real.lobachevsky (Real.pi / 3) := by
  rw [lobachevsky_eq_hyperbolic]
  exact Hyperbolic.lobachevsky_pi_div_six

/-- The Lobachevsky function is the sum of the Fourier series `∑ sin (2nθ) / (2n²)`. -/
theorem hasSum_lobachevsky (θ : ℝ) :
    HasSum (fun n : ℕ => Real.sin (2 * n * θ) / (2 * (n : ℝ) ^ 2)) (Real.lobachevsky θ) := by
  rw [lobachevsky_eq_hyperbolic]
  exact Hyperbolic.hasSum_lobachevsky θ

/-- The number `6 Λ(π/3)`, the volume of the complement of the figure-eight knot, lies between
`2.02986` and `2.02992`. -/
theorem six_mul_lobachevsky_pi_div_three_bounds :
    2.02986 < 6 * Real.lobachevsky (Real.pi / 3) ∧
      6 * Real.lobachevsky (Real.pi / 3) < 2.02992 := by
  rw [lobachevsky_eq_hyperbolic]
  exact Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds

/-- The Lobachevsky function is not the zero function and takes both signs: its value at
`5π / 6` is the negative of its value at `π / 6`. -/
theorem lobachevsky_five_pi_div_six_neg : Real.lobachevsky (5 * Real.pi / 6) < 0 := by
  have h : Real.lobachevsky (5 * Real.pi / 6) = -Real.lobachevsky (Real.pi / 6) := by
    rw [← lobachevsky_neg, show 5 * Real.pi / 6 = -(Real.pi / 6) + Real.pi by ring,
      lobachevsky_add_pi]
  rw [h]
  exact neg_lt_zero.2 lobachevsky_pi_div_six_pos

end DilogarithmCoreSanity
