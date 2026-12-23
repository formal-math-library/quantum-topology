import Canon.Lemmas.ComplementaryLemmas.FigureEight.RateSlope
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The saddle of the terms of Habiro's sum for the figure-eight knot

The rate of the terms of Habiro's sum for the figure-eight knot at `q = exp ((u + 2πi) / N)` has a
critical point `z = φ / (u + 2πi)` with `2 cosh φ = 2 cosh u - 1`.  For small `u` with `Re u > 0`
the value of the rate there, times `u + 2πi`, is a holomorphic function of `u` that extends to a
neighbourhood of the origin, where it is `6 i Λ(π/3)`, `i` times the volume of the complement of the
knot, with derivative `πi`.

## Main definitions

* `ComplementaryLemmas.FigureEight.saddleAngle u`: the number `φ`.
* `ComplementaryLemmas.FigureEight.growth u`: the value at the critical point times `u + 2πi`.

## Main results

* `ComplementaryLemmas.FigureEight.exists_abs_re_saddleAngle_le`: the real part of `φ` is small with
  `Re u`.
* `ComplementaryLemmas.FigureEight.exists_potential`: the extension of `growth`.
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real

namespace ComplementaryLemmas.FigureEight

/-- The exponential of the saddle: a solution `y` of `y + 1 / y = 2 cosh u - 1`. -/
def saddleExp (u : ℂ) : ℂ :=
  (cosh u - 1 / 2) - exp (log (1 - (cosh u - 1 / 2) ^ 2) / 2) * I

/-- The saddle in the variable `(u + 2πi) z`: the solution of `2 cosh φ = 2 cosh u - 1` that is near
`5πi/3` for small `u`. -/
def saddleAngle (u : ℂ) : ℂ := 2 * π * I + log (saddleExp u)

variable {u : ℂ}

theorem saddleExp_mul (h : 1 - (cosh u - 1 / 2) ^ 2 ≠ 0) :
    saddleExp u * ((cosh u - 1 / 2) + exp (log (1 - (cosh u - 1 / 2) ^ 2) / 2) * I) = 1 := by
  have h1 : exp (log (1 - (cosh u - 1 / 2) ^ 2) / 2) ^ 2 = 1 - (cosh u - 1 / 2) ^ 2 := by
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_log h]
  rw [saddleExp]
  linear_combination h1 - exp (log (1 - (cosh u - 1 / 2) ^ 2) / 2) ^ 2 * I_sq

theorem exp_saddleAngle (h : saddleExp u ≠ 0) : exp (saddleAngle u) = saddleExp u := by
  rw [saddleAngle, exp_add, exp_two_pi_mul_I, one_mul, exp_log h]

/-- The equation of the saddle. -/
theorem exp_saddleAngle_add (h : 1 - (cosh u - 1 / 2) ^ 2 ≠ 0) :
    exp (saddleAngle u) + exp (-saddleAngle u) = exp u + exp (-u) - 1 := by
  have h1 := saddleExp_mul h
  have h2 : saddleExp u ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rw [exp_neg, exp_saddleAngle h2, inv_eq_of_mul_eq_one_right h1, saddleExp]
  have h3 := two_cosh u
  linear_combination h3

/-- For a real number `c = cosh u - 1/2` of absolute value less than `1`. -/
theorem saddleExp_eq_of_real {c : ℝ} (hc : 0 < 1 - c ^ 2) (hu : cosh u - 1 / 2 = c) :
    saddleExp u = c - (√(1 - c ^ 2) : ℝ) * I := by
  rw [saddleExp, hu, show (1 - (c : ℂ) ^ 2) = ((1 - c ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_log hc.le, ← ofReal_ofNat, ← ofReal_div, ← ofReal_exp, Real.exp_half, Real.exp_log hc]

/-- On the imaginary axis the saddle is imaginary. -/
theorem re_saddleAngle_mul_I {v : ℝ} (hv : |v| ≤ 1) : (saddleAngle (v * I)).re = 0 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := v)
  have h2 := Real.cos_le_one v
  have h3 : v ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg v) hv
  have hc : 0 < 1 - (Real.cos v - 1 / 2) ^ 2 := by nlinarith
  have h4 := saddleExp_eq_of_real hc (u := v * I) (by rw [cosh_mul_I]; push_cast; ring)
  have h5 : ‖saddleExp (v * I)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, h4, normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_im, mul_im]
    nlinarith [Real.sq_sqrt hc.le]
  rw [saddleAngle, add_re, log_re, h5, Real.log_one]
  simp

theorem saddleExp_zero : saddleExp 0 = exp (-(π / 3 : ℝ) * I) := by
  have h1 : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show 1 - (1 / 2 : ℝ) ^ 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [saddleExp_eq_of_real (c := 1 / 2) (by norm_num) (by rw [cosh_zero]; push_cast; ring), h1,
    ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

theorem saddleAngle_zero : saddleAngle 0 = (5 * π / 3 : ℝ) * I := by
  have hπ := Real.pi_pos
  rw [saddleAngle, saddleExp_zero, log_exp]
  · push_cast
    ring
  · simp
    linarith
  · simp
    linarith

/-- The saddle is holomorphic near `u = 0`, with derivative zero at `u = 0`. -/
theorem analyticAt_saddleAngle : AnalyticAt ℂ saddleAngle 0 := by
  have h0 : cosh 0 - 1 / 2 = (1 / 2 : ℂ) := by rw [cosh_zero]; norm_num
  have h1 : AnalyticAt ℂ (fun u => cosh u - 1 / 2) 0 :=
    (Complex.differentiable_cosh.analyticAt 0).sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun u => log (1 - (cosh u - 1 / 2) ^ 2)) 0 :=
    (analyticAt_const.sub (h1.pow 2)).clog (Or.inl (by
      simp only [Pi.sub_apply, Pi.pow_apply, h0]
      norm_num))
  have h3 : AnalyticAt ℂ saddleExp 0 := h1.sub ((h2.div_const (c := 2)).cexp.mul analyticAt_const)
  refine analyticAt_const.add (h3.clog (Or.inl ?_))
  rw [saddleExp_zero, exp_re]
  simp

theorem eventually_one_sub_sq_ne_zero : ∀ᶠ u in 𝓝 (0 : ℂ), 1 - (cosh u - 1 / 2) ^ 2 ≠ 0 := by
  have h : ContinuousAt (fun u : ℂ => 1 - (cosh u - 1 / 2) ^ 2) 0 := by fun_prop
  refine h.eventually_ne ?_
  rw [cosh_zero]
  norm_num

theorem deriv_saddleAngle_zero : deriv saddleAngle 0 = 0 := by
  have hπ := Real.pi_pos
  have h1 := analyticAt_saddleAngle.differentiableAt.hasDerivAt
  have h2 := h1.cexp.add h1.fun_neg.cexp
  have h3 : HasDerivAt (fun u : ℂ => exp u + exp (-u) - 1) (exp 0 + exp (-0) * -1) 0 :=
    ((hasDerivAt_exp 0).add (hasDerivAt_id (0 : ℂ)).fun_neg.cexp).sub_const 1
  have h4 := (h2.congr_of_eventuallyEq (eventually_one_sub_sq_ne_zero.mono fun u hu =>
    (exp_saddleAngle_add hu).symm)).unique h3
  have h5 : exp (saddleAngle 0) - exp (-saddleAngle 0) ≠ 0 := by
    intro h
    have h6 := congrArg im h
    rw [saddleAngle_zero, ← neg_mul, ← ofReal_neg, sub_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im,
      Real.sin_neg, show 5 * π / 3 = 2 * π - π / 3 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_three, zero_im] at h6
    have h7 : 0 < √3 := by positivity
    linarith
  refine (mul_eq_zero.1 ?_).resolve_left h5
  rw [neg_zero] at h4
  linear_combination h4

/-- Near the origin the real part of the saddle is small with the real part of `u`. -/
theorem exists_abs_re_saddleAngle_le : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε →
    |(saddleAngle u).re| ≤ 1 / 100 * |u.re| := by
  have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ saddleAngle u ∧ ‖deriv saddleAngle u‖ < 1 / 100 :=
    (analyticAt_saddleAngle.eventually_analyticAt.mono fun u hu => hu.differentiableAt).and
      (analyticAt_saddleAngle.deriv.continuousAt.norm.eventually_lt_const (by
        simp only [deriv_saddleAngle_zero, norm_zero]; norm_num))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min ε 1, lt_min hε one_pos, fun u hu => ?_⟩
  obtain ⟨hu1, hu2⟩ := lt_min_iff.1 hu
  have hi : |u.im| < ‖u‖ + 1 := by linarith [abs_im_le_norm u]
  have hv : (u.im * I : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    exact (abs_im_le_norm u).trans_lt hu1
  have h3 := (convex_ball (0 : ℂ) ε).norm_image_sub_le_of_norm_deriv_le (fun w hw => (h2 w hw).1)
    (fun w hw => (h2 w hw).2.le) hv (mem_ball_zero_iff.2 hu1)
  have h4 := (abs_re_le_norm _).trans h3
  rw [sub_re, re_saddleAngle_mul_I ((abs_im_le_norm u).trans hu2.le), sub_zero] at h4
  refine h4.trans_eq ?_
  rw [show u - u.im * I = (u.re : ℂ) by rw [sub_eq_iff_eq_add]; exact (re_add_im u).symm, norm_real,
    Real.norm_eq_abs]

/-- The imaginary part of the dilogarithm on the unit circle is Clausen's function. -/
theorem expDilog_sub (x : ℝ) : expDilog (x * I) - expDilog (-(x * I)) =
    ((-4 * Hyperbolic.lobachevsky (x / 2) : ℝ) : ℂ) * I := by
  have hs : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have h1 : ∀ y : ℝ, HasSum (fun m : ℕ => exp (-(((m : ℂ) + 1) * (y * I))) / ((m : ℂ) + 1) ^ 2)
      (expDilog (y * I)) := fun y =>
    (Summable.of_norm_bounded hs fun m => by
      rw [norm_div, norm_pow, norm_natCast_add_one, norm_exp_neg_mul]
      simp).hasSum
  have h2 := (h1 x).sub (h1 (-x))
  have h3 := (hasSum_nat_add_iff' 1).2 (Hyperbolic.hasSum_lobachevsky (x / 2))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    Real.sin_zero, zero_div, sub_zero] at h3
  have h4 := ((hasSum_ofReal.2 h3).mul_left (-4 : ℂ)).mul_right I
  rw [show (-(x * I) : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring]
  refine h2.unique ?_
  push_cast at h4 ⊢
  refine (congrArg (HasSum · _) (funext fun m => ?_)).mpr h4
  have h5 := natCast_add_one_ne_zero m
  rw [show -(((m : ℂ) + 1) * (x * I)) = -((m + 1) * x) * I by ring,
    show -(((m : ℂ) + 1) * (-x * I)) = ((m + 1) * x) * I by ring, exp_mul_I, exp_mul_I, cos_neg,
    sin_neg, show 2 * ((m : ℂ) + 1) * (x / 2) = (m + 1) * x by ring]
  field_simp
  ring

/-- `u + 2πi` times the rate of the terms at the saddle. -/
def growth (u : ℂ) : ℂ :=
  u * saddleAngle u + (expDilog (u + saddleAngle u) - expDilog (u - saddleAngle u))

/-- The derivative of `growth`. -/
def growthSlope (u : ℂ) : ℂ :=
  saddleAngle u + log (1 - exp (-(u + saddleAngle u))) - log (1 - exp (-(u - saddleAngle u)))

theorem saddleAngle_exp_zero : exp (-(0 + saddleAngle 0)) = (1 / 2 : ℝ) + (√3 / 2 : ℝ) * I ∧
    exp (-(0 - saddleAngle 0)) = (1 / 2 : ℝ) - (√3 / 2 : ℝ) * I := by
  have h1 : Real.cos (5 * π / 3) = 1 / 2 := by
    rw [show 5 * π / 3 = 2 * π - π / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (5 * π / 3) = -(√3 / 2) := by
    rw [show 5 * π / 3 = 2 * π - π / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  rw [saddleAngle_zero, zero_add, zero_sub, neg_neg, ← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, h1, h2]
  constructor
  · push_cast
    ring
  · push_cast
    ring

theorem log_sixth_root : log (1 - ((1 / 2 : ℝ) - (√3 / 2 : ℝ) * I)) = (π / 3 : ℝ) * I ∧
    log (1 - ((1 / 2 : ℝ) + (√3 / 2 : ℝ) * I)) = -((π / 3 : ℝ) * I) := by
  have hπ := Real.pi_pos
  have h1 : exp ((π / 3 : ℝ) * I) = 1 - ((1 / 2 : ℝ) - (√3 / 2 : ℝ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have h2 : exp (-((π / 3 : ℝ) * I)) = 1 - ((1 / 2 : ℝ) + (√3 / 2 : ℝ) * I) := by
    rw [← neg_mul, exp_mul_I, ← ofReal_neg, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  rw [← h1, ← h2, log_exp, log_exp]
  · exact ⟨rfl, rfl⟩
  all_goals
    simp
    linarith

theorem growthSlope_zero : growthSlope 0 = π * I := by
  rw [growthSlope, saddleAngle_exp_zero.1, saddleAngle_exp_zero.2, log_sixth_root.1,
    log_sixth_root.2, saddleAngle_zero]
  push_cast
  ring

/-- Near the origin the saddle is a critical point of the rate of the terms. -/
theorem eventually_critical : ∀ᶠ u in 𝓝 (0 : ℂ),
    1 - exp (-(u + saddleAngle u)) ∈ slitPlane ∧ 1 - exp (-(u - saddleAngle u)) ∈ slitPlane ∧
      u + log (1 - exp (-(u - saddleAngle u))) + log (1 - exp (-(u + saddleAngle u))) = 0 := by
  have hφ := analyticAt_saddleAngle.continuousAt
  have c1 : ContinuousAt (fun u => 1 - exp (-(u + saddleAngle u))) 0 := by fun_prop
  have c2 : ContinuousAt (fun u => 1 - exp (-(u - saddleAngle u))) 0 := by fun_prop
  have m1 : 1 - exp (-(0 + saddleAngle 0)) ∈ slitPlane := by
    rw [saddleAngle_exp_zero.1]
    exact Or.inl (by simp; norm_num)
  have m2 : 1 - exp (-(0 - saddleAngle 0)) ∈ slitPlane := by
    rw [saddleAngle_exp_zero.2]
    exact Or.inl (by simp; norm_num)
  have c3 : ContinuousAt (fun u => u + log (1 - exp (-(u - saddleAngle u))) +
      log (1 - exp (-(u + saddleAngle u)))) 0 :=
    (continuousAt_id.add (c2.clog m2)).add (c1.clog m1)
  have v3 : 0 + log (1 - exp (-(0 - saddleAngle 0))) + log (1 - exp (-(0 + saddleAngle 0))) =
      0 := by
    rw [saddleAngle_exp_zero.1, saddleAngle_exp_zero.2, log_sixth_root.1, log_sixth_root.2]
    ring
  filter_upwards [c1.eventually_mem (isOpen_slitPlane.mem_nhds m1),
    c2.eventually_mem (isOpen_slitPlane.mem_nhds m2), eventually_one_sub_sq_ne_zero,
    (continuous_im.continuousAt.comp c3).eventually (Ioo_mem_nhds (a := -1) (b := 1)
      (by simp only [Function.comp_apply, v3, zero_im]; norm_num)
      (by simp only [Function.comp_apply, v3, zero_im]; norm_num))] with u h1 h2 h3 h4
  refine ⟨h1, h2, ?_⟩
  have hπ := Real.pi_gt_three
  have h5 : exp (u + log (1 - exp (-(u - saddleAngle u))) + log (1 - exp (-(u + saddleAngle u)))) =
      1 := by
    rw [exp_add, exp_add, exp_log (slitPlane_ne_zero h1), exp_log (slitPlane_ne_zero h2)]
    have h6 := exp_saddleAngle_add h3
    have e1 : exp (-(u - saddleAngle u)) = exp (-u) * exp (saddleAngle u) := by
      rw [← exp_add]
      ring_nf
    have e2 : exp (-(u + saddleAngle u)) = exp (-u) * exp (-saddleAngle u) := by
      rw [← exp_add]
      ring_nf
    have e3 : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have e4 : exp (saddleAngle u) * exp (-saddleAngle u) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [e1, e2]
    linear_combination (exp (-u) * exp (saddleAngle u) * exp (-saddleAngle u) -
      exp (saddleAngle u) - exp (-saddleAngle u)) * e3 + exp (-u) * e4 - h6
  have h4' : -1 < (u + log (1 - exp (-(u - saddleAngle u))) +
      log (1 - exp (-(u + saddleAngle u)))).im ∧ (u + log (1 - exp (-(u - saddleAngle u))) +
      log (1 - exp (-(u + saddleAngle u)))).im < 1 := h4
  have h7 := log_exp (show -π < _ by linarith) (show _ ≤ π by linarith [h4'.2])
  rw [h5, log_one] at h7
  exact h7.symm

/-- For `Re u > 0` near the origin `growth` has the derivative `growthSlope`. -/
theorem eventually_hasDerivAt_growth : ∀ᶠ u in 𝓝 (0 : ℂ), 0 < u.re →
    0 < (u + saddleAngle u).re ∧ 0 < (u - saddleAngle u).re ∧
      HasDerivAt growth (growthSlope u) u := by
  obtain ⟨ε, hε, h1⟩ := exists_abs_re_saddleAngle_le
  filter_upwards [eventually_critical, Metric.ball_mem_nhds 0 hε,
    analyticAt_saddleAngle.eventually_analyticAt] with u h2 h3 h4 hu
  have h5 := abs_le.1 (h1 u (mem_ball_zero_iff.1 h3))
  rw [abs_of_pos hu] at h5
  have p1 : 0 < (u + saddleAngle u).re := by
    rw [add_re]
    linarith
  have p2 : 0 < (u - saddleAngle u).re := by
    rw [sub_re]
    linarith
  refine ⟨p1, p2, ?_⟩
  have hφ := h4.differentiableAt.hasDerivAt
  have d1 := (hasDerivAt_expDilog p1).comp u ((hasDerivAt_id u).add hφ)
  have d2 := (hasDerivAt_expDilog p2).comp u ((hasDerivAt_id u).sub hφ)
  refine (((hasDerivAt_id u).mul hφ).add (d1.sub d2)).congr_deriv ?_
  rw [growthSlope]
  simp only [id]
  linear_combination deriv saddleAngle u * h2.2.2

/-- **The potential.** Near the origin there is a holomorphic function with derivative `growthSlope`
and the value `6 i Λ(π/3)` at the origin; for `Re u > 0` it is `u + 2πi` times the rate of the terms
at the saddle. -/
theorem exists_potential : ∃ ε > 0, ∃ G : ℂ → ℂ, (∀ u, ‖u‖ < ε → HasDerivAt G (growthSlope u) u) ∧
    G 0 = ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ) * I ∧
      ∀ u, ‖u‖ < ε → 0 < u.re → G u = growth u := by
  have hg : AnalyticAt ℂ growthSlope 0 := by
    obtain ⟨m1, m2, -⟩ := eventually_critical.self_of_nhds
    have h1 := analyticAt_saddleAngle
    have h2 : AnalyticAt ℂ (fun u : ℂ => u) 0 := analyticAt_id
    exact (h1.add ((analyticAt_const.sub (h2.add h1).neg.cexp).clog m1)).sub
      ((analyticAt_const.sub (h2.sub h1).neg.cexp).clog m2)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.eventually_analyticAt.and eventually_hasDerivAt_growth)
  obtain ⟨G, hG0, hG⟩ := (DifferentiableOn.isExactOn_ball (f := growthSlope) (c := 0) (r := ε)
    fun u hu => (h1 u hu).1.differentiableAt.differentiableWithinAt).with_val_at 0
      (((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ) * I)
  refine ⟨ε, hε, G, fun u hu => hG u (mem_ball_zero_iff.2 hu), hG0, fun u hu hu0 => ?_⟩
  -- the difference is constant on the half-disc
  set D := Metric.ball (0 : ℂ) ε ∩ {w | 0 < w.re} with hD
  have hDo : IsOpen D := Metric.isOpen_ball.inter (isOpen_rightHalfPlane 0)
  have hDc : Convex ℝ D := (convex_ball 0 ε).inter (convex_halfSpace_re_gt 0)
  have hd : ∀ w ∈ D, HasDerivAt (fun w => G w - growth w) 0 w := fun w hw =>
    ((hG w hw.1).sub ((h1 w hw.1).2 hw.2).2.2).congr_deriv (sub_self _)
  have huD : u ∈ D := ⟨mem_ball_zero_iff.2 hu, hu0⟩
  have hconst : ∀ w ∈ D, G w - growth w = G u - growth u := fun w hw =>
    hDo.is_const_of_deriv_eq_zero hDc.isPreconnected
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).deriv)
      hw huD
  -- its limit at the origin is zero
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  have htD : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ∈ D := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hε), self_mem_nhdsWithin] with t h h'
    exact ⟨h, by simpa using h'⟩
  have hφ := (analyticAt_saddleAngle.continuousAt.tendsto).comp ht
  have hp : Tendsto (fun t : ℝ => growth t) (𝓝[>] 0)
      (𝓝 (0 * saddleAngle 0 + (expDilog (0 + saddleAngle 0) - expDilog (0 - saddleAngle 0)))) := by
    refine (ht.mul hφ).add (Tendsto.sub ?_ ?_)
    · refine (continuousOn_expDilog _ ?_).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨ht.add hφ, htD.mono fun t h => ((h1 _ h.1).2 h.2).1.le⟩)
      simp [saddleAngle_zero]
    · refine (continuousOn_expDilog _ ?_).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨ht.sub hφ, htD.mono fun t h => ((h1 _ h.1).2 h.2).2.1.le⟩)
      simp [saddleAngle_zero]
  have hG' : Tendsto (fun t : ℝ => G t) (𝓝[>] 0) (𝓝 (G 0)) :=
    (hG 0 (Metric.mem_ball_self hε)).continuousAt.tendsto.comp ht
  have hlim := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (htD.mono fun t h => (hconst _ h).symm)) (hG'.sub hp)
  have e : 0 * saddleAngle 0 + (expDilog (0 + saddleAngle 0) - expDilog (0 - saddleAngle 0)) =
      G 0 := by
    rw [hG0, zero_mul, zero_add, zero_add, zero_sub, saddleAngle_zero, expDilog_sub,
      show 5 * π / 3 / 2 = π - π / 6 by ring, Hyperbolic.lobachevsky_pi_sub,
      Hyperbolic.lobachevsky_pi_div_six]
    congr 2
    ring
  rw [e, sub_self] at hlim
  exact sub_eq_zero.1 hlim

end ComplementaryLemmas.FigureEight
