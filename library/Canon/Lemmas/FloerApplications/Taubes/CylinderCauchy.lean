/-
Cauchy's formula on the cylinder with the mean over the circle removed.
-/
import Canon.Lemmas.FloerApplications.Taubes.PeriodicFields
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cauchy's formula on the cylinder

For `w = exp (2π (s + i t))` the kernel `w / (w - 1)`, less one for positive `s`, decays on both
sides of the circle `s = 0` and is holomorphic off the origin.  Paired with a smooth function `u`
on the circle at `s` it has the derivative given by `∂ₛ u + i ∂ₜ u` and jumps by `mean - u` at
`s = 0`, so a value of `u` differs from the mean on its circle by at most the integral of
`∂ₛ u + i ∂ₜ u` against the kernel.

## Main results

* `FarFloer.Taubes.integral_norm_cauchyKernel_le`: the kernel on a circle.
* `FarFloer.Taubes.norm_sub_mode_le`: the formula as an inequality.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

/-- The Cauchy-Riemann derivative `∂ₛ u + i ∂ₜ u`. -/
def dbarField (u : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  timeDerivative u s t + Complex.I * circleDerivative u s t

/-- The number `exp (-2π (x + i t))`. -/
def phase (x t : ℝ) : ℂ :=
  Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I))

/-- The kernel. -/
def cauchyKernel (x t : ℝ) : ℂ :=
  if 0 < x then phase x t / (1 - phase x t) else -(phase (-x) (-t) / (1 - phase (-x) (-t)))

theorem norm_phase (x t : ℝ) : ‖phase x t‖ = Real.exp (-(2 * Real.pi * x)) := by
  rw [phase, Complex.norm_exp]
  simp

theorem re_phase (x t : ℝ) :
    (phase x t).re = Real.exp (-(2 * Real.pi * x)) * Real.cos (2 * Real.pi * t) := by
  rw [phase, Complex.exp_re]
  simp

theorem phase_add_one (x t : ℝ) : phase x (t + 1) = phase x t := by
  rw [phase, phase, show -((2 * Real.pi : ℝ) : ℂ) * ((x : ℂ) + ((t + 1 : ℝ) : ℂ) * Complex.I) =
    -((2 * Real.pi : ℝ) : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I) + -(2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_neg (2 * Real.pi * Complex.I),
    Complex.exp_two_pi_mul_I, inv_one, mul_one]

theorem one_sub_phase_ne_zero {x : ℝ} (hx : 0 < x) (t : ℝ) : 1 - phase x t ≠ 0 := by
  refine sub_ne_zero.2 fun h => ?_
  have := congrArg norm h
  rw [norm_one, norm_phase] at this
  exact (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])).ne this.symm

/-- Near the origin of the cylinder the denominator is at least the distance from it. -/
theorem le_norm_one_sub_phase {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.exp (-(2 * Real.pi)) * (min x 1 + min t (1 - t)) ≤ ‖1 - phase x t‖ := by
  set r := Real.exp (-(2 * Real.pi * x)) with hr
  set c := Real.exp (-(2 * Real.pi))
  set d := min t (1 - t)
  have hπ := Real.pi_gt_three
  have hd : 0 ≤ d ∧ d ≤ 1 / 2 := ⟨le_min ht.1 (by linarith [ht.2]), by
    rcases le_total t (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)⟩
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hlin : 1 - r ≤ ‖1 - phase x t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (phase x t)
    rwa [norm_one, norm_phase] at this
  have hc2 : c ≤ 1 / 4 := by
    rw [show c = (Real.exp (2 * Real.pi))⁻¹ from Real.exp_neg _, one_div]
    refine inv_anti₀ (by norm_num) ?_
    linarith [Real.add_one_le_exp (2 * Real.pi)]
  rcases le_total 1 x with h | h
  · rw [min_eq_right h]
    have h2 : r ≤ c := Real.exp_le_exp.2 (by nlinarith)
    nlinarith [Real.exp_pos (-(2 * Real.pi))]
  · rw [min_eq_left h]
    have h2 : c ≤ r := Real.exp_le_exp.2 (by nlinarith)
    have h3 : 2 * Real.pi * x * r ≤ 1 - r := by
      have h5 := Real.add_one_le_exp (2 * Real.pi * x)
      have h6 : r * Real.exp (2 * Real.pi * x) = 1 := by
        rw [hr, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(2 * Real.pi * x))]
    have hsin : 2 * d ≤ Real.sin (Real.pi * t) := by
      have key : Real.sin (Real.pi * t) = Real.sin (Real.pi * d) := by
        rcases le_total t (1 - t) with h' | h'
        · rw [show d = t from min_eq_left h']
        · rw [show d = 1 - t from min_eq_right h', show Real.pi * (1 - t) = Real.pi - Real.pi * t by
            ring, Real.sin_pi_sub]
      rw [key]
      refine le_trans (le_of_eq ?_) (Real.mul_le_sin (by nlinarith : (0 : ℝ) ≤ Real.pi * d)
        (by nlinarith))
      field_simp
    have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have h1 := Real.cos_two_mul (Real.pi * t)
      have h2' := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, h1]
      linarith
    have hsq : ‖1 - phase x t‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
      have e := norm_phase x t
      rw [Complex.norm_def, ← hr] at e
      have e2 : Complex.normSq (phase x t) = r ^ 2 := by
        rw [← e, Real.sq_sqrt (Complex.normSq_nonneg _)]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, e2, Complex.normSq_one]
      simp only [one_mul, Complex.conj_re, re_phase, ← hr, hcos]
      ring
    have hc : 0 < c := Real.exp_pos _
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq]
    have h7 : (c * x) ^ 2 * 4 ≤ (1 - r) ^ 2 := by
      have h8 : 2 * (c * x) ≤ 1 - r := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hx.le, mul_nonneg hx.le (Real.exp_pos (-(2 * Real.pi * x))).le]
      nlinarith [mul_pos hc hx]
    have h9 : (c * d) ^ 2 * 4 ≤ 4 * r * Real.sin (Real.pi * t) ^ 2 := by
      have h10 : c ^ 2 * (4 * d ^ 2) ≤ r * Real.sin (Real.pi * t) ^ 2 := by
        refine mul_le_mul (by nlinarith) (by nlinarith [hd.1]) (by positivity) (by positivity)
      nlinarith
    nlinarith [sq_nonneg (c * x - c * d)]

/-- The kernel off the circle. -/
theorem norm_cauchyKernel_le {x : ℝ} (hx : x ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖cauchyKernel x t‖ ≤ Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * |x|)) /
      (min |x| 1 + min t (1 - t)) := by
  have key : ∀ y, 0 < y → ∀ τ ∈ Icc (0 : ℝ) 1, ‖phase y τ / (1 - phase y τ)‖ ≤
      Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * y)) / (min y 1 + min τ (1 - τ)) := by
    intro y hy τ hτ
    have hp : 0 < min y 1 + min τ (1 - τ) :=
      add_pos_of_pos_of_nonneg (lt_min hy one_pos) (le_min hτ.1 (by linarith [hτ.2]))
    rw [norm_div, norm_phase]
    refine (div_le_div_of_nonneg_left (Real.exp_pos _).le
      (mul_pos (Real.exp_pos _) hp) (le_norm_one_sub_phase hy hτ)).trans_eq ?_
    rw [Real.exp_neg (2 * Real.pi)]
    field_simp
  unfold cauchyKernel
  split_ifs with h
  · rw [abs_of_pos h]
    exact key x h t ht
  · have h' : x < 0 := lt_of_le_of_ne (not_lt.1 h) hx
    have e : phase (-x) (-t) = phase (-x) (1 - t) := by
      rw [← phase_add_one (-x) (-t), neg_add_eq_sub]
    rw [norm_neg, abs_of_neg h', e, min_comm t (1 - t)]
    simpa using key (-x) (neg_pos.2 h') (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Away from the circle the kernel is small. -/
theorem norm_cauchyKernel_le_of_le {η x : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hx : η ≤ |x|) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖cauchyKernel x t‖ ≤ Real.exp (2 * Real.pi) / η * Real.exp (-(2 * Real.pi * |x|)) := by
  refine (norm_cauchyKernel_le (fun h => by rw [h, abs_zero] at hx; linarith) ht).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hη
    ((le_min hx hη1).trans (le_add_of_nonneg_right (le_min ht.1 (by linarith [ht.2]))))

/-- The kernel on a circle off the origin. -/
theorem continuous_cauchyKernel {x : ℝ} (hx : x ≠ 0) : Continuous (cauchyKernel x) := by
  have hp : ∀ y : ℝ, Continuous (phase y) := fun y => by unfold phase; fun_prop
  unfold cauchyKernel
  split_ifs with h
  · exact (hp x).div (continuous_const.sub (hp x)) (one_sub_phase_ne_zero h)
  · exact (((hp (-x)).comp continuous_neg).div (continuous_const.sub ((hp (-x)).comp
      continuous_neg)) fun t =>
        one_sub_phase_ne_zero (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hx)) (-t)).neg

theorem cauchyKernel_add_one (x t : ℝ) : cauchyKernel x (t + 1) = cauchyKernel x t := by
  have e : phase (-x) (-(t + 1)) = phase (-x) (-t) := by
    rw [← phase_add_one (-x) (-(t + 1)), neg_add_rev, neg_add_cancel_comm]
  simp only [cauchyKernel, phase_add_one, e]

/-- The mass of the kernel on a circle. -/
theorem integral_norm_cauchyKernel_le {x : ℝ} (hx : x ≠ 0) :
    ∫ t in (0 : ℝ)..1, ‖cauchyKernel x t‖ ≤
      4 * Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * |x|)) / Real.sqrt (min |x| 1) := by
  set m := min |x| 1
  set K := Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * |x|))
  have hm : 0 < m := lt_min (abs_pos.2 hx) one_pos
  have hK : 0 ≤ K := by positivity
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < m + min t (1 - t) := fun t ht =>
    add_pos_of_pos_of_nonneg hm (le_min ht.1 (by linarith [ht.2]))
  have hi : IntervalIntegrable (fun t => K / (m + min t (1 - t))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) fun t ht => (hpos t ht).ne'
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((continuous_cauchyKernel hx).norm.intervalIntegrable _ _) hi
    fun t ht => norm_cauchyKernel_le hx ht).trans ?_
  have half : ∀ t ∈ Icc (0 : ℝ) (1 / 2), min t (1 - t) = t := fun t ht =>
    min_eq_left (by linarith [ht.2])
  have half' : ∀ t ∈ Icc (1 / 2 : ℝ) 1, min t (1 - t) = 1 - t := fun t ht =>
    min_eq_right (by linarith [ht.1])
  have h1 : ∫ t in (0 : ℝ)..1 / 2, K / (m + min t (1 - t)) =
      K * Real.log (m + 1 / 2) - K * Real.log m := by
    rw [intervalIntegral.integral_congr (g := fun t => K / (m + t)) fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      rw [half t ht]]
    have hne : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), m + t ≠ 0 := fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => K * Real.log (m + t))
      (fun t ht => ((((hasDerivAt_id t).const_add m).log (hne t ht)).const_mul K).congr_deriv
        (show K * (1 / (m + t)) = K / (m + t) by ring))
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.div (continuousOn_const.add continuousOn_id) hne))]
    simp
  have h2 : ∫ t in (1 / 2 : ℝ)..1, K / (m + min t (1 - t)) =
      K * Real.log (m + 1 / 2) - K * Real.log m := by
    rw [intervalIntegral.integral_congr (g := fun t => K / (m + (1 - t))) fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      rw [half' t ht],
      intervalIntegral.integral_comp_sub_left (fun t => K / (m + t))]
    rw [← h1, sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact (intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      rw [half t ht]).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hi.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by norm_num)))
    (hi.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (by norm_num))), h1, h2]
  have hlog : Real.log (m + 1 / 2) - Real.log m ≤ 2 / Real.sqrt m := by
    have hq : 0 < Real.sqrt ((m + 1 / 2) / m) := Real.sqrt_pos.2 (by positivity)
    have h3 := Real.log_le_sub_one_of_pos hq
    rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) hm.ne'] at h3
    have h4 : Real.sqrt ((m + 1 / 2) / m) ≤ 1 + 1 / Real.sqrt m := by
      rw [Real.sqrt_le_left (by positivity), add_div, div_self hm.ne', add_sq, one_pow, div_pow,
        one_pow, Real.sq_sqrt hm.le, div_div, one_div, one_div]
      have : 0 < (Real.sqrt m)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hm)
      have : (2 * m)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (by linarith)
      rw [one_div] at *
      linarith
    have e : (2 : ℝ) / Real.sqrt m = 2 * (1 / Real.sqrt m) := by ring
    linarith
  refine le_trans ?_ (le_of_eq (show K * (2 * (2 / Real.sqrt m)) = _ by
    simp only [K]; ring))
  nlinarith [mul_le_mul_of_nonneg_left hlog hK]

/-- The kernel has no mean on a circle. -/
theorem integral_cauchyKernel {x : ℝ} (hx : x ≠ 0) :
    ∫ t in (0 : ℝ)..1, cauchyKernel x t = 0 := by
  have key : ∀ y, 0 < y → ∫ t in (0 : ℝ)..1, phase y t / (1 - phase y t) = 0 := fun y hy => by
    have hd : ∀ t, HasDerivAt (fun t => Complex.log (1 - phase y t) / (2 * Real.pi * Complex.I))
        (phase y t / (1 - phase y t)) t := fun t => by
      have hp : HasDerivAt (phase y) (phase y t * (-(2 * Real.pi * Complex.I))) t := by
        have h := (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (y : ℂ)).const_mul
          (-((2 * Real.pi : ℝ) : ℂ))
        refine h.cexp.congr_deriv ?_
        simp [phase]
      have hs : 1 - phase y t ∈ Complex.slitPlane := by
        left
        have h1 : (phase y t).re ≤ ‖phase y t‖ := Complex.re_le_norm _
        rw [norm_phase] at h1
        have h2 : Real.exp (-(2 * Real.pi * y)) < 1 :=
          Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      refine ((hp.const_sub 1).clog_real hs |>.div_const _).congr_deriv ?_
      field_simp
    have hc : Continuous fun t => phase y t / (1 - phase y t) :=
      (continuous_cauchyKernel hy.ne').congr fun t => by simp [cauchyKernel, hy]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _), show phase y 1 = phase y 0 by simpa using phase_add_one y 0,
      sub_self]
  unfold cauchyKernel
  split_ifs with h
  · exact key x h
  · have h' : 0 < -x := neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hx)
    have := key (-x) h'
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg fun t => phase (-x) t / (1 - phase (-x) t), neg_eq_zero,
      neg_zero]
    have e := (show Function.Periodic (fun t => phase (-x) t / (1 - phase (-x) t)) 1 from
      fun t => by simp only [phase_add_one]).intervalIntegral_add_eq (-1) 0
    simpa [this] using e

/-! ### The pairing -/

variable {u : ℝ → ℝ → ℂ}

/-- The pairing of the field with the kernel about `(σ, 0)` on the circle at `s`. -/
def cauchyPairing (u : ℝ → ℝ → ℂ) (σ s : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, u s t * cauchyKernel (s - σ) t

theorem norm_cauchyPairing_le (hu : IsPeriodicField u) {σ s M : ℝ} (hs : s ≠ σ)
    (hM : ∀ t, ‖u s t‖ ≤ M) :
    ‖cauchyPairing u σ s‖ ≤ M * (4 * Real.exp (2 * Real.pi) *
      Real.exp (-(2 * Real.pi * |s - σ|)) / Real.sqrt (min |s - σ| 1)) := by
  have hc := continuous_cauchyKernel (sub_ne_zero.2 hs)
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on zero_le_one
    (((hu.continuous_right s).mul hc).norm.intervalIntegrable _ _)
    ((hc.norm.intervalIntegrable _ _).const_mul M) fun t _ => ?_).trans ?_
  · simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_cauchyKernel_le (sub_ne_zero.2 hs))
      ((norm_nonneg _).trans (hM 0))

/-- The kernel on one side, for `e = 1` or `e = -1`. -/
def sideKernel (e σ x t : ℝ) : ℂ :=
  (e : ℂ) * (phase (e * (x - σ)) (e * t) / (1 - phase (e * (x - σ)) (e * t)))

/-- The common factor of the derivatives of the kernel on one side. -/
def sideKernelDeriv (e σ x t : ℝ) : ℂ :=
  -((2 * Real.pi : ℝ) : ℂ) *
    (phase (e * (x - σ)) (e * t) / (1 - phase (e * (x - σ)) (e * t)) ^ 2)

/-- On a side the kernel is holomorphic. -/
theorem hasDerivAt_sideKernel {e σ x t : ℝ} (he : e * e = 1) (hx : 0 < e * (x - σ)) :
    HasDerivAt (fun y => sideKernel e σ y t) (sideKernelDeriv e σ x t) x ∧
      HasDerivAt (sideKernel e σ x) (Complex.I * sideKernelDeriv e σ x t) t := by
  have he2 : (e : ℂ) * e = 1 := by exact_mod_cast he
  have hne := one_sub_phase_ne_zero hx (e * t)
  have hfrac : ∀ {g : ℝ → ℂ} {g' : ℂ} {r : ℝ}, HasDerivAt g g' r → 1 - g r ≠ 0 →
      HasDerivAt (fun y => (e : ℂ) * (g y / (1 - g y))) ((e : ℂ) * g' / (1 - g r) ^ 2) r :=
    fun {g g' r} hg h => ((hg.fun_div (hg.const_sub 1) h).const_mul _).congr_deriv (by ring)
  constructor
  · have hz : HasDerivAt (fun y => phase (e * (y - σ)) (e * t))
        (-((2 * Real.pi : ℝ) : ℂ) * e * phase (e * (x - σ)) (e * t)) x := by
      have h := ((((hasDerivAt_id x).sub_const σ).const_mul e).ofReal_comp.add_const
        (((e * t : ℝ) : ℂ) * Complex.I)).const_mul (-((2 * Real.pi : ℝ) : ℂ))
      refine h.cexp.congr_deriv ?_
      simp [phase]
      ring
    refine (hfrac hz hne).congr_deriv ?_
    simp only [sideKernelDeriv]
    linear_combination (-((2 * Real.pi : ℝ) : ℂ) * phase (e * (x - σ)) (e * t) /
      (1 - phase (e * (x - σ)) (e * t)) ^ 2) * he2
  · have hz : HasDerivAt (fun τ => phase (e * (x - σ)) (e * τ))
        (-((2 * Real.pi : ℝ) : ℂ) * e * Complex.I * phase (e * (x - σ)) (e * t)) t := by
      have h := (((((hasDerivAt_id t).const_mul e).ofReal_comp).mul_const Complex.I).const_add
        ((e * (x - σ) : ℝ) : ℂ)).const_mul (-((2 * Real.pi : ℝ) : ℂ))
      refine h.cexp.congr_deriv ?_
      simp [phase]
      ring
    refine (hfrac hz hne).congr_deriv ?_
    simp only [sideKernelDeriv]
    linear_combination (-((2 * Real.pi : ℝ) : ℂ) * Complex.I * phase (e * (x - σ)) (e * t) /
      (1 - phase (e * (x - σ)) (e * t)) ^ 2) * he2

/-- The derivative of the pairing is that of `∂ₛ u + i ∂ₜ u`. -/
theorem hasDerivAt_cauchyPairing (hu : IsPeriodicField u) {σ s : ℝ} (hs : s ≠ σ) :
    HasDerivAt (cauchyPairing u σ)
      (∫ t in (0 : ℝ)..1, dbarField u s t * cauchyKernel (s - σ) t) s := by
  -- one smooth expression of the kernel near `s`
  set e : ℝ := if σ < s then 1 else -1 with he
  have he1 : ∀ {x : ℝ}, x ∈ Metric.closedBall s (|s - σ| / 2) → 0 < e * (x - σ) := fun {x} hx => by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    simp only [he]
    split_ifs with h
    · rw [abs_of_pos (sub_pos.2 h)] at hx; linarith
    · have h' := lt_of_le_of_ne (not_lt.1 h) hs
      rw [abs_of_neg (sub_neg.2 h')] at hx; linarith
  obtain ⟨K, hKdef⟩ : ∃ K, K = sideKernel e σ := ⟨_, rfl⟩
  obtain ⟨K', hK'def⟩ : ∃ K, K = sideKernelDeriv e σ := ⟨_, rfl⟩
  have hK : ∀ {x : ℝ}, x ∈ Metric.closedBall s (|s - σ| / 2) → ∀ t,
      cauchyKernel (x - σ) t = K x t := fun {x} hx t => by
    have h1 := he1 hx
    by_cases h : σ < s
    · simp only [he, if_pos h, one_mul] at h1
      simp [cauchyKernel, h1, hKdef, sideKernel, he, h]
    · simp only [he, if_neg h, neg_mul, one_mul, neg_pos] at h1
      simp [cauchyKernel, not_lt.2 h1.le, hKdef, sideKernel, he, h]
  have he3 : e * e = 1 := by simp only [he]; split_ifs <;> simp
  have hd1 : ∀ x ∈ Metric.closedBall s (|s - σ| / 2), ∀ t,
      HasDerivAt (fun y => K y t) (K' x t) x :=
    fun x hx t => by rw [hKdef, hK'def]; exact (hasDerivAt_sideKernel he3 (he1 hx)).1
  have hd2 : ∀ t, HasDerivAt (K s) (Complex.I * K' s t) t := fun t => by
    rw [hKdef, hK'def]
    exact (hasDerivAt_sideKernel he3 (he1 (Metric.mem_closedBall_self (by positivity)))).2
  have hs0 : 0 < |s - σ| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hs))
  have hcK : ContinuousOn (fun q : ℝ × ℝ => K q.1 q.2) (Metric.closedBall s (|s - σ| / 2) ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × ℝ => K' q.1 q.2) (Metric.closedBall s (|s - σ| / 2) ×ˢ univ) := by
    have hp : Continuous fun q : ℝ × ℝ => phase (e * (q.1 - σ)) (e * q.2) := by
      simp only [phase]
      fun_prop
    have h1 : ∀ q : ℝ × ℝ, q ∈ Metric.closedBall s (|s - σ| / 2) ×ˢ (univ : Set ℝ) →
        1 - phase (e * (q.1 - σ)) (e * q.2) ≠ 0 := fun q hq => one_sub_phase_ne_zero (he1 hq.1) _
    rw [hKdef, hK'def]
    exact ⟨continuousOn_const.mul (hp.continuousOn.div (continuousOn_const.sub hp.continuousOn) h1),
      continuousOn_const.mul (hp.continuousOn.div ((continuousOn_const.sub hp.continuousOn).pow 2)
        fun q hq => pow_ne_zero 2 (h1 q hq))⟩
  have hprod : ContinuousOn
      (fun q : ℝ × ℝ => timeDerivative u q.1 q.2 * K q.1 q.2 + u q.1 q.2 * K' q.1 q.2)
      (Metric.closedBall s (|s - σ| / 2) ×ˢ univ) :=
    (hu.timeDerivative.continuous.continuousOn.mul hcK.1).add
      (hu.continuous.continuousOn.mul hcK.2)
  have hcomp : IsCompact (Metric.closedBall s (|s - σ| / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : Metric.closedBall s (|s - σ| / 2) ×ˢ Icc (0 : ℝ) 1 ⊆
      Metric.closedBall s (|s - σ| / 2) ×ˢ (univ : Set ℝ) :=
    prod_mono subset_rfl (subset_univ _)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hprod.mono hsub)
  have hsmem : s ∈ Metric.closedBall s (|s - σ| / 2) := Metric.mem_closedBall_self hs0.le
  have hKs : Continuous (K s) := continuous_iff_continuousAt.2 fun t => (hd2 t).continuousAt
  have hK's : Continuous (K' s) := hcK.2.comp_continuous (Continuous.prodMk_right s)
    fun t => ⟨hsmem, mem_univ t⟩
  have hmeas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (fun t => u x t * K x t)
      (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [Metric.closedBall_mem_nhds s hs0] with x hx
    exact ((hu.continuous_right x).mul (hcK.1.comp_continuous (Continuous.prodMk_right x)
      fun t => ⟨hx, mem_univ t⟩)).aestronglyMeasurable
  have hint : IntervalIntegrable (fun t => u s t * K s t) volume 0 1 :=
    ((hu.continuous_right s).mul hKs).intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (fun t => timeDerivative u s t * K s t + u s t * K' s t)
      (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (((hu.timeDerivative.continuous_right s).mul hKs).add
      ((hu.continuous_right s).mul hK's)).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ Metric.closedBall s (|s - σ| / 2),
      ‖timeDerivative u x t * K x t + u x t * K' x t‖ ≤ C :=
    Eventually.of_forall fun t ht x hx => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hC (x, t) ⟨hx, ht.1.le, ht.2⟩
  have hdiff : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ Metric.closedBall s (|s - σ| / 2),
      HasDerivAt (fun y => u y t * K y t)
        (timeDerivative u x t * K x t + u x t * K' x t) x :=
    Eventually.of_forall fun t _ x hx => by
      have h1 : HasDerivAt (fun y => u y t) (timeDerivative u x t) x :=
        (hu.hasDerivAt_fst x t).differentiableAt.hasDerivAt
      exact h1.fun_mul (hd1 x hx t)
  have hder : HasDerivAt (fun y => ∫ t in (0 : ℝ)..1, u y t * K y t)
      (∫ t in (0 : ℝ)..1, timeDerivative u s t * K s t + u s t * K' s t) s :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y t => u y t * K y t)
      (F' := fun y t => timeDerivative u y t * K y t + u y t * K' y t) (bound := fun _ => C)
      (Metric.closedBall_mem_nhds s hs0) hmeas hint hmeas' hbound intervalIntegrable_const
      hdiff).2
  have hev : cauchyPairing u σ =ᶠ[𝓝 s] fun y => ∫ t in (0 : ℝ)..1, u y t * K y t := by
    filter_upwards [Metric.closedBall_mem_nhds s hs0] with y hy
    simp only [cauchyPairing, hK hy]
  refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [hK hsmem]
  -- integrate by parts along the circle
  have hparts : ∫ t in (0 : ℝ)..1,
      Complex.I * circleDerivative u s t * K s t - u s t * K' s t = 0 := by
    have hd : ∀ t, HasDerivAt (fun t => Complex.I * (u s t * K s t))
        (Complex.I * circleDerivative u s t * K s t - u s t * K' s t) t := fun t =>
      (((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.fun_mul (hd2 t)).const_mul
        Complex.I).congr_deriv (by
          simp only [circleDerivative]
          linear_combination (u s t * K' s t) * Complex.I_mul_I)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((((continuous_const.mul (hu.circleDerivative.continuous_right s)).mul hKs).sub
        ((hu.continuous_right s).mul hK's)).intervalIntegrable _ _)]
    have hp : K s 1 = K s 0 := by
      rw [← hK hsmem, ← hK hsmem]; simpa using cauchyKernel_add_one (s - σ) 0
    rw [show u s 1 = u s 0 by simpa using hu.periodic s 0, hp, sub_self]
  have i1 : IntervalIntegrable
      (fun t => timeDerivative u s t * K s t + u s t * K' s t) volume 0 1 :=
    (((hu.timeDerivative.continuous_right s).mul hKs).add
      ((hu.continuous_right s).mul hK's)).intervalIntegrable _ _
  have i2 : IntervalIntegrable
      (fun t => Complex.I * circleDerivative u s t * K s t - u s t * K' s t) volume 0 1 :=
    (((continuous_const.mul (hu.circleDerivative.continuous_right s)).mul hKs).sub
      ((hu.continuous_right s).mul hK's)).intervalIntegrable _ _
  conv_lhs => rw [← add_zero (∫ t in (0 : ℝ)..1, _), ← hparts,
    ← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [dbarField]
  ring

/-- The jump of the pairing. -/
theorem tendsto_cauchyPairing_jump (hu : IsPeriodicField u) (σ : ℝ) :
    Tendsto (fun ε => cauchyPairing u σ (σ - ε) - cauchyPairing u σ (σ + ε)) (𝓝[>] 0)
      (𝓝 (mode u 0 σ - u σ 0)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ x ∈ Icc (σ - 1) (σ + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u x t - u σ 0‖ ≤ L * (|x - σ| + min t (1 - t)) := by
    obtain ⟨L, hL⟩ := (hu.smooth.of_le (m := 1) (by simp)).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_Icc (σ - 1, (0 : ℝ)) (σ + 1, (1 : ℝ))) isCompact_Icc
    refine ⟨L, fun x hx t ht => ?_⟩
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, (σ, τ) ∈ Icc (σ - 1, (0 : ℝ)) (σ + 1, (1 : ℝ)) := fun τ hτ =>
      ⟨⟨by linarith, hτ.1⟩, ⟨by linarith, hτ.2⟩⟩
    have hx' : (x, t) ∈ Icc (σ - 1, (0 : ℝ)) (σ + 1, (1 : ℝ)) := ⟨⟨hx.1, ht.1⟩, hx.2, ht.2⟩
    have hend : ∀ τ ∈ Icc (0 : ℝ) 1, u σ τ = u σ 0 →
        ‖u x t - u σ 0‖ ≤ L * (|x - σ| + |t - τ|) := fun τ hτ e => by
      have h := hL.dist_le_mul _ hx' _ (hmem τ hτ)
      rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
      simp only [e] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
        L.coe_nonneg)
    rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]
      simpa [abs_of_nonneg ht.1] using hend 0 ⟨le_rfl, zero_le_one⟩ rfl
    · rw [min_eq_right h]
      have h2 : u σ 1 = u σ 0 := by simpa using hu.periodic σ 0
      simpa [abs_sub_comm t 1, abs_of_nonneg (sub_nonneg.2 ht.2)] using
        hend 1 ⟨zero_le_one, le_rfl⟩ h2
  let F : ℝ → ℝ → ℂ := fun ε t => (u (σ - ε) t - u σ 0) * cauchyKernel (-ε) t -
    (u (σ + ε) t - u σ 0) * cauchyKernel ε t
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (one_pos (α := ℝ)))]
      with ε h1 h2 using ⟨h1, h2⟩
  have hlim : Tendsto (fun ε => ∫ t in (0 : ℝ)..1, F ε t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, u σ t - u σ 0)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * |L| * Real.exp (2 * Real.pi)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hsmall] with ε hε
      exact (((hu.continuous_right _).sub continuous_const).mul
        (continuous_cauchyKernel (neg_ne_zero.2 hε.1.ne'))).sub
          (((hu.continuous_right _).sub continuous_const).mul
            (continuous_cauchyKernel hε.1.ne')) |>.aestronglyMeasurable
    · filter_upwards [hsmall] with ε hε
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hd : 0 < ε + min t (1 - t) :=
        add_pos_of_pos_of_nonneg hε.1 (le_min ht'.1 (by linarith [ht'.2]))
      have hb : ∀ x ∈ Icc (σ - 1) (σ + 1), |x - σ| = ε → ∀ y, |y| = ε →
          ‖(u x t - u σ 0) * cauchyKernel y t‖ ≤ |L| * Real.exp (2 * Real.pi) := by
        intro x hx hxe y hy
        have h1 := norm_cauchyKernel_le (x := y) (by rintro rfl; simp at hy; linarith) ht'
        rw [hy, min_eq_left hε.2] at h1
        have h2 := (hL x hx t ht').trans (mul_le_mul_of_nonneg_right (le_abs_self L)
          (by rw [hxe]; exact hd.le))
        rw [hxe] at h2
        rw [norm_mul]
        refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans ?_
        rw [mul_assoc, mul_div_cancel₀ _ hd.ne']
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
          (abs_nonneg L)
        exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, hε.1])
      refine (norm_sub_le _ _).trans ((add_le_add
        (hb (σ - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩ (by simp [abs_of_pos hε.1]) (-ε)
          (by simp [abs_of_pos hε.1]))
        (hb (σ + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩ (by simp [abs_of_pos hε.1]) ε
          (abs_of_pos hε.1))).trans_eq (by ring))
    · have hae : ∀ᵐ t : ℝ, t ≠ 1 := Measure.ae_ne volume 1
      filter_upwards [hae] with t ht1 ht
      rw [uIoc_of_le zero_le_one] at ht
      have hne : 1 - phase 0 t ≠ 0 := by
        refine sub_ne_zero.2 fun h => ?_
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h.symm
        have := congrArg Complex.im hn
        simp at this
        have ht' : t = -n := by nlinarith [Real.pi_pos]
        have h0 : -1 < n := by
          exact_mod_cast (by linarith [ht.1, lt_of_le_of_ne ht.2 ht1] : (-1 : ℝ) < n)
        have h1 : n < 0 := by exact_mod_cast (by linarith [ht.1] : (n : ℝ) < 0)
        omega
      let G : ℝ → ℂ := fun ε => (u (σ - ε) t - u σ 0) * -(phase ε (-t) / (1 - phase ε (-t))) -
        (u (σ + ε) t - u σ 0) * (phase ε t / (1 - phase ε t))
      have hneg : phase 0 (-t) = (phase 0 t)⁻¹ := by
        rw [phase, phase, ← Complex.exp_neg]; push_cast; ring_nf
      have hz : phase 0 t ≠ 0 := Complex.exp_ne_zero _
      have hne' : 1 - phase 0 (-t) ≠ 0 := by
        rw [hneg, sub_ne_zero]
        exact fun h => sub_ne_zero.1 hne (inv_eq_one.1 h.symm).symm
      have hG : ContinuousAt G 0 := by
        have hp : ∀ τ : ℝ, Continuous fun ε => phase ε τ := fun τ => by unfold phase; fun_prop
        have hu1 : Continuous fun ε => u (σ - ε) t :=
          hu.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
        have hu2 : Continuous fun ε => u (σ + ε) t :=
          hu.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)
        exact ((hu1.continuousAt.sub continuousAt_const).mul (((hp (-t)).continuousAt.div
          (continuousAt_const.sub (hp (-t)).continuousAt) hne').neg)).sub
          ((hu2.continuousAt.sub continuousAt_const).mul ((hp t).continuousAt.div
            (continuousAt_const.sub (hp t).continuousAt) hne))
      have hG0 : G 0 = u σ t - u σ 0 := by
        simp only [G, sub_zero, add_zero, hneg]
        have : phase 0 t - 1 ≠ 0 := fun h => hne (by linear_combination -h)
        field_simp
        ring
      refine (hG0 ▸ hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hsmall] with ε hε
      simp [F, G, cauchyKernel, hε.1, not_lt.2 hε.1.le]
  have hm : ∫ t in (0 : ℝ)..1, u σ t - u σ 0 = mode u 0 σ - u σ 0 := by
    rw [intervalIntegral.integral_sub ((hu.continuous_right σ).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, mode]
    simp [character]
  refine (hm ▸ hlim).congr' ?_
  filter_upwards [hsmall] with ε hε
  have e : ∀ y (x : ℝ), x ≠ 0 → ∫ t in (0 : ℝ)..1, (u y t - u σ 0) * cauchyKernel x t =
      ∫ t in (0 : ℝ)..1, u y t * cauchyKernel x t := fun y x hx => by
    have i1 : IntervalIntegrable (fun t => u y t * cauchyKernel x t) volume 0 1 :=
      ((hu.continuous_right y).mul (continuous_cauchyKernel hx)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => u σ 0 * cauchyKernel x t) volume 0 1 :=
      (continuous_const.mul (continuous_cauchyKernel hx)).intervalIntegrable _ _
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      integral_cauchyKernel hx, mul_zero, sub_zero]
  have h1 : -ε ≠ 0 := neg_ne_zero.2 hε.1.ne'
  have i : ∀ y (x : ℝ), x ≠ 0 →
      IntervalIntegrable (fun t => (u y t - u σ 0) * cauchyKernel x t) volume 0 1 := fun y x hx =>
    (((hu.continuous_right y).sub continuous_const).mul
      (continuous_cauchyKernel hx)).intervalIntegrable _ _
  simp only [F]
  rw [intervalIntegral.integral_sub (i _ _ h1) (i _ _ hε.1.ne'), e _ _ h1, e _ _ hε.1.ne',
    cauchyPairing, cauchyPairing, sub_sub_cancel_left, add_sub_cancel_left]

/-- **Cauchy's formula**: a value differs from the mean on its circle by at most the pairings at
the ends and the integral of `∂ₛ u + i ∂ₜ u` against the kernel. -/
theorem norm_sub_mode_le (hu : IsPeriodicField u) {σ a b N : ℝ} (ha : a < σ) (hb : σ < b)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ {s | s ≠ σ})
    (hφ' : ∀ s ∈ Icc a b, s ≠ σ →
      ∫ t in (0 : ℝ)..1, ‖dbarField u s t‖ * ‖cauchyKernel (s - σ) t‖ ≤ φ s)
    (hN : ∀ c d, a ≤ c → c ≤ d → d ≤ b → σ ∉ Icc c d → ∫ s in c..d, φ s ≤ N) :
    ‖u σ 0 - mode u 0 σ‖ ≤ ‖cauchyPairing u σ a‖ + ‖cauchyPairing u σ b‖ + 2 * N := by
  have key : ∀ c d, a ≤ c → c ≤ d → d ≤ b → σ ∉ Icc c d →
      ‖cauchyPairing u σ d - cauchyPairing u σ c‖ ≤ N := fun c d hac hcd hdb hσ => by
    have hne : ∀ x ∈ Icc c d, x ≠ σ := fun x hx h => hσ (h ▸ hx)
    have hsub : ContinuousOn φ (Icc c d) := hφ.mono fun x hx => hne x hx
    have hi : IntegrableOn φ (Icc c d) := hsub.integrableOn_compact isCompact_Icc
    refine le_trans ?_ (hN c d hac hcd hdb hσ)
    have hB : ∀ x ∈ Ico c d,
        HasDerivWithinAt (fun y => ∫ s in c..y, φ s) (φ x) (Ici x) x := fun x hx => by
      refine intervalIntegral.integral_hasDerivWithinAt_right
        ((hsub.mono ?_).intervalIntegrable) ?_ ?_
      · rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2.le
      · exact ⟨Ioo x d, Ioo_mem_nhdsGT hx.2, (hsub.mono fun y hy =>
          ⟨hx.1.trans hy.1.le, hy.2.le⟩).aestronglyMeasurable measurableSet_Ioo⟩
      · exact (hsub x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ico_mem_nhdsGE hx.2) fun y hy => ⟨hx.1.trans hy.1, hy.2.le⟩)
          |>.mono Ioi_subset_Ici_self
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun y => cauchyPairing u σ y - cauchyPairing u σ c)
      (fun x hx => ((hasDerivAt_cauchyPairing hu (hne x hx)).continuousAt.sub
        continuousAt_const).continuousWithinAt)
      (fun x hx => ((hasDerivAt_cauchyPairing hu (hne x ⟨hx.1, hx.2.le⟩)).sub_const
        _).hasDerivWithinAt)
      (by simp) (by
        simpa [uIcc_of_le hcd] using intervalIntegral.continuousOn_primitive_interval
          (f := φ) (a := c) (b := d) (by rwa [uIcc_of_le hcd]))
      hB (fun x hx => ?_) ⟨hcd, le_rfl⟩
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    simp only [norm_mul]
    exact hφ' x ⟨hac.trans hx.1, hx.2.le.trans hdb⟩ (hne x ⟨hx.1, hx.2.le⟩)
  rw [norm_sub_rev]
  refine le_of_tendsto (tendsto_cauchyPairing_jump hu σ).norm ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Iio_mem_nhds (lt_min (sub_pos.2 ha) (sub_pos.2 hb)))] with ε hε hεb
  rw [mem_Ioi] at hε
  rw [mem_Iio, lt_min_iff] at hεb
  have k1 := key a (σ - ε) le_rfl (by linarith) (by linarith) (fun h => by linarith [h.2])
  have k2 := key (σ + ε) b (by linarith) (by linarith) le_rfl (fun h => by linarith [h.1])
  have t1 := norm_add_le (cauchyPairing u σ (σ - ε) - cauchyPairing u σ a) (cauchyPairing u σ a)
  have t2 := norm_sub_le (cauchyPairing u σ b)
    (cauchyPairing u σ b - cauchyPairing u σ (σ + ε))
  rw [sub_add_cancel] at t1
  rw [sub_sub_cancel] at t2
  linarith [norm_sub_le (cauchyPairing u σ (σ - ε)) (cauchyPairing u σ (σ + ε))]

end FarFloer.Taubes
