/-
Quadratic functions of the plane, and functions that interpolate slowly between them.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadratic functions of the plane

A quadratic function of the plane is `Re (μ v²) + ν ‖v‖²`, and it has no critical point except the
origin if `‖μ‖ ≠ |ν|`.  An interpolation between two of them in space that is slow enough has no
other critical points either.

## Main definitions

* `BarNatan.DiskCob3.quadForm μ ν`: the function `Re (μ v²) + ν ‖v‖²`.

## Main results

* `BarNatan.DiskCob3.exists_quadForm`: every non-degenerate quadratic function is of this form.
* `BarNatan.DiskCob3.exists_slow_cutoff`: slow functions between `1` and `0`.
* `BarNatan.DiskCob3.fderiv_interpolate_ne_zero`: slow interpolation.
-/

open Set Metric Topology Filter
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BarNatan.DiskCob3

open Real (smoothTransition)

/-- The quadratic function `Re (μ v²) + ν ‖v‖²`. -/
def quadForm (μ : ℂ) (ν : ℝ) (v : ℂ) : ℝ := (μ * v ^ 2).re + ν * ‖v‖ ^ 2

theorem contDiff_quadForm (μ : ℂ) (ν : ℝ) : ContDiff ℝ ∞ (quadForm μ ν) :=
  (Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2))).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem fderiv_quadForm (μ : ℂ) (ν : ℝ) (v u : ℂ) :
    fderiv ℝ (quadForm μ ν) v u = 2 * ((μ * v + ν * conj v) * u).re := by
  have h1 : HasFDerivAt (fun v : ℂ => (μ * v ^ 2).re)
      (Complex.reCLM.comp (((ContinuousLinearMap.toSpanSingleton ℂ
        (μ * (2 * v))).restrictScalars ℝ))) v := by
    have h2 : HasDerivAt (fun v : ℂ => μ * v ^ 2) (μ * (2 * v)) v := by
      simpa using (hasDerivAt_pow 2 v).const_mul μ
    exact Complex.reCLM.hasFDerivAt.comp v (h2.hasFDerivAt.restrictScalars ℝ)
  have h2 := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul ν
  have h3 : fderiv ℝ (quadForm μ ν) v = _ := (h1.add h2).fderiv
  rw [h3]
  simp [Complex.inner]
  ring

/-- The differential of a quadratic function grows linearly. -/
theorem le_norm_fderiv_quadForm (μ : ℂ) (ν : ℝ) (v : ℂ) :
    2 * (|‖μ‖ - ‖ν‖| * ‖v‖) ≤ ‖fderiv ℝ (quadForm μ ν) v‖ := by
  set w := μ * v + ν * conj v with hw
  have h1 : |‖μ‖ - ‖ν‖| * ‖v‖ ≤ ‖w‖ := by
    have h2 := abs_norm_sub_norm_le (μ * v) (-(ν * conj v))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
      ← sub_mul, abs_mul, abs_norm] at h2
    exact h2
  have h2 : fderiv ℝ (quadForm μ ν) v (conj w) = 2 * ‖w‖ ^ 2 := by
    rw [fderiv_quadForm, ← hw, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 := (fderiv ℝ (quadForm μ ν) v).le_opNorm (conj w)
  rw [h2, Complex.norm_conj, Real.norm_of_nonneg (by positivity)] at h3
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0] at h1
    linarith [norm_nonneg (fderiv ℝ (quadForm μ ν) v)]
  · have : 2 * ‖w‖ ≤ ‖fderiv ℝ (quadForm μ ν) v‖ := by
      refine le_of_mul_le_mul_right ?_ h0
      nlinarith
    linarith

/-- Every non-degenerate symmetric bilinear form of the plane is given by two numbers with different
absolute values. -/
theorem exists_quadForm {b : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hb : ∀ v u, b v u = b u v)
    (hnd : ∀ v, v ≠ 0 → b v ≠ 0) :
    ∃ (μ : ℂ) (ν : ℝ), ‖μ‖ ≠ ‖ν‖ ∧ ∀ v, b v v = quadForm μ ν v := by
  set A := b 1 1 with hA
  set C := b 1 Complex.I with hC
  set D := b Complex.I Complex.I with hD
  have hv : ∀ v : ℂ, v = v.re • (1 : ℂ) + v.im • Complex.I := fun v => by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have e : ∀ v u : ℂ, b v u = v.re * u.re * A + (v.re * u.im + v.im * u.re) * C + v.im * u.im * D :=
    fun v u => by
      conv_lhs => rw [hv v, hv u]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hb Complex.I 1]
      ring
  refine ⟨⟨(A - D) / 2, -C⟩, (A + D) / 2, fun h => ?_, fun v => ?_⟩
  · have h1 : ‖(⟨(A - D) / 2, -C⟩ : ℂ)‖ ^ 2 = ((A + D) / 2) ^ 2 := by
      rw [h, Real.norm_eq_abs, sq_abs]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at h1
    have h2 : A * D = C ^ 2 := by linarith
    by_cases h0 : D = 0 ∧ C = 0
    · refine hnd Complex.I Complex.I_ne_zero (ContinuousLinearMap.ext fun u => ?_)
      rw [e, h0.1, h0.2]
      simp
    · refine hnd ⟨D, -C⟩ (fun h => h0 ?_) (ContinuousLinearMap.ext fun u => ?_)
      · have h3 := congrArg Complex.re h
        have h4 := congrArg Complex.im h
        exact ⟨h3, neg_eq_zero.1 h4⟩
      · rw [e]
        change D * u.re * A + (D * u.im + -C * u.re) * C + -C * u.im * D = 0
        linear_combination u.re * h2
  · rw [e, quadForm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, Complex.mul_re,
      Complex.mul_re, Complex.mul_im]
    ring

/-- The derivative of the transition function is bounded. -/
theorem exists_deriv_smoothTransition_le :
    ∃ M, 0 < M ∧ ∀ t, ‖deriv smoothTransition t‖ ≤ M := by
  have hc : Continuous (deriv smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M + 1, by linarith, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · linarith [hM t ht]
  have h0 : deriv smoothTransition t = 0 := by
    rcases not_and_or.1 ht with h | h
    · have : smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    · have : smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
  rw [h0, norm_zero]
  linarith

/-- **Slow functions.**  A smooth function with compact support is `1` on the unit disc and
decreases as slowly as one wishes, compared with the distance from the origin. -/
theorem exists_slow_cutoff {η : ℝ} (hη : 0 < η) : ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧
    (∃ R, ∀ v, R ≤ ‖v‖ → θ v = 0) ∧ (∀ v, ‖v‖ ≤ 1 → θ v = 1) ∧ (∀ v, θ v ∈ Icc (0 : ℝ) 1) ∧
    ∀ v, ‖v‖ * ‖fderiv ℝ θ v‖ ≤ η := by
  obtain ⟨M, hM, hd⟩ := exists_deriv_smoothTransition_le
  obtain ⟨k, hk, hk1, hkη⟩ : ∃ k > 0, k ≤ 1 ∧ 2 * k * M ≤ η :=
    ⟨min 1 (η / (2 * M)), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right 1 (η / (2 * M))
      rw [le_div_iff₀ (by positivity)] at this
      linarith⟩
  have hpos : ∀ v : ℂ, 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
  refine ⟨fun v => smoothTransition (2 - k * Real.log (1 + ‖v‖ ^ 2)), ?_, ⟨Real.exp (2 / k),
    fun v hv => ?_⟩, fun v hv => ?_, fun v => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, fun v => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun v => (hpos v).ne')))
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : 1 ≤ Real.exp (2 / k) := Real.one_le_exp (by positivity)
    have h2 : 2 / k ≤ Real.log (1 + ‖v‖ ^ 2) := by
      rw [Real.le_log_iff_exp_le (hpos v)]
      nlinarith
    rw [div_le_iff₀ hk] at h2
    linarith
  · refine Real.smoothTransition.one_of_one_le ?_
    have h1 := Real.log_le_sub_one_of_pos (hpos v)
    have h2 : 0 ≤ Real.log (1 + ‖v‖ ^ 2) := Real.log_nonneg (by nlinarith [norm_nonneg v])
    have h3 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    nlinarith
  · have h1 : HasFDerivAt (fun v : ℂ => 2 - k * Real.log (1 + ‖v‖ ^ 2))
        (-(k • (1 + ‖v‖ ^ 2)⁻¹ • (2 • innerSL ℝ v))) v :=
      ((((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1).log (hpos v).ne').const_mul
        k).const_sub 2
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (2 - k * Real.log (1 + ‖v‖ ^ 2))).hasDerivAt.comp_hasFDerivAt v h1
    have h3 := h2.fderiv
    rw [Function.comp_def] at h3
    rw [h3, norm_smul, norm_neg, norm_smul, norm_smul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      innerSL_apply_norm, Real.norm_of_nonneg hk.le, norm_inv, Real.norm_of_nonneg (hpos v).le]
    have h7 : (1 + ‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (hpos v)]
      linarith
    have h4 := hd (2 - k * Real.log (1 + ‖v‖ ^ 2))
    have h5 : ‖((2 : ℕ) : ℝ)‖ = 2 := by norm_num
    rw [h5]
    have h6 : 0 ≤ (1 + ‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2 := by positivity
    calc ‖v‖ * (‖deriv smoothTransition (2 - k * Real.log (1 + ‖v‖ ^ 2))‖ *
          (k * ((1 + ‖v‖ ^ 2)⁻¹ * (2 * ‖v‖))))
        = 2 * k * ‖deriv smoothTransition (2 - k * Real.log (1 + ‖v‖ ^ 2))‖ *
          ((1 + ‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2) := by ring
      _ ≤ 2 * k * M * 1 := by gcongr
      _ ≤ η := by linarith

/-- **Slow interpolation.**  Let the differentials of the functions between `q` and `q'` grow at
least linearly.  If `q` is replaced by `q'` slowly towards the origin, then no critical point comes
up. -/
theorem fderiv_interpolate_ne_zero {q q' θ : ℂ → ℝ} {m C η : ℝ} (hq : Differentiable ℝ q)
    (hq' : Differentiable ℝ q') (hθ : Differentiable ℝ θ)
    (hm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ v,
      m * ‖v‖ ≤ ‖fderiv ℝ q v + τ • (fderiv ℝ q' v - fderiv ℝ q v)‖)
    (hC : ∀ v, |q' v - q v| ≤ C * ‖v‖ ^ 2) (hC0 : 0 ≤ C) (hCη : C * η < m)
    (hθ1 : ∀ v, θ v ∈ Icc (0 : ℝ) 1) (hθη : ∀ v, ‖v‖ * ‖fderiv ℝ θ v‖ ≤ η) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {v : ℂ} (hv : v ≠ 0) :
    fderiv ℝ (fun v => q v + τ * θ v * (q' v - q v)) v ≠ 0 := by
  have h1 : fderiv ℝ (fun v => q v + τ * θ v * (q' v - q v)) v = fderiv ℝ q v +
      ((τ * θ v) • (fderiv ℝ q' v - fderiv ℝ q v) + (q' v - q v) • τ • fderiv ℝ θ v) :=
    ((hq v).hasFDerivAt.add (((hθ v).hasFDerivAt.const_mul τ).mul
      ((hq' v).hasFDerivAt.sub (hq v).hasFDerivAt))).fderiv
  intro h0
  rw [h1, ← add_assoc, add_eq_zero_iff_eq_neg] at h0
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h2 := hm (τ * θ v) ⟨mul_nonneg hτ.1 (hθ1 v).1, mul_le_one₀ hτ.2 (hθ1 v).1 (hθ1 v).2⟩ v
  rw [h0, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hτ.1] at h2
  have h3 : |q' v - q v| * (τ * ‖fderiv ℝ θ v‖) ≤ C * ‖v‖ ^ 2 * (1 * ‖fderiv ℝ θ v‖) :=
    mul_le_mul (hC v) (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _))
      (mul_nonneg hτ.1 (norm_nonneg _)) (by positivity)
  have h4 : C * ‖v‖ ^ 2 * (1 * ‖fderiv ℝ θ v‖) ≤ C * η * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left (hθη v) (mul_nonneg hC0 hv'.le)
    nlinarith
  have h5 : C * η * ‖v‖ < m * ‖v‖ := mul_lt_mul_of_pos_right hCη hv'
  linarith

end BarNatan.DiskCob3
