/-
Smoothing of one-forms by gauge transformations.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Smoothing of one-forms by gauge transformations

Let `β` be a smooth one-form on a finite-dimensional normed space.  The mean over the small vectors
`h` of the integral of `β` along the segment from `x` to `x + h` is a function of `x` whose
differential is the mean of the translates of `β`, minus `β`, up to a term with the exterior
derivative of `β`.  So `β` plus this differential is smoothed, and its derivatives are bounded by a
bound of `β` and bounds of its exterior derivative.

## Main definitions

* `OneFormSmoothing.curl β`: the exterior derivative, as a bilinear form.
* `OneFormSmoothing.segmentIntegral β x h`: the integral along the segment from `x` to `x + h`.

## Main results

* `OneFormSmoothing.exists_gauge`: the smoothing on a given scale.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace OneFormSmoothing

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exterior derivative of a one-form, as a bilinear form. -/
def curl (β : V → V →L[ℝ] ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ β x - (fderiv ℝ β x).flip

/-- The integral of a one-form along the segment from `x` to `x + h`. -/
def segmentIntegral (β : V → V →L[ℝ] ℝ) (x h : V) : ℝ :=
  ∫ s in (0 : ℝ)..1, β (x + s • h) h

variable {β : V → V →L[ℝ] ℝ}

/-- The exterior derivative on two vectors. -/
theorem curl_apply (x v w : V) : curl β x v w = fderiv ℝ β x v w - fderiv ℝ β x w v := rfl

/-- The exterior derivative of a smooth one-form is continuous. -/
theorem continuous_curl (hβ : ContDiff ℝ ∞ β) : Continuous (curl β) := by
  have h := hβ.continuous_fderiv (by simp)
  exact h.sub ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp h)

variable [FiniteDimensional ℝ V]

/-- The derivative of the integral along a segment of fixed direction. -/
theorem fderiv_segmentIntegral (hβ : ContDiff ℝ ∞ β) (x h v : V) :
    fderiv ℝ (fun x => segmentIntegral β x h) x v =
      β (x + h) v - β x v + ∫ s in (0 : ℝ)..1, curl β (x + s • h) v h := by
  have hd (z : V) : HasFDerivAt β (fderiv ℝ β z) z :=
    (hβ.differentiable (by simp) z).hasFDerivAt
  let f (p : V × ℝ) : ℝ := β (p.1 + p.2 • h) h
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have h1 := ParametricInterval.hasFDerivAt_integral (a := 0) (b := 1) isOpen_univ
    (hf.of_le (by simp) : ContDiff ℝ 1 f).contDiffOn (mem_univ x)
  have h2 (s : ℝ) : (fderiv ℝ f (x, s)).comp (ContinuousLinearMap.inl ℝ V ℝ) v =
      curl β (x + s • h) v h + fderiv ℝ β (x + s • h) h v := by
    have h3 : HasFDerivAt (fun x => f (x, s)) ((fderiv ℝ β (x + s • h)).flip h) x :=
      (((hd _).comp x ((hasFDerivAt_id x).add_const (s • h))).clm_apply
        (hasFDerivAt_const h x)).congr_fderiv (by ext; simp)
    have h4 := (HasFDerivAt.comp (g := f) (f := fun x => (x, s)) x
      (hf.differentiable (by simp) (x, s)).hasFDerivAt (hasFDerivAt_prodMk_left x s)).unique h3
    rw [h4, curl_apply, ContinuousLinearMap.flip_apply, sub_add_cancel]
  have hc : Continuous fun s : ℝ => x + s • h := by fun_prop
  have h5 : ∫ s in (0 : ℝ)..1, fderiv ℝ β (x + s • h) h v = β (x + h) v - β x v := by
    have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun s : ℝ => β (x + s • h) v) (f' := fun s => fderiv ℝ β (x + s • h) h v)
      (fun s _ => ?_) ?_
    · simpa using h6
    · exact (((hd _).comp_hasDerivAt s (((hasDerivAt_id s).smul_const h).const_add x)).clm_apply
        (hasDerivAt_const s v)).congr_deriv (by simp)
    · exact (((hβ.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const).clm_apply
        continuous_const |>.intervalIntegrable _ _
  change fderiv ℝ (fun x => ∫ s in (0 : ℝ)..1, f (x, s)) x v = _
  rw [h1.fderiv, ContinuousLinearMap.intervalIntegral_apply, ← h5, add_comm,
    ← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun s _ => h2 s
  · exact ((((continuous_curl hβ).comp hc).clm_apply continuous_const).clm_apply
      continuous_const).intervalIntegrable _ _
  · exact (((hβ.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const).clm_apply
      continuous_const |>.intervalIntegrable _ _
  · exact (((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_comp
      continuous_const).intervalIntegrable _ _

/-- The integral along a segment is a smooth function of the segment. -/
theorem contDiff_segmentIntegral (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun p : V × V => segmentIntegral β p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun q : (V × V) × ℝ => β (q.1.1 + q.2 • q.1.2) q.1.2 := by fun_prop
  exact contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral (a := 0) (b := 1) isOpen_univ
    h.contDiffOn)

variable [MeasurableSpace V] [BorelSpace V]

/-- **A gauge on the scale `τ`.**  A smooth one-form `β` becomes slowly varying after the
differential of a small function is added: if on the ball of radius `2 τ` around `x` the form is
at most `A`, its exterior derivative at most `B` and the latter has the Lipschitz constant `D`,
then the function is at most `τ A` at `x` and the derivative of the new form at most
`C₀ A / τ + τ D`, with a constant of the space. -/
theorem exists_gauge : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ β : V → V →L[ℝ] ℝ, ContDiff ℝ ∞ β → ∀ τ : ℝ, 0 < τ →
    ∃ Λ : V → ℝ, ContDiff ℝ ∞ Λ ∧ ∀ (x : V) (A B D : ℝ), 0 ≤ D →
      (∀ z ∈ closedBall x (2 * τ), ‖β z‖ ≤ A ∧ ‖curl β z‖ ≤ B ∧
        ∀ z' ∈ closedBall x (2 * τ), ‖curl β z - curl β z'‖ ≤ D * ‖z - z'‖) →
      |Λ x| ≤ τ * A ∧ ‖β x + fderiv ℝ Λ x‖ ≤ A + τ * B ∧
        ‖fderiv ℝ (fun y => β y + fderiv ℝ Λ y) x‖ ≤ C₀ * A / τ + τ * D := by
  let μ : Measure V := Measure.addHaar
  let b : ContDiffBump (0 : V) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : V → ℝ := b.normed μ
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hφc : HasCompactSupport φ := b.hasCompactSupport_normed
  have hφ0 (h : V) (hh : 1 ≤ ‖h‖) : φ h = 0 := by
    by_contra h0
    have : h ∈ Function.support φ := h0
    rw [b.support_normed_eq, mem_ball_zero_iff] at this
    exact (hh.trans_lt this).ne rfl
  have hφn (h : V) : 0 ≤ φ h := b.nonneg_normed h
  have hφi : Integrable φ μ := b.integrable_normed
  have hφ1 : ∫ h, φ h ∂μ = 1 := b.integral_normed
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  -- means of bounded functions
  have hmean {g : V → ℝ} {K : ℝ} (hg : ∀ h, ‖h‖ < 1 → |g h| ≤ K) : |∫ h, φ h * g h ∂μ| ≤ K := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hφi.mul_const K) (.of_forall fun h => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (hφn h)]
      rcases lt_or_ge ‖h‖ 1 with hh | hh
      · exact mul_le_mul_of_nonneg_left (hg h hh) (hφn h)
      · rw [hφ0 h hh, zero_mul, zero_mul]
    · rw [integral_mul_const, hφ1, one_mul]
  have hint {g : V → ℝ} (hg : Continuous g) : Integrable (fun h => φ h * g h) μ :=
    (hφ.continuous.mul hg).integrable_of_hasCompactSupport hφc.mul_right
  refine ⟨L * μ.real (closedBall 0 2), by positivity, fun β hβ τ hτ => ?_⟩
  have hS : ContDiff ℝ ∞ fun p : V × V => segmentIntegral β p.1 (τ • p.2) :=
    ContDiff.comp (g := fun p : V × V => segmentIntegral β p.1 p.2)
      (f := fun p : V × V => (p.1, τ • p.2)) (contDiff_segmentIntegral hβ) (by fun_prop)
  let f (x h : V) : ℝ := φ h * segmentIntegral β x (τ • h)
  have hf : ContDiff ℝ ∞ fun p : V × V => f p.1 p.2 := (hφ.comp contDiff_snd).mul hS
  have hfs (x : V) (_ : x ∈ univ) (h : V) (h0 : f x h ≠ 0) : ‖h‖ ≤ (fun _ : V => (1 : ℝ)) x := by
    by_contra! hh
    exact h0 (by rw [show f x h = φ h * _ from rfl, hφ0 h hh.le, zero_mul])
  let Λ (x : V) : ℝ := ∫ h, f x h ∂μ
  -- the remainder in the derivative along a segment
  let c (x v h : V) : ℝ := ∫ s in (0 : ℝ)..1, curl β (x + s • τ • h) v (τ • h)
  have hc (x v : V) : Continuous (c x v) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have := continuous_curl hβ
    fun_prop
  have hΓ (x v : V) : β x v + fderiv ℝ Λ x v =
      ∫ h, φ h * β (x + τ • h) v ∂μ + ∫ h, φ h * c x v h ∂μ := by
    have hd (h : V) : fderiv ℝ (fun x => f x h) x v =
        φ h * β (x + τ • h) v - φ h * β x v + φ h * c x v h := by
      have h1 : DifferentiableAt ℝ (fun x => segmentIntegral β x (τ • h)) x :=
        (hS.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
      rw [show (fun x => f x h) = fun x => φ h * segmentIntegral β x (τ • h) from rfl,
        fderiv_const_mul h1, smul_apply, smul_eq_mul,
        fderiv_segmentIntegral hβ]
      ring
    have h1 := hint (g := fun h => β (x + τ • h) v) (by have := hβ.continuous; fun_prop)
    have h2 := hint (continuous_const (y := β x v))
    have h3 : Integrable (fun h => φ h * β (x + τ • h) v - φ h * β x v) μ := h1.sub h2
    rw [AngularForm.fderiv_integral_apply isOpen_univ hf.contDiffOn continuousOn_const hfs
      (mem_univ x), integral_congr_ae (.of_forall hd), integral_add h3 (hint (hc x v)),
      integral_sub h1 h2, integral_mul_const, hφ1]
    ring
  refine ⟨Λ, contDiffOn_univ.1 (AngularForm.contDiffOn_integral isOpen_univ
    hf.contDiffOn continuousOn_const hfs), fun x A B D hD hx => ?_⟩
  have hx0 := hx x (mem_closedBall_self (by positivity))
  have hA : 0 ≤ A := (norm_nonneg _).trans hx0.1
  have hB : 0 ≤ B := (norm_nonneg (curl β x)).trans hx0.2.1
  have hball {y h : V} (hy : ‖y - x‖ ≤ τ) (hh : ‖h‖ < 1) {s : ℝ} (hs : s ∈ uIoc (0 : ℝ) 1) :
      y + s • τ • h ∈ closedBall x (2 * τ) := by
    rw [uIoc_of_le zero_le_one] at hs
    rw [mem_closedBall_iff_norm, show y + s • τ • h - x = (y - x) + s • τ • h by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1.le, Real.norm_of_nonneg hτ.le]
    nlinarith [mul_le_mul hs.2 (mul_le_mul_of_nonneg_left hh.le hτ.le) (by positivity) zero_le_one]
  have hball' {h : V} (hh : ‖h‖ < 1) : x + τ • h ∈ closedBall x (2 * τ) := by
    simpa using hball (y := x) (by simpa using hτ.le) hh (s := 1) (by simp)
  have hτh {h : V} (hh : ‖h‖ < 1) : ‖τ • h‖ ≤ τ := by
    rw [norm_smul, Real.norm_of_nonneg hτ.le]
    exact mul_le_of_le_one_right hτ.le hh.le
  have hseg {Q : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {K : ℝ} (hQ : ∀ s ∈ uIoc (0 : ℝ) 1, ‖Q s‖ ≤ K) {h : V}
      (hh : ‖h‖ < 1) (v : V) : |∫ s in (0 : ℝ)..1, Q s v (τ • h)| ≤ τ * K * ‖v‖ := by
    have h1 (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖Q s v (τ • h)‖ ≤ τ * K * ‖v‖ := by
      refine ((Q s).le_opNorm₂ _ _).trans ?_
      rw [mul_comm, mul_assoc]
      exact mul_le_mul (hτh hh) (mul_le_mul_of_nonneg_right (hQ s hs) (norm_nonneg v))
        (by positivity) hτ.le
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h1
  refine ⟨hmean fun h hh => ?_, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_,
    norm_fderiv_le_of_lip' ℝ (by positivity) ?_⟩
  · rw [← Real.norm_eq_abs, ← mul_one (τ * A), ← abs_one, ← sub_zero (1 : ℝ)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    refine ((β _).le_of_opNorm_le (hx _ (hball (by simpa using hτ.le) hh hs)).1 _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hτh hh) hA
  · rw [add_apply, hΓ, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (hmean fun h hh => (β _).le_of_opNorm_le (hx _ (hball' hh)).1 _)
      (hmean fun h hh => hseg (fun s hs => (hx _ (hball (by simpa using hτ.le) hh hs)).2.1) hh v))
  · filter_upwards [closedBall_mem_nhds x hτ] with y hy
    rw [mem_closedBall_iff_norm] at hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    let w : V := τ⁻¹ • (y - x)
    have hw : ‖w‖ = ‖y - x‖ / τ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, inv_mul_eq_div]
    have hw1 : ‖w‖ ≤ 1 := hw.trans_le ((div_le_one hτ).2 hy)
    have hs (h : V) : φ (h - w) * β (y + τ • (h - w)) v = φ (h - w) * β (x + τ • h) v := by
      rw [smul_sub, smul_inv_smul₀ hτ.ne', ← add_sub_assoc, add_sub_sub_cancel, add_comm]
    have h1 := hint (g := fun h => β (x + τ • h) v) (by have := hβ.continuous; fun_prop)
    have h2 : Integrable (fun h => φ (h - w) * β (x + τ • h) v) μ :=
      ((hint (g := fun h => β (y + τ • h) v) (by have := hβ.continuous; fun_prop)).comp_sub_right
        w).congr (.of_forall hs)
    have h3 : (β y + fderiv ℝ Λ y - (β x + fderiv ℝ Λ x)) v =
        ∫ h, (φ (h - w) - φ h) * β (x + τ • h) v ∂μ + ∫ h, φ h * (c y v h - c x v h) ∂μ := by
      simp only [sub_mul, mul_sub]
      rw [sub_apply, add_apply, add_apply, hΓ, hΓ, integral_sub h2 h1,
        integral_sub (hint (hc y v)) (hint (hc x v)), ← integral_congr_ae (.of_forall hs),
        integral_sub_right_eq_self (fun h => φ h * β (y + τ • h) v) w]
      ring
    have h4 : |∫ h, (φ (h - w) - φ h) * β (x + τ • h) v ∂μ| ≤
        L * ‖w‖ * (A * ‖v‖) * μ.real (closedBall 0 2) := by
      rw [← Real.norm_eq_abs,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 2)]
      · refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
          fun h hh => ?_
        rw [norm_mul]
        refine mul_le_mul ?_ ((β _).le_of_opNorm_le (hx _ ?_).1 _) (norm_nonneg _) (by positivity)
        · simpa using hL.norm_sub_le (h - w) h
        · rw [mem_closedBall_zero_iff] at hh
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le]
          nlinarith
      · intro h hh
        rw [mem_closedBall_zero_iff, not_le] at hh
        rw [hφ0 h (by linarith), hφ0 (h - w) (by linarith [norm_sub_norm_le h w]), sub_zero,
          zero_mul]
    have h5 : |∫ h, φ h * (c y v h - c x v h) ∂μ| ≤ τ * (D * ‖y - x‖) * ‖v‖ := by
      refine hmean fun h hh => ?_
      have hi (z : V) :
          IntervalIntegrable (fun s => curl β (z + s • τ • h) v (τ • h)) volume 0 1 := by
        refine Continuous.intervalIntegrable ?_ 0 1
        have := continuous_curl hβ
        fun_prop
      rw [← intervalIntegral.integral_sub (hi y) (hi x)]
      refine hseg (Q := fun s => curl β (y + s • τ • h) - curl β (x + s • τ • h)) (fun s hs => ?_)
        hh v
      simpa using (hx _ (hball hy hh hs)).2.2 _ (hball (by simpa using hτ.le) hh hs)
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans_eq ?_)
    rw [hw]
    field_simp

end OneFormSmoothing

end
