/-
The a priori bound of the diagonal operator on the strip with constant terms of order zero.
-/
import Canon.Lemmas.FloerAnalysis.CR.StripBound
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The diagonal operator with constant coefficients

For angles `κ k` outside `π ℤ` the operator `u ↦ ∂u/∂s + i ∂u/∂t + (i κ k u_k)ₖ`, on continuously
differentiable maps of compact support into `ℂ^d` that are real on both edges, bounds the map and
its differential in `L^p` of the strip, `2 < p`.  Turning by `exp (i κ k s)` removes the term of
order zero and makes the two boundary conditions transverse, so the bound for tamed operators
applies; the estimate of the strip does the rest.

## Main result

* `FloerAnalysis.exists_integral_rpow_le_diagonal`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- The form `∑ Im (conj v * w)` on `ℂ^d` is skew, vanishes on each of two products of lines and is
positive on `(v, i v)`; the two products of lines at the angles `0` and `κ` meet in zero. -/
theorem exists_standard_form (κ : Fin d → ℝ) (hκ : ∀ k, Real.sin (κ k) ≠ 0) :
    ∃ (ω : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (F₀ F₁ : Submodule ℝ (Fin d → ℂ)),
      (∀ v, v ∈ F₀ ↔ ∀ k, (v k).im = 0) ∧
      (∀ v, v ∈ F₁ ↔ ∀ k, (Complex.exp (((-κ k : ℝ) : ℂ) * Complex.I) * v k).im = 0) ∧
      (∀ v w, ω v w = -ω w v) ∧ (∀ v ∈ F₀, ∀ w ∈ F₀, ω v w = 0) ∧
      (∀ v ∈ F₁, ∀ w ∈ F₁, ω v w = 0) ∧ F₀ ⊓ F₁ = ⊥ ∧
      ∀ v, 1 * ‖v‖ ^ 2 ≤ ω v (Complex.I • v) := by
  set re : Fin d → (Fin d → ℂ) →L[ℝ] ℝ := fun k => Complex.reCLM.comp (ContinuousLinearMap.proj k)
  set im : Fin d → (Fin d → ℂ) →L[ℝ] ℝ := fun k => Complex.imCLM.comp (ContinuousLinearMap.proj k)
  set ω : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
    ∑ k, ((re k).smulRight (im k) - (im k).smulRight (re k))
  have hω : ∀ v w, ω v w = ∑ k, ((v k).re * (w k).im - (v k).im * (w k).re) := fun v w => by
    simp [ω, re, im, sum_apply]
  set turn : Fin d → (Fin d → ℂ) →ₗ[ℝ] ℝ := fun k => Complex.imLm ∘ₗ
    (LinearMap.mulLeft ℝ (Complex.exp (((-κ k : ℝ) : ℂ) * Complex.I))) ∘ₗ LinearMap.proj k
  refine ⟨ω, ⨅ k, LinearMap.ker (Complex.imLm ∘ₗ LinearMap.proj k), ⨅ k, LinearMap.ker (turn k),
    fun v => by simp, fun v => by simp [turn], fun v w => ?_, fun v hv w hw => ?_,
    fun v hv w hw => ?_, ?_, fun v => ?_⟩
  · rw [hω, hω, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [hω]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply,
      Complex.imLm_coe] at hv hw
    exact Finset.sum_eq_zero fun k _ => by simp [hv k, hw k]
  · rw [hω]
    simp only [turn, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.proj_apply, Complex.imLm_coe, LinearMap.mulLeft_apply, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg] at hv hw
    refine Finset.sum_eq_zero fun k _ => mul_left_cancel₀ (hκ k) ?_
    linear_combination (v k).im * hw k - (w k).im * hv k
  · rw [Submodule.eq_bot_iff]
    intro v hv
    simp only [turn, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.comp_apply, LinearMap.proj_apply, Complex.imLm_coe, LinearMap.mulLeft_apply,
      Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Real.cos_neg] at hv
    funext k
    refine Complex.ext ?_ (hv.1 k)
    have h := hv.2 k
    rw [hv.1 k] at h
    simpa [hκ k] using h
  · rw [one_mul, hω]
    have h : ∀ k, ‖v k‖ ^ 2 ≤ ∑ j, ((v j).re * ((Complex.I • v) j).im -
        (v j).im * ((Complex.I • v) j).re) := fun k => by
      have e : ∀ j, (v j).re * ((Complex.I • v) j).im - (v j).im * ((Complex.I • v) j).re =
          ‖v j‖ ^ 2 := fun j => by
        simp [Complex.sq_norm, Complex.normSq_apply]
      simp only [e]
      exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    have hS : 0 ≤ ∑ j, ((v j).re * ((Complex.I • v) j).im -
        (v j).im * ((Complex.I • v) j).re) := Finset.sum_nonneg fun j _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im]
      nlinarith [mul_self_nonneg (v j).re, mul_self_nonneg (v j).im]
    rw [← Real.le_sqrt (norm_nonneg _) hS, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun k => Real.le_sqrt_of_sq_le (h k)

/-- The turn `v ↦ (exp (i κ k s) v k)ₖ` preserves the norm. -/
theorem norm_turn_eq (κ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    ‖fun k => Complex.exp (((κ k * s : ℝ) : ℂ) * Complex.I) * v k‖ = ‖v‖ := by
  simp only [Pi.norm_def, nnnorm_mul]
  congr 2
  funext k
  rw [show ‖Complex.exp (((κ k * s : ℝ) : ℂ) * Complex.I)‖₊ = 1 from
    NNReal.eq (Complex.norm_exp_ofReal_mul_I _), one_mul]

/-- **The bound of the diagonal operator.** For `κ k` outside `π ℤ` the integrals of the powers of
the norms of a map and of its differential are bounded by that of
`∂u/∂s + i ∂u/∂t + (i κ k u_k)ₖ`. -/
theorem exists_integral_rpow_le_diagonal (κ : Fin d → ℝ) (hκ : ∀ k, Real.sin (κ k) ≠ 0) {p : ℝ}
    (hp : 2 < p) :
    ∃ C ≥ 0, ∀ u : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ t k, (u (0, t) k).im = 0 ∧ (u (1, t) k).im = 0) →
      (∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖u x‖ ^ p) +
          (∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖fderiv ℝ u x‖ ^ p) ≤
        C * ∫ x in Icc (0 : ℝ) 1 ×ˢ univ,
          ‖fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) +
            fun k => Complex.I * (κ k : ℂ) * u x k‖ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨ω, F₀, F₁, hm₀, hm₁, hω, h₀, h₁, hF, htame⟩ := exists_standard_form κ hκ
  set J : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)
  set M : ℝ := ‖κ‖
  -- the estimate of the strip
  obtain ⟨L, hL, hstrip'⟩ := exists_integral_rpow_fderiv_le_strip d hp.le (norm_nonneg κ)
  have hε : 0 < 1 / (2 * (2 ^ p * (L + M ^ p) + 1)) := by positivity
  obtain ⟨C, hC, hmain⟩ := exists_integral_rpow_le_tamed hω h₀ h₁ hF (J := J) continuous_const
    (M := ‖J 0‖) (fun x _ => le_of_eq rfl) one_pos (fun x _ v => htame v) hp hε
  refine ⟨(1 + L) * 2 * (C + 1) + L, by positivity, fun u hu huc hb => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set Du : ℝ × ℝ → Fin d → ℂ := fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) +
    fun k => Complex.I * (κ k : ℂ) * u x k
  set g : ℝ × ℝ → Fin d → ℂ := fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1)
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ u) := huc.fderiv ℝ
  have hgc : Continuous g := by fun_prop
  have hgs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hdc.isCompact
    fun x hx => subset_tsupport _ fun h => hx (by simp [g, h])
  have hscal : Continuous fun x => fun k => Complex.I * (κ k : ℂ) * u x k :=
    continuous_pi fun k => continuous_const.mul ((continuous_apply k).comp hu.continuous)
  have hDc : Continuous Du := hgc.add hscal
  have hDs : HasCompactSupport Du := hgs.add
    (HasCompactSupport.of_support_subset_isCompact huc.isCompact fun x hx =>
      subset_tsupport _ fun h => hx (by funext k; simp [h]))
  have hi : ∀ {G : Type} [NormedAddCommGroup G] {f : ℝ × ℝ → G}, Continuous f →
      HasCompactSupport f → IntegrableOn (fun x => ‖f x‖ ^ p) S :=
    fun hf hfc => ((hf.norm.rpow_const fun _ => Or.inr hp0.le).integrable_of_hasCompactSupport
      (hfc.comp_left (g := fun z => ‖z‖ ^ p) (by simp [Real.zero_rpow hp0.ne']))).integrableOn
  set U := ∫ x in S, ‖u x‖ ^ p
  set U' := ∫ x in S, ‖fderiv ℝ u x‖ ^ p
  set D := ∫ x in S, ‖Du x‖ ^ p
  have hU : 0 ≤ U := integral_nonneg fun x => by positivity
  have hU' : 0 ≤ U' := integral_nonneg fun x => by positivity
  have hD : 0 ≤ D := integral_nonneg fun x => by positivity
  have hstrip : U' ≤ L * (D + U) := by
    set S₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.pi fun k =>
      (Complex.I * (κ k : ℂ)) • (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ)
    refine hstrip' (fun _ => S₀) u continuous_const (fun _ _ => ?_) hu huc hb
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg κ) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    simp only [S₀, ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul (norm_le_pi_norm κ k) (norm_le_pi_norm v k) (norm_nonneg _) (norm_nonneg _)
  -- the turned map
  set ξ : ℝ × ℝ → Fin d → ℂ :=
    fun x k => Complex.exp (((κ k * x.1 : ℝ) : ℂ) * Complex.I) * u x k
  have he : ∀ k, ContDiff ℝ 1 fun x : ℝ × ℝ =>
      Complex.exp (((κ k * x.1 : ℝ) : ℂ) * Complex.I) := fun k =>
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp
  have hξ : ContDiff ℝ 1 ξ :=
    contDiff_pi.2 fun k => (he k).mul ((contDiff_apply ℝ ℂ k).comp hu)
  have hξc : HasCompactSupport ξ := HasCompactSupport.of_support_subset_isCompact huc.isCompact
    fun x hx => subset_tsupport _ fun h => hx (by funext k; simp [ξ, h])
  have hξd : ∀ x v k, fderiv ℝ ξ x v k = Complex.exp (((κ k * x.1 : ℝ) : ℂ) * Complex.I) *
      (fderiv ℝ u x v k + ((κ k * v.1 : ℝ) : ℂ) * Complex.I * u x k) := fun x v k => by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => ((κ k * x.1 : ℝ) : ℂ) * Complex.I)
        ((Complex.ofRealCLM.comp (κ k • ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight Complex.I) x := by
      exact ((Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_fst.const_mul (κ k))).mul_const'
        Complex.I)
    have h2 : HasFDerivAt (fun x => u x k)
        ((ContinuousLinearMap.proj k).comp (fderiv ℝ u x)) x :=
      (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp x
        (hu.differentiable one_ne_zero x).hasFDerivAt
    rw [show fderiv ℝ ξ x v k = fderiv ℝ (fun x => ξ x k) x v from
      (DFunLike.congr_fun (((ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp x
        (hξ.differentiable one_ne_zero x).hasFDerivAt).fderiv) v).symm,
      show fderiv ℝ (fun x => ξ x k) x = _ from (h1.cexp.mul h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply, ContinuousLinearMap.coe_fst']
    push_cast
    ring
  have hDξ : ∀ x, fderiv ℝ ξ x (1, 0) + J x (fderiv ℝ ξ x (0, 1)) =
      fun k => Complex.exp (((κ k * x.1 : ℝ) : ℂ) * Complex.I) * Du x k := fun x => by
    funext k
    simp only [J, smul_apply, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hξd, Du]
    push_cast
    ring
  have hb₁ : ∀ t, ξ (1, t) ∈ F₁ := fun t => (hm₁ _).2 fun k => by
    simp [ξ, ← mul_assoc, ← Complex.exp_add, (hb t k).2]
  have h := hmain ξ hξ hξc (fun t => (hm₀ _).2 fun k => by simp [ξ, (hb t k).1]) hb₁
  simp only [hDξ, norm_turn_eq, ξ] at h
  have hdξ : ∫ x in S, ‖fderiv ℝ ξ x‖ ^ p ≤ 2 ^ p * (U' + M ^ p * U) := by
    refine (integral_mono (hi (hξ.continuous_fderiv one_ne_zero) (hξc.fderiv ℝ))
      (((hi hd hdc).add ((hi hu.continuous huc).const_mul (M ^ p))).const_mul (2 ^ p))
      fun x => ?_).trans_eq ?_
    · have hx : ‖fderiv ℝ ξ x‖ ≤ ‖fderiv ℝ u x‖ + M * ‖u x‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
        rw [hξd, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, add_mul]
        refine (norm_add_le _ _).trans (add_le_add
          ((norm_le_pi_norm _ k).trans ((fderiv ℝ u x).le_opNorm v)) ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul]
        calc ‖κ k‖ * ‖v.1‖ * ‖u x k‖ ≤ M * ‖v‖ * ‖u x‖ := by
              gcongr
              exacts [norm_le_pi_norm κ k, norm_fst_le v, norm_le_pi_norm _ k]
          _ = M * ‖u x‖ * ‖v‖ := by ring
      refine (Real.rpow_le_rpow (norm_nonneg _) hx hp0.le).trans
        ((add_rpow_le_two_rpow (norm_nonneg _) (by positivity) hp0.le).trans_eq ?_)
      rw [Real.mul_rpow (norm_nonneg κ) (norm_nonneg _)]
      rfl
    · simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add (hi hd hdc) ((hi hu.continuous huc).const_mul _),
        integral_const_mul]
  have h' : U ≤ 1 / (2 * (2 ^ p * (L + M ^ p) + 1)) * (2 ^ p * (U' + M ^ p * U)) + C * D :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left hdξ hε.le) le_rfl)
  have hP : 0 ≤ (2 : ℝ) ^ p := by positivity
  have hM : 0 ≤ M ^ p := by positivity
  have h5 : 2 ^ p * (U' + M ^ p * U) ≤ (2 ^ p * (L + M ^ p) + 1) * (U + D) := by
    nlinarith [mul_le_mul_of_nonneg_left hstrip hP, mul_nonneg hP (mul_nonneg hM hD)]
  have h6 : U ≤ (U + D) / 2 + C * D := by
    refine h'.trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_left h5 hε.le).trans (le_of_eq ?_)
    have : 0 < 2 ^ p * (L + M ^ p) + 1 := by positivity
    field_simp
  change U + U' ≤ ((1 + L) * 2 * (C + 1) + L) * D
  nlinarith [mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 1 + L by linarith), mul_nonneg hL hD]

end FloerAnalysis
