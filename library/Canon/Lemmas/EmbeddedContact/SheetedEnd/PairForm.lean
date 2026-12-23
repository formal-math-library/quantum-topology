/-
The differentials of the arguments of the differences of the values of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HeightForm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Separation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The form of two values

Near a closed orbit a holomorphic curve is a function with several values. The differential of the
argument of the difference of two values, cut off where the difference is small, is a form whose
exterior derivative is almost positive.

## Main definition

* `EmbeddedContact.Ends.pairForm K a a' G₁ G₂ x z z' L L'`: the form, with another cut-off by the
  height.

## Main result

* `EmbeddedContact.Ends.IsFibredTube.exists_pairForm`: its exterior derivative.
-/

open Complex Filter Topology Function
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- The exterior derivative of the differential of a function, with cut-offs. -/
theorem extDeriv_cutOff {a a' a'' G₀ G₁ G₂ : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (a' s) s)
    (ha' : ∀ s, HasDerivAt a' (a'' s) s) (hG₁ : ∀ r, HasDerivAt G₁ (G₀ r) r)
    (hG₂ : ∀ r, HasDerivAt G₂ (G₁ r) r) {ρ θ : ℝ × ℝ → ℝ} {τ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    {ρ' : ℝ × ℝ →L[ℝ] ℝ} {τ' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hρ : HasFDerivAt ρ ρ' x)
    (hθ : ContDiffAt ℝ 2 θ x) (hτ : HasFDerivAt τ τ' x) :
    ∃ β' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun x => (a x.1 * G₁ (ρ x)) • fderiv ℝ θ x +
        (a' x.1 * G₂ (ρ x)) • τ x) β' x ∧ β' (1, 0) (0, 1) - β' (0, 1) (1, 0) =
      a x.1 * G₀ (ρ x) * (ρ' (1, 0) * fderiv ℝ θ x (0, 1) - ρ' (0, 1) * fderiv ℝ θ x (1, 0)) +
      a'' x.1 * G₂ (ρ x) * τ x (0, 1) +
      a' x.1 * G₁ (ρ x) * (fderiv ℝ θ x (0, 1) + ρ' (1, 0) * τ x (0, 1) - ρ' (0, 1) * τ x (1, 0)) +
      a' x.1 * G₂ (ρ x) * (τ' (1, 0) (0, 1) - τ' (0, 1) (1, 0)) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => a x.1) (a' x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (ha x.1).comp_hasFDerivAt x hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => a' x.1) (a'' x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (ha' x.1).comp_hasFDerivAt x hasFDerivAt_fst
  have h3 : HasFDerivAt (fun x => G₁ (ρ x)) (G₀ (ρ x) • ρ') x := (hG₁ _).comp_hasFDerivAt x hρ
  have h4 : HasFDerivAt (fun x => G₂ (ρ x)) (G₁ (ρ x) • ρ') x := (hG₂ _).comp_hasFDerivAt x hρ
  have h5 : HasFDerivAt (fderiv ℝ θ) (fderiv ℝ (fderiv ℝ θ) x) x :=
    ((hθ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h6 : fderiv ℝ (fderiv ℝ θ) x (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ θ) x (0, 1) (1, 0) :=
    (hθ.isSymmSndFDerivAt (by simp)).eq _ _
  refine ⟨_, ((h1.mul h3).smul h5).add ((h2.mul h4).smul hτ), ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Pi.mul_apply,
    ContinuousLinearMap.coe_fst', h6]
  ring

/-- The logarithm of the absolute value and the argument of a function without zeros. -/
theorem exists_log {δ : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hδ : ContDiffAt ℝ ∞ δ x) (h0 : δ x ≠ 0) :
    ∃ ρ θ : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ ρ x ∧ ContDiffAt ℝ ∞ θ x ∧ ∀ᶠ x' in 𝓝 x,
      ρ x' = Real.log ‖δ x'‖ ∧ fderiv ℝ ρ x' = reCLM.comp ((δ x')⁻¹ • fderiv ℝ δ x') ∧
      fderiv ℝ θ x' = imCLM.comp ((δ x')⁻¹ • fderiv ℝ δ x') := by
  let g (x' : ℝ × ℝ) : ℂ := Complex.log (δ x' / δ x)
  have h1 : δ x / δ x ∈ slitPlane := by rw [div_self h0]; exact one_mem_slitPlane
  have hg : ContDiffAt ℝ ∞ g x :=
    ContDiffAt.comp (g := Complex.log) (f := fun z => δ z / δ x) x
      ((Complex.contDiffAt_log h1).restrict_scalars ℝ) (hδ.div_const (δ x))
  refine ⟨fun x' => (g x').re + Real.log ‖δ x‖, fun x' => (g x').im, ?_, ?_, ?_⟩
  · exact (reCLM.contDiff.contDiffAt.comp x hg).add contDiffAt_const
  · exact imCLM.contDiff.contDiffAt.comp x hg
  · have h2 : ∀ᶠ x' in 𝓝 x, δ x' / δ x ∈ slitPlane :=
      (hδ.continuousAt.div_const (δ x)).eventually_mem (isOpen_slitPlane.mem_nhds h1)
    have h3 : ∀ᶠ x' in 𝓝 x, ContDiffAt ℝ 1 δ x' := (hδ.of_le (by simp)).eventually (by simp)
    filter_upwards [h2, h3] with x' h4 h5
    have h7 : δ x' ≠ 0 := fun h => slitPlane_ne_zero h4 (by rw [h, zero_div])
    have h6 : HasFDerivAt g ((δ x')⁻¹ • fderiv ℝ δ x') x' := by
      have h8 : HasFDerivAt (fun z => δ z / δ x) ((δ x)⁻¹ • fderiv ℝ δ x') x' := by
        simpa only [div_eq_mul_inv] using
          ((h5.differentiableAt one_ne_zero).hasFDerivAt.mul_const (δ x)⁻¹)
      refine (((Complex.hasDerivAt_log h4).hasFDerivAt.restrictScalars ℝ).comp x'
        h8).congr_fderiv ?_
      ext <;> simp <;> field_simp
    refine ⟨?_, ?_, ?_⟩
    · change (Complex.log (δ x' / δ x)).re + Real.log ‖δ x‖ = _
      rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 h7) (norm_ne_zero_iff.2 h0),
        sub_add_cancel]
    · exact ((reCLM.hasFDerivAt.comp x' h6).add_const _).fderiv
    · exact (imCLM.hasFDerivAt.comp x' h6).fderiv

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The differential of the argument of the difference of two values, cut off. -/
def pairForm (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (a a' G₁ G₂ : ℝ → ℝ) (x : ℝ × ℝ) (z z' : ℂ)
    (L L' : ℝ × ℝ →L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℝ :=
  (a x.1 * G₁ (Real.log ‖z - z'‖)) • imCLM.comp ((z - z')⁻¹ • (L - L')) +
    (a' x.1 * G₂ (Real.log ‖z - z'‖)) • heightForm K (x.2, z)

/-- The exterior derivative of the form of two values. -/
theorem IsFibredTube.exists_pairForm (hK : IsFibredTube K) (r : ℝ) : ∃ C c, 0 ≤ C ∧ 0 < c ∧
    ∀ {a a' a'' G₀ G₁ G₂ : ℝ → ℝ}, (∀ s, HasDerivAt a (a' s) s) →
      (∀ s, HasDerivAt a' (a'' s) s) → (∀ r, HasDerivAt G₁ (G₀ r) r) →
      (∀ r, HasDerivAt G₂ (G₁ r) r) → Continuous a'' → Continuous G₀ →
      ∀ {f g : ℝ × ℝ → ℂ} {x : ℝ × ℝ}, ContDiffAt ℝ ∞ f x →
      ContDiffAt ℝ ∞ g x → ‖f x‖ ≤ r → ‖g x‖ ≤ r → f x ≠ g x →
      IsComplexSlope K (x.2, f x) (fderiv ℝ f x) → IsComplexSlope K (x.2, g x) (fderiv ℝ g x) →
      0 ≤ a x.1 → 0 ≤ G₀ (Real.log ‖f x - g x‖) →
      let β := fun x => pairForm K a a' G₁ G₂ x (f x) (g x) (fderiv ℝ f x) (fderiv ℝ g x)
      ContDiffAt ℝ 1 β x ∧
        a x.1 * G₀ (Real.log ‖f x - g x‖) *
            (c * (‖fderiv ℝ f x - fderiv ℝ g x‖ / ‖f x - g x‖) ^ 2 -
              C * (1 + ‖fderiv ℝ g x‖) ^ 2) -
          |a'' x.1| * |G₂ (Real.log ‖f x - g x‖)| * C -
          |a' x.1| * |G₁ (Real.log ‖f x - g x‖)| * (C * (1 + ‖fderiv ℝ g x‖)) -
          |a' x.1| * |G₂ (Real.log ‖f x - g x‖)| * (C * (‖f x‖ + ‖fderiv ℝ f x‖)) ≤
        fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0) := by
  obtain ⟨C₁, c, hC₁, hc, h₁⟩ := hK.exists_slope_sub r
  obtain ⟨C₂, hC₂, h₂⟩ := hK.exists_fderiv_heightForm_le r
  refine ⟨C₁ + C₂, c, by positivity, hc, fun {a a' a'' G₀ G₁ G₂} ha ha' hG₁ hG₂ ha'' hG₀
    {f g x} hf hg hfx hgx hfg hL hL' ha0 hG0 => ?_⟩
  obtain ⟨ρ, θ, hρ, hθ, hev⟩ := exists_log (hf.sub hg) (sub_ne_zero.2 hfg)
  have hfd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hτ : HasFDerivAt (fun x : ℝ × ℝ => heightForm K (x.2, f x))
      ((fderiv ℝ (heightForm K) (x.2, f x)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (fderiv ℝ f x))) x :=
    HasFDerivAt.comp (f := fun x : ℝ × ℝ => (x.2, f x)) x
      ((hK.contDiff_heightForm.differentiable (by simp)) (x.2, f x)).hasFDerivAt
      (hasFDerivAt_snd.prodMk hfd)
  obtain ⟨β', hβ', hext⟩ := extDeriv_cutOff ha ha' hG₁ hG₂
    (hρ.differentiableAt (by simp)).hasFDerivAt (hθ.of_le ENat.LEInfty.out) hτ
  have hfg' : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ f x' ∧ DifferentiableAt ℝ g x' := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hg.of_le (m := 1) (by simp)).eventually (by simp)] with x' h3 h4
    exact ⟨h3.differentiableAt one_ne_zero, h4.differentiableAt one_ne_zero⟩
  have hsub : ∀ᶠ x' in 𝓝 x, ρ x' = Real.log ‖f x' - g x'‖ ∧
      fderiv ℝ ρ x' = reCLM.comp ((f x' - g x')⁻¹ • (fderiv ℝ f x' - fderiv ℝ g x')) ∧
      fderiv ℝ θ x' = imCLM.comp ((f x' - g x')⁻¹ • (fderiv ℝ f x' - fderiv ℝ g x')) := by
    filter_upwards [hev, hfg'] with x' h3 h4
    rwa [fderiv_fun_sub h4.1 h4.2] at h3
  have hβ : (fun x => pairForm K a a' G₁ G₂ x (f x) (g x) (fderiv ℝ f x) (fderiv ℝ g x)) =ᶠ[𝓝 x]
      fun x => (a x.1 * G₁ (ρ x)) • fderiv ℝ θ x +
        (a' x.1 * G₂ (ρ x)) • heightForm K (x.2, f x) := by
    filter_upwards [hsub] with x' h3
    rw [pairForm, h3.1, h3.2.2]
  have hC {u u' : ℝ → ℝ} (hu : ∀ r, HasDerivAt u (u' r) r) (hu' : Continuous u') :
      ContDiff ℝ 1 u := by
    rw [contDiff_one_iff_deriv, funext fun r => (hu r).deriv]
    exact ⟨fun r => (hu r).differentiableAt, hu'⟩
  have ha1 : ContDiff ℝ 1 a := hC ha (continuous_iff_continuousAt.2 fun s => (ha' s).continuousAt)
  have ha2 : ContDiff ℝ 1 a' := hC ha' ha''
  have hG1 : ContDiff ℝ 1 G₁ := hC hG₁ hG₀
  have hG2 : ContDiff ℝ 1 G₂ := hC hG₂ (continuous_iff_continuousAt.2 fun s => (hG₁ s).continuousAt)
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ hβ, ?_⟩
  · have h1 : ContDiffAt ℝ 1 ρ x := hρ.of_le (by simp)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ θ) x := hθ.fderiv_right
      (by rw [one_add_one_eq_two]; exact ENat.LEInfty.out)
    have h3 : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => heightForm K (x.2, f x)) x :=
      ContDiffAt.comp (f := fun x : ℝ × ℝ => (x.2, f x)) x
        (hK.contDiff_heightForm.contDiffAt.of_le (by simp))
        (contDiffAt_snd.prodMk (hf.of_le (by simp)))
    exact (((ha1.contDiffAt.comp x contDiffAt_fst).mul (hG1.contDiffAt.comp x h1)).smul h2).add
      (((ha2.contDiffAt.comp x contDiffAt_fst).mul (hG2.contDiffAt.comp x h1)).smul h3)
  · rw [(hβ'.congr_of_eventuallyEq hβ).fderiv, hext]
    obtain ⟨h3, h4, h5⟩ := hsub.self_of_nhds
    obtain ⟨h6, h7⟩ := h₁ x.2 (f x) (g x) (fderiv ℝ f x) (fderiv ℝ g x) hfx hgx hfg hL hL'
    obtain ⟨h8, h9⟩ := h₂ x.2 (f x) hfx
    have h10 (v : ℝ × ℝ) : ((f x - g x)⁻¹ • (fderiv ℝ f x - fderiv ℝ g x)) v =
        (fderiv ℝ f x - fderiv ℝ g x) v / (f x - g x) := by
      rw [smul_apply, smul_eq_mul, div_eq_inv_mul]
    simp only [h3, h4, h5, ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, h10]
    have hg0 := norm_nonneg (fderiv ℝ g x)
    set l := Real.log ‖f x - g x‖
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h7
      (mul_nonneg ha0 hG0)) (neg_abs_le _)) (neg_abs_le _)) (neg_abs_le _))
    have t1 : a x.1 * G₀ l * (c * (‖fderiv ℝ f x - fderiv ℝ g x‖ / ‖f x - g x‖) ^ 2 -
        (C₁ + C₂) * (1 + ‖fderiv ℝ g x‖) ^ 2) ≤ a x.1 * G₀ l *
          (c * (‖fderiv ℝ f x - fderiv ℝ g x‖ / ‖f x - g x‖) ^ 2 -
            C₁ * (1 + ‖fderiv ℝ g x‖) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha0 hG0)
      gcongr
      exact le_add_of_nonneg_right hC₂
    have t2 : |a'' x.1 * G₂ l * heightForm K (x.2, f x) (0, 1)| ≤
        |a'' x.1| * |G₂ l| * (C₁ + C₂) := by
      rw [abs_mul, abs_mul]
      gcongr
      exact ((heightForm K (x.2, f x)).unit_le_opNorm _ (by simp [Prod.norm_def])).trans
        (h8.trans (le_add_of_nonneg_left hC₁))
    simp only [← sub_eq_add_neg]
    refine sub_le_sub (sub_le_sub (sub_le_sub t1 t2) ?_) ?_
    · rw [abs_mul, abs_mul]
      gcongr
      exact h6.trans (by gcongr; exact le_add_of_nonneg_right hC₂)
    · rw [abs_mul, abs_mul]
      gcongr
      exact (h9 (fderiv ℝ f x)).trans (by gcongr; exact le_add_of_nonneg_left hC₁)

/-- The cut-off keeps the quotients by small distances bounded. -/
theorem smoothTransition_mul_div_le {R T : ℝ} (hT : 0 < T) (δ : ℂ) {D : ℝ} (hD : 0 ≤ D) :
    Real.smoothTransition (1 + (Real.log ‖δ‖ + R) / T) * (D / ‖δ‖) ≤ Real.exp (R + T) * D := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp only [norm_zero, div_zero, mul_zero]
    positivity
  rcases lt_or_ge (1 + (Real.log ‖δ‖ + R) / T) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h.le, zero_mul]
    positivity
  · have h1 : -(R + T) ≤ Real.log ‖δ‖ := by
      have : 0 ≤ (1 + (Real.log ‖δ‖ + R) / T) * T := mul_nonneg h hT.le
      have h2 : (1 + (Real.log ‖δ‖ + R) / T) * T = T + (Real.log ‖δ‖ + R) := by field_simp
      linarith
    have h3 : ‖δ‖⁻¹ ≤ Real.exp (R + T) := by
      rw [inv_le_comm₀ (norm_pos_iff.2 hδ) (Real.exp_pos _), ← Real.exp_neg,
        ← Real.le_log_iff_exp_le (norm_pos_iff.2 hδ)]
      exact h1
    calc _ ≤ 1 * (D / ‖δ‖) := by gcongr; exact Real.smoothTransition.le_one _
      _ ≤ _ := by
        rw [one_mul, div_eq_inv_mul]
        gcongr

end EmbeddedContact.Ends
