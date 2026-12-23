/-
The fibres of a thick curve over a disc.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.EmbeddedContact.ThickCurve.Fibre
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fibre integrals of closed two-forms

Let `τ` be a closed two-form on the product of two discs that vanishes far from the zero section.
The integrals of functions against `τ` over the fibres depend smoothly on the fibre, and their
derivatives are bounded by the mass of the fibre.

## Main results

* `EmbeddedContact.contDiffOn_integral_fibre`, `EmbeddedContact.norm_fderiv_integral_fibre_le`: the
  integrals over the fibres.
* `EmbeddedContact.IsThickCurve.exists_integral_ball_eq`: for thick curves the integrals over round
  discs in the fibres are integers.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace EmbeddedContact

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {h : ℂ → ℂ} {r R : ℝ}

/-- Integrals over the fibres are smooth. -/
theorem contDiffOn_integral_fibre (hτ : ContDiffOn ℝ ∞ τ (ball 0 r ×ˢ ball 0 R)) (hR : 1 < R)
    (h0 : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R, 1 < ‖p.2‖ → τ p = 0) (hh : ContDiff ℝ ∞ h) :
    ContDiffOn ℝ ∞ (fun x => ∫ z in ball 0 R, (τ (x, z) ![(0, 1), (0, I)] : ℂ) * h z)
      (ball 0 r) := by
  have hF : ContDiffOn ℝ ∞ (fun p => (τ p ![(0, 1), (0, I)] : ℂ) * h p.2)
      (ball 0 r ×ˢ ball 0 R) :=
    (ofRealCLM.contDiff.comp_contDiffOn
      ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).contDiff.comp_contDiffOn
        hτ)).mul (hh.comp contDiff_snd).contDiffOn
  refine (ParametricSetIntegral.contDiffOn_setIntegral (μ := volume) (w := fun _ => 1) isOpen_ball
    isOpen_ball.uniqueDiffOn (isCompact_closedBall (0 : ℂ) 1) (closedBall_subset_ball hR)
    continuousOn_const hF).congr fun x hx => ?_
  simp only [one_smul]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (closedBall_subset_ball hR) fun z hz => ?_
  rw [h0 (x, z) ⟨hx, hz.1⟩ (by simpa using hz.2)]
  simp

/-- Two-forms are integrable on the fibres. -/
theorem integrableOn_fibre (hτ : ContDiffOn ℝ ∞ τ (ball 0 r ×ˢ ball 0 R)) (hR : 1 < R)
    (h0 : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R, 1 < ‖p.2‖ → τ p = 0) {x : ℂ} (hx : x ∈ ball 0 r) :
    IntegrableOn (fun z => τ (x, z)) (ball 0 R) :=
  ((hτ.continuousOn.comp (f := fun z => (x, z)) (by fun_prop) fun z hz =>
    ⟨hx, closedBall_subset_ball hR hz⟩).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).of_forall_sdiff_eq_zero measurableSet_ball fun z hz =>
        h0 (x, z) ⟨hx, hz.1⟩ (by simpa using hz.2)

/-- The derivatives of integrals over the fibres are bounded by the mass. -/
theorem norm_fderiv_integral_fibre_le (hτ : ContDiffOn ℝ ∞ τ (ball 0 r ×ˢ ball 0 R)) (hR : 1 < R)
    (hd : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R, extDeriv τ p = 0)
    (h0 : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R, 1 < ‖p.2‖ → τ p = 0) (hh : ContDiff ℝ ∞ h)
    {C : ℝ} (hC : ∀ z ∈ ball 0 R, ‖fderiv ℝ h z‖ ≤ C) {x : ℂ} (hx : x ∈ ball 0 r) :
    ‖fderiv ℝ (fun x => ∫ z in ball 0 R, (τ (x, z) ![(0, 1), (0, I)] : ℂ) * h z) x‖ ≤
      2 * C * ∫ z in ball 0 R, ‖τ (x, z)‖ := by
  have hsub : ball x (r - ‖x‖) ×ˢ ball (0 : ℂ) R ⊆ ball 0 r ×ˢ ball 0 R :=
    prod_mono_left (ball_subset_ball' (by rw [dist_zero_right]; linarith))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self (zero_lt_one.trans hR)))
  obtain ⟨D, hD, hDb⟩ := hasFDerivAt_integral_fibre (w₀ := x) (R := R) (R' := (1 + R) / 2)
    (sub_pos.2 (mem_ball_zero_iff.1 hx)) (hτ.mono hsub) (fun p hp => hd p (hsub hp)) (by linarith)
    (fun p hp hp₁ => h0 p (hsub hp) (by linarith)) hh
  have hM : 0 ≤ ∫ z in ball 0 R, ‖τ (x, z)‖ := integral_nonneg fun _ => norm_nonneg _
  rw [hD.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  rw [hDb, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_fibre hτ hR h0 hx).norm.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
  have h₁ (v w : ℂ × ℂ) : ‖(τ (x, z) ![v, w] : ℂ)‖ ≤ ‖τ (x, z)‖ * (‖v‖ * ‖w‖) := by
    rw [norm_real]
    simpa using (τ (x, z)).le_opNorm ![v, w]
  have h₂ := h₁ (0, I) (b, 0)
  have h₃ := h₁ (b, 0) (0, 1)
  have h₄ := (fderiv ℝ h z).le_of_opNorm_le (hC z hz) 1
  have h₅ := (fderiv ℝ h z).le_of_opNorm_le (hC z hz) I
  simp only [Prod.norm_mk, norm_zero, norm_I, norm_one, mul_one, one_mul, zero_le_one,
    sup_of_le_right, norm_nonneg, sup_of_le_left] at h₂ h₃ h₄ h₅
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ ‖τ (x, z)‖ * ‖b‖ * C + ‖τ (x, z)‖ * ‖b‖ * C := by gcongr
    _ = _ := by ring

/-- The integrals over all fibres agree. -/
theorem integral_fibre_eq (hτ : ContDiffOn ℝ ∞ τ (ball 0 r ×ˢ ball 0 R)) (hR : 1 < R)
    (hd : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R, extDeriv τ p = 0)
    (h0 : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R, 1 < ‖p.2‖ → τ p = 0) {x y : ℂ}
    (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) :
    ∫ z in ball 0 R, τ (x, z) ![(0, 1), (0, I)] = ∫ z in ball 0 R, τ (y, z) ![(0, 1), (0, I)] := by
  have h₁ := contDiffOn_integral_fibre hτ hR h0 (contDiff_const (c := (1 : ℂ)))
  have h₂ := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (h₁.differentiableOn (by simp)) (fun x hx => norm_le_zero_iff.1
      ((norm_fderiv_integral_fibre_le hτ hR hd h0 (contDiff_const (c := (1 : ℂ))) (C := 0)
        (by simp) hx).trans_eq (by simp))) hx hy
  simp only [mul_one] at h₂
  have h₃ (x : ℂ) : ∫ z in ball 0 R, (τ (x, z) ![(0, 1), (0, I)] : ℂ) =
      ((∫ z in ball 0 R, τ (x, z) ![(0, 1), (0, I)] : ℝ) : ℂ) := integral_ofReal
  rw [h₃, h₃] at h₂
  exact_mod_cast h₂

/-- The integrals of a thick curve over round discs in the fibres are integers. -/
theorem IsThickCurve.exists_integral_ball_eq {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε : ℝ}
    {U Z : Set (ℂ × ℂ)} {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (h : IsThickCurve J K ε U Z τ)
    {x p : ℂ} {r : ℝ} (hr : 0 < r) (hU : ∀ z ∈ closedBall p r, (x, z) ∈ U)
    (hZ : ∀ z, dist z p = r → (x, z) ∉ Z) :
    ∃ m : ℤ, ∫ z in ball p r, τ (x, z) ![(0, 1), (0, I)] = m := by
  let L : ℂ →L[ℝ] ℂ × ℂ := (0 : ℂ →L[ℝ] ℂ).prod (r • ContinuousLinearMap.id ℝ ℂ)
  have hL (z : ℂ) : (x, p) + L z = (x, p + r • z) := Prod.ext (add_zero x) rfl
  have hdist (z : ℂ) : dist (p + r • z) p = r * ‖z‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  obtain ⟨m, hm⟩ := h.exists_integral_eq (x, p) L (fun z hz => by
    rw [hL]
    exact hU _ (by
      rw [mem_closedBall, hdist]
      exact mul_le_of_le_one_right hr.le hz)) fun z hz => by
    rw [hL]
    exact hZ _ (by rw [hdist, hz, mul_one])
  refine ⟨m, hm ▸ ?_⟩
  have h₁ (z : ℂ) : τ ((x, p) + L z) ![L 1, L I] =
      r ^ 2 * τ (x, p + r • z) ![(0, 1), (0, I)] := by
    have e₁ : L 1 = r • (0, 1) := by simp [L]
    have e₂ : L I = r • (0, I) := by simp [L]
    rw [hL, ← apply_smul_pair, e₁, e₂]
  simp only [h₁]
  have h₂ := Measure.setIntegral_comp_smul_of_pos volume
    (fun z => τ (x, p + z) ![(0, 1), (0, I)]) (ball (0 : ℂ) 1) hr
  rw [smul_unitBall_of_pos hr, Complex.finrank_real_complex] at h₂
  have h₃ := (measurePreserving_add_left volume p).setIntegral_preimage_emb
    (measurableEmbedding_addLeft p) (fun z => τ (x, z) ![(0, 1), (0, I)]) (ball p r)
  rw [preimage_add_ball, sub_self] at h₃
  rw [integral_const_mul, h₂, h₃, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

end EmbeddedContact
