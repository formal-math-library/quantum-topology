/-
Diffeomorphisms of the plane with a given germ and small support.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Diffeomorphisms with a given germ

A smooth map of the plane which fixes a point and has positive Jacobian there agrees near it with
an orientation preserving diffeomorphism of the plane whose support is as small as one likes: the
linear part has compact support by the disc theorem and shrinks by scaling, and what remains has
the identity as its differential.

## Main result

* `FloerAnalysis.exists_germDiffeo`: the diffeomorphism.
-/

open Set Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

/-- A linear map of positive determinant is, near a point, an orientation preserving
diffeomorphism of the plane with arbitrarily small support, centred at that point. -/
theorem exists_linearDiffeo {L : ℂ →L[ℝ] ℂ} (hL : 0 < L.det) (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ (∀ᶠ z in 𝓝 a, F z = a + L (z - a)) ∧
      ∀ z, ρ ≤ dist z a → F z = z := by
  have hbij : ∀ x ∈ (univ : Set ℂ), Function.Bijective (fderiv ℝ L x) := fun x _ => by
    rw [L.fderiv]
    exact (L.toContinuousLinearEquivOfDetNeZero hL.ne').bijective
  obtain ⟨Θ, hΘ, hΘL⟩ := Manifold.exists_supportedFamily_eqOn_ball isOpen_univ (subset_univ _)
    L.contDiff.contDiffOn ((L.toContinuousLinearEquivOfDetNeZero hL.ne').injective.injOn) hbij
    (by rw [L.fderiv]; exact hL)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨C, hC, -, hid⟩ := hΘ.2.2.2
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hout : ∀ u : ℂ, R < ‖u‖ → Θ 1 u = u := fun u hu =>
    hid 1 u fun hm => (hCR u hm).not_gt hu
  set s : ℝ := ρ / (2 * R) with hs
  have hs0 : 0 < s := by positivity
  let f : (ℂ → ℂ) → ℂ → ℂ := fun g z => a + s • g (s⁻¹ • (z - a))
  have hf : ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (f g) := fun g hg =>
    contDiff_const.add ((hg.comp ((contDiff_id.sub contDiff_const).const_smul _)).const_smul _)
  have hff : ∀ g g' : ℂ → ℂ, (∀ u, g' (g u) = u) → ∀ z, f g' (f g z) = z := fun g g' h z => by
    simp only [f, add_sub_cancel_left, inv_smul_smul₀ hs0.ne', h, smul_inv_smul₀ hs0.ne',
      add_sub_cancel]
  let F : ℂ ≃ₜ ℂ :=
    { toFun := f (Θ 1)
      invFun := f (Θ' 1)
      left_inv := hff _ _ fun u => (hinv 1 u).1
      right_inv := hff _ _ fun u => (hinv 1 u).2
      continuous_toFun := (hf _ (hΘ.contDiff 1)).continuous
      continuous_invFun := (hf _ (hΘ'.contDiff 1)).continuous }
  refine ⟨F, ⟨hf _ (hΘ.contDiff 1), hf _ (hΘ'.contDiff 1), fun z => ?_⟩, ?_, fun z hz => ?_⟩
  · have h : HasFDerivAt (f (Θ 1)) (fderiv ℝ (Θ 1) (s⁻¹ • (z - a))) z := by
      have h1 : HasFDerivAt (Θ 1) (fderiv ℝ (Θ 1) (s⁻¹ • (z - a))) (s⁻¹ • (z - a)) :=
        ((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt
      have h2 := (((h1.comp z (((hasFDerivAt_id z).sub_const a).const_smul s⁻¹)).const_smul
        s).const_add a)
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [smul_inv_smul₀ hs0.ne']
    show 0 < (fderiv ℝ (f (Θ 1)) z).det
    rw [h.fderiv]
    exact hΘ.det_fderiv_pos 1 _
  · have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), Θ 1 u = L u :=
      (eventually_nhdsSet_iff_forall.1 hΘL) 0 (mem_closedBall_self zero_le_one)
    have ht : Tendsto (fun z : ℂ => s⁻¹ • (z - a)) (𝓝 a) (𝓝 0) := by
      have hc : Continuous fun z : ℂ => s⁻¹ • (z - a) := by fun_prop
      exact hc.tendsto' a 0 (by simp)
    filter_upwards [ht.eventually h1] with z hz
    show a + s • Θ 1 (s⁻¹ • (z - a)) = _
    rw [hz, map_smul, smul_inv_smul₀ hs0.ne']
  · show a + s • Θ 1 (s⁻¹ • (z - a)) = z
    rw [hout _ ?_, smul_inv_smul₀ hs0.ne', add_sub_cancel]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), ← dist_eq_norm,
      lt_inv_mul_iff₀ hs0, hs]
    field_simp
    nlinarith

/-- **Diffeomorphisms with a given germ.**  A map smooth near `a` which fixes `a` and has positive
Jacobian there agrees near `a` with an orientation preserving diffeomorphism of the plane which is
the identity outside the disc of radius `ρ` about `a`. -/
theorem exists_germDiffeo {H : ℂ → ℂ} {a : ℂ} (hH : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ H z)
    (ha : H a = a) (hdet : 0 < (fderiv ℝ H a).det) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ (∀ᶠ z in 𝓝 a, F z = H z) ∧
      ∀ z, ρ ≤ dist z a → F z = z := by
  set L : ℂ →L[ℝ] ℂ := fderiv ℝ H a with hL
  set e := L.toContinuousLinearEquivOfDetNeZero hdet.ne' with he
  have happly : ∀ v, L (e.symm v) = v := fun v => e.apply_symm_apply v
  set K : ℂ → ℂ := fun z => a + e.symm (H z - a) with hK
  have hKs : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ K z := hH.mono fun z hz =>
    contDiffAt_const.add (e.symm.contDiff.contDiffAt.comp z (hz.sub contDiffAt_const))
  have hKd : fderiv ℝ K a = ContinuousLinearMap.id ℝ ℂ := by
    have h0 : HasFDerivAt H L a := (hH.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt K (e.symm.toContinuousLinearMap.comp L) a :=
      (e.symm.hasFDerivAt.comp a (h0.sub_const a)).const_add a
    rw [h.fderiv]
    ext v
    exact e.symm_apply_apply v
  obtain ⟨δ, hδ, hδρ, G, hG, hGK, hG0⟩ :=
    PlaneDiffeo.exists_isOrientedDiffeo_eq_near hKs (by simp [hK, ha]) hKd (half_pos hρ)
  obtain ⟨F, hF, hFL, hF0⟩ := exists_linearDiffeo hdet a hρ
  refine ⟨G.trans F, hG.trans hF, ?_, fun z hz => ?_⟩
  · have hGa : G a = a := by
      rw [hGK a (by simpa using hδ.le), hK]
      simp [ha]
    filter_upwards [(G.continuous.tendsto' a a hGa).eventually hFL,
      closedBall_mem_nhds a hδ] with z h1 h2
    rw [Homeomorph.trans_apply, h1, hGK z h2]
    simp [hK, happly]
  · rw [Homeomorph.trans_apply, hG0 z (by linarith), hF0 z hz]

end FloerAnalysis

end
