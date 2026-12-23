/-
Linear changes of coordinates for almost complex structures.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxDeriv
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickForm

/-!
# Linear coordinates

* `EmbeddedContact.exists_isNearlyStandard_comp`: an almost complex structure is nearly the standard
  one near a point in suitable linear coordinates.
* `EmbeddedContact.boxForm_comp`: two-forms in composed coordinates.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- **Linear coordinates** near a point in which an almost complex structure is nearly the standard
one. -/
theorem exists_isNearlyStandard_comp {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V : Set (ℂ × ℂ)}
    (hV : IsOpen V) (hJ : ContDiffOn ℝ ∞ J V) (hJJ : ∀ p ∈ V, ∀ x, J p (J p x) = -x) {p₀ : ℂ × ℂ}
    (hp₀ : p₀ ∈ V) : ∃ (L : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) (ρ K : ℝ), 0 < ρ ∧
      (∀ q ∈ ball 0 ρ, p₀ + L q ∈ V) ∧ IsNearlyStandard (fun q => (L.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ).comp
        ((J (p₀ + L q)).comp (L : ℂ × ℂ →L[ℝ] ℂ × ℂ))) K (ball 0 ρ) := by
  obtain ⟨w, L, hL⟩ := exists_equiv_coprod (J := J p₀) (D := complexSpan (J p₀) (1, 0)) (by simp)
    (hJJ p₀ hp₀) (fun h => by simpa [complexSpan_apply] using DFunLike.congr_fun h 1)
    (complexSpan_I_mul (hJJ p₀ hp₀) _)
  have hLI (x : ℂ × ℂ) : J p₀ (L x) = L (I • x) := by
    have h1 (v : ℂ × ℂ) : L v = complexSpan (J p₀) (1, 0) v.1 + complexSpan (J p₀) w v.2 :=
      DFunLike.congr_fun hL v
    rw [h1, h1, map_add, ← complexSpan_I_mul (hJJ p₀ hp₀), ← complexSpan_I_mul (hJJ p₀ hp₀)]
    rfl
  let Ψ (q : ℂ × ℂ) : ℂ × ℂ := p₀ + L q
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_const.add L.contDiff
  have hΨ0 : Ψ 0 = p₀ := by simp [Ψ]
  let J₁ (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (L.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ).comp
    ((J (Ψ q)).comp (L : ℂ × ℂ →L[ℝ] ℂ × ℂ))
  have hV' : Ψ ⁻¹' V ∈ 𝓝 0 := (hV.preimage hΨ.continuous).mem_nhds (by rwa [mem_preimage, hΨ0])
  have hJ₁ : ContDiffAt ℝ ∞ J₁ 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun q => J (Ψ q)) 0 :=
      (hJ.contDiffAt (hΨ0.symm ▸ hV.mem_nhds hp₀)).comp 0 hΨ.contDiffAt
    exact contDiffAt_const.clm_comp (h1.clm_comp contDiffAt_const)
  have h0 : J₁ 0 = I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := ContinuousLinearMap.ext fun x => by
    change L.symm (J (Ψ 0) (L x)) = I • x
    rw [hΨ0, hLI, L.symm_apply_apply]
  obtain ⟨K, N, hN, hK⟩ := (hJ₁.of_le (by simp)).exists_lipschitzOnWith
  have h1 : ∀ᶠ q in 𝓝 0, ‖J₁ q - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ < 1 / 8 := by
    have h2 := hJ₁.continuousAt.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8))
    simpa only [h0, mem_ball, dist_eq_norm] using h2
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.and hN).and hV')
  refine ⟨L, ρ, K, hρ, fun q hq => (h2 q hq).2, fun q hq x => ?_, fun q hq x => ?_,
    fun p q hp hq => ?_⟩
  · change L.symm (J (Ψ q) (L (L.symm (J (Ψ q) (L x))))) = -x
    rw [L.apply_symm_apply, hJJ _ (h2 q hq).2, map_neg, L.symm_apply_apply]
  · refine ((J₁ q - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)).le_of_opNorm_le
      (h2 q hq).1.1.le x).trans_eq ?_
    ring
  · have h3 := hK.dist_le_mul p (h2 p hp).1.2 q (h2 q hq).1.2
    rwa [dist_eq_norm, dist_eq_norm] at h3

/-- A two-form in composed coordinates. -/
theorem boxForm_comp {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Φ : ℂ × ℂ → ℝ × M} {Ψ : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ}
    (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 Φ (Ψ p)) (hΨ : DifferentiableAt ℝ Ψ p) :
    boxForm (Φ ∘ Ψ) τ p = (boxForm Φ τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p) := by
  have h1 : boxDeriv (Φ ∘ Ψ) p = (boxDeriv Φ (Ψ p)).comp (fderiv ℝ Ψ p) := boxDeriv_comp hΦ hΨ
  rw [boxForm, h1]
  rfl

end EmbeddedContact
