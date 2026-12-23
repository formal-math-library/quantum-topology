/-
Motions of the cube one after the other.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PathMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RayFrame
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion

/-!
# Motions of the cube composed

Two motions of the cube, each supported in a compact set of its inside and with differentials that
keep the orientation, give one such motion when they are made one after the other.

## Main results

* `FurtherProofs.Orbifold.exists_motion_comp`: two motions of the cube one after the other.
-/

open Set Filter Function Topology RibbonGraphB FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Two motions of the cube one after the other** are a motion of the cube. -/
theorem exists_motion_comp {G₁ G₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K₁ K₂ : Set (ℝ × ℝ × ℝ)}
    (h₁ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G₁ z.1 z.2)
    (h₂ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G₂ z.1 z.2)
    (hK₁ : IsCompact K₁ ∧ K₁ ⊆ openCube) (hK₂ : IsCompact K₂ ∧ K₂ ⊆ openCube)
    (h₁0 : ∀ x, G₁ 0 x = x) (h₂0 : ∀ x, G₂ 0 x = x)
    (h₁id : ∀ t, ∀ x ∉ K₁, G₁ t x = x) (h₂id : ∀ t, ∀ x ∉ K₂, G₂ t x = x)
    (h₁i : ∀ t, Injective (G₁ t)) (h₂i : ∀ t, Injective (G₂ t))
    (h₁d : ∀ t x, 0 < det3 (fderiv ℝ (G₁ t) x (1, 0, 0)) (fderiv ℝ (G₁ t) x (0, 1, 0))
      (fderiv ℝ (G₁ t) x (0, 0, 1)))
    (h₂d : ∀ t x, 0 < det3 (fderiv ℝ (G₂ t) x (1, 0, 0)) (fderiv ℝ (G₂ t) x (0, 1, 0))
      (fderiv ℝ (G₂ t) x (0, 0, 1))) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, G t x = G₂ t (G₁ t x)) ∧
      ∀ t x v, fderiv ℝ (G t) x v = fderiv ℝ (G₂ t) (G₁ t x) (fderiv ℝ (G₁ t) x v) := by
  have hd : ∀ {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) → ∀ t, Differentiable ℝ (H t) :=
    fun hH t => (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hf : ∀ t x, fderiv ℝ (fun y => G₂ t (G₁ t y)) x =
      (fderiv ℝ (G₂ t) (G₁ t x)).comp (fderiv ℝ (G₁ t) x) := fun t x =>
    fderiv_comp x (hd h₂ t _) (hd h₁ t x)
  refine ⟨fun t x => G₂ t (G₁ t x), K₁ ∪ K₂, h₂.comp (contDiff_fst.prodMk h₁),
    hK₁.1.union hK₂.1, union_subset hK₁.2 hK₂.2, fun x => by simp [h₁0, h₂0], fun t x hx => ?_,
    fun t => (h₂i t).comp (h₁i t), fun t x => ?_, fun t x => rfl, fun t x v => by rw [hf]; rfl⟩
  · simp only [mem_union, not_or] at hx
    simp only [h₁id t x hx.1, h₂id t x hx.2]
  · have e₁ := h₁d t x
    have e₂ := h₂d t (G₁ t x)
    rw [← clm_det_eq_det3] at e₁ e₂ ⊢
    rw [hf]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      at e₁ e₂ ⊢
    exact mul_pos e₂ e₁

end FurtherProofs.Orbifold

end
