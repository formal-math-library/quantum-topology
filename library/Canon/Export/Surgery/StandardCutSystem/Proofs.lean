/-
The circles round the holes of the standard surface form a cut system: the proof.
-/
import Canon.Export.Surgery.StandardCutSystem.Statements
import Canon.Lemmas.Export.Surgery.HoleCircles
import Canon.Lemmas.Manifold3.AnnuliBand
import Canon.Lemmas.Surface.TypeCompact

/-!
# A cut system of the standard surface

The circles are the rims of the holes in the plane of symmetry; the lemmas on hole circles give
the curves, the annuli about them and the sphere that is left.
-/

open scoped Manifold ContDiff
open Function

namespace Export

/-- The rims of the holes of the standard surface form a cut system.

Route: departure from `Canon.StandardSurface.exists_isCutSystem` of
`Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus`, which lives on another model of
the surface: the curves are treated directly by `Export.HoleCircles.isSimpleClosedCurve_circle`,
`Export.HoleCircles.exists_isSmoothEmbedding`, `Export.HoleCircles.isOfType_compl_iUnion`
(connected complement) and `Export.HoleCircles.exists_annuli` (the sphere with `2 g` holes), whose annuli are one band
about the union by `AnnuliBand.isCutAlong_iUnion`. -/
theorem exists_cutSystem_standard_proved (g : ℕ) :
    ∃ c : Fin g → Set (Surface.standard g), (∀ i, Surface.IsSimpleClosedCurve (c i)) ∧
      (∀ i, c i = {q : Surface.standard g | q.1 2 = 0 ∧
          (q.1 0 - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + q.1 1 ^ 2 = (1 / (3 * (g : ℝ))) ^ 2}) ∧
      (∀ i, ∃ γ : Circle → EuclideanSpace ℝ (Fin 3),
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧ Set.range γ = Subtype.val '' c i) ∧
      Pairwise (Disjoint on c) ∧ IsConnected (⋃ i, c i)ᶜ ∧
      ∃ K : Set (Surface.standard g), Manifold3.IsCutAlong (⋃ i, c i) K ∧
        Surface.IsOfType K 0 (2 * g) 0 := by
  refine ⟨HoleCircles.circle g, HoleCircles.isSimpleClosedCurve_circle, fun i => ?_,
    HoleCircles.exists_isSmoothEmbedding, HoleCircles.pairwise_disjoint,
    isConnected_iff_connectedSpace.2 (HoleCircles.isOfType_compl_iUnion g).connectedSpace, ?_⟩
  · ext q
    simp [HoleCircles.circle, Surface.StandardModel.hole, sub_eq_zero]
  · obtain ⟨A, hA, hcore, hdisj, htype⟩ := HoleCircles.exists_annuli g
    exact ⟨_, AnnuliBand.isCutAlong_iUnion A hA hcore hdisj, htype⟩

end Export
