/-
Smooth structures on compact topological three-manifolds.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# Smooth structures on topological three-manifolds

Handles can be straightened, so a compact Hausdorff space locally homeomorphic to space is charted
by a smooth atlas.

## Main results

* `Bridge.exists_smoothStructure`: a compact space locally homeomorphic to space has a smooth
  structure.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

/-- A compact Hausdorff space locally homeomorphic to space has a smooth structure. -/
theorem exists_smoothStructure {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (hY : ∀ y : Y, ∃ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y, IsManifold (𝓡 3) ∞ Y := by
  have : IsEmpty (⊥ : Opens (EuclideanSpace ℝ (Fin 3))) := ⟨fun p => p.2.elim⟩
  obtain ⟨W, cs, hW, hsub, -⟩ := Canon.Smoothing.exists_smoothNeighbourhood
    Canon.Smoothing.handleStraightens
    (P := (⊥ : Opens (EuclideanSpace ℝ (Fin 3)))) (j := fun p => p.2.elim)
    (Topology.IsOpenEmbedding.of_isEmpty _)
    (K := ∅) isCompact_empty isCompact_univ fun y _ => hY y
  let h : (W : Set Y) ≃ₜ Y :=
    (Homeomorph.setCongr (univ_subset_iff.1 hsub)).trans (Homeomorph.Set.univ Y)
  let cs' : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  exact ⟨cs', Manifold.isManifold_chartedSpace h.isLocalHomeomorph h.surjective
    (Manifold.hasContMDiffTransitions_of_injective h.injective)⟩

end Bridge

end
