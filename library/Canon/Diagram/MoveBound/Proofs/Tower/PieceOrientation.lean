/-
The group of a structure on a piece in space preserves orientation.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset

/-!
# Orientation of a piece

The interior of a three-manifold in space is open in space, so it is orientable, and the group of a
complete structure on it consists of the isometries of matrices: the hypothesis on orientation of
the bounded holonomy.

## Main results

* `LowDimensionalTopology.Tower.exists_toIsometryEquiv_eq_of_piece`
-/

noncomputable section

open Set Topology TopManifold Hyperbolic
open scoped MatrixGroups

namespace LowDimensionalTopology.Tower

/-- **A piece in space is oriented.** -/
theorem exists_toIsometryEquiv_eq_of_piece {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsTopologicalManifold 3 P)
    (S : CompleteStructure ↥(univ \ boundary 3 P : Set P)) (γ : otherGroup S.Γ) :
    ∃ A : SL(2, ℂ), Canon.UpperHalfSpace3.toIsometryEquiv A = γ.1 := by
  refine S.exists_toIsometryEquiv_eq
    (Canon.isOrientableManifold_of_isOpenEmbedding (f := fun x => x.1.1)
      ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩) γ
  convert isOpen_interior (s := P) using 1
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    rw [← self_sdiff_frontier]
    refine ⟨x.2, fun hf => hx.2 ?_⟩
    rw [boundary_eq_preimage_frontier hP]
    exact hf
  · refine ⟨⟨⟨y, interior_subset hy⟩, mem_univ _, fun hb => ?_⟩, rfl⟩
    rw [boundary_eq_preimage_frontier hP] at hb
    exact (disjoint_interior_frontier).le_bot ⟨hy, hb⟩

end LowDimensionalTopology.Tower

end
