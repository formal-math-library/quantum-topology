/-
No involutions in the group of a compact irreducible piece of space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.PieceTorsion

/-!
# The group of a piece has no involutions

A compact connected manifold in space is orientable and has boundary, so when it is irreducible
its fundamental group has no involutions, as the developing coordinates of the coned gluing ask.

## Main results

* `LowDimensionalTopology.Tower.eq_one_of_mul_self_piece_in_space`.
-/

open Set

namespace LowDimensionalTopology.Tower

/-- **A compact connected irreducible manifold in space has no involutions in its group.** -/
theorem eq_one_of_mul_self_piece_in_space {M : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact M)
    (hman : TopManifold.IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    [PathConnectedSpace M] {x₀ : M} {p : FundamentalGroup M x₀} (hp : p * p = 1) : p = 1 := by
  have := isCompact_iff_compactSpace.1 hc
  obtain ⟨y, hy⟩ : (frontier M).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨x₀, x₀.2⟩, hc.ne_univ⟩
  refine NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_component
    (isOrientableManifold_of_isClosed hc.isClosed hman) hirr
    ⟨⟨y, hc.isClosed.frontier_subset hy⟩, ?_, ?_⟩ hp
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · rw [← hman.boundary_eq_other]
    exact (mem_boundary_iff_mem_frontier hc.isClosed hman _).2 hy

end LowDimensionalTopology.Tower
