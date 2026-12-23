/-
An outward collar of the boundary sphere of a ball: proof.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.OpenBicollar
import Canon.Bridge.Proofs.Export.Waldhausen.OuterCollar
import Canon.Export.Waldhausen.OuterCollar.Statements

/-!
# Outward collars

The proof of `Export.exists_outer_collar`.
-/

open Set Metric Topology

namespace Export

/-- A bicollared sphere bounding a ball has a bicollar with positive half outside the ball.

Route: the argument of the older `Canon.IsTwoSided.exists_outer_collar`, redone in
`Export.exists_outer_collar_of_boundary_eq_empty` with its invariance of domain
(`Canon.isOpenMap_of_injective_interior`) used inside the bicollar alone; the open bicollar comes
from the closed one by `Export.isTwoSided_other_of_isCompact`. Departure: no Euclidean charts of
`N` are assumed, only that it has no boundary points. -/
theorem exists_outer_collar_proved {N : Type*} [TopologicalSpace N] [T2Space N]
    (hN : TopManifold.boundary 3 N = ∅) {Z : Set N}
    (hZ : Nonempty (Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hZ₂ : Manifold3.IsTwoSided Z) {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
    (hf : IsEmbedding f) (hfZ : f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = Z) :
    ∃ d : Z × Ioo (-1 : ℝ) 1 → N, IsOpenEmbedding d ∧
      (∀ z : Z, d (z, ⟨0, by simp⟩) = z) ∧
      ∀ q : Z × Ioo (-1 : ℝ) 1, 0 < (q.2 : ℝ) → d q ∉ range f :=
  exists_outer_collar_of_boundary_eq_empty hN hZ
    (isTwoSided_other_of_isCompact (Canon.isCompact_and_isConnected_of_homeomorph hZ).1 hZ₂)
    hf hfZ

end Export
