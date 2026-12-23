/-
Pieces whose frontier matches the boundary of the target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCut

/-!
# Matched pieces

A piece over a target is matched when its map of the frontier carries every vertex to a vertex.
Then the map is simplicial and one to one, so a surface that crosses every edge of the target at
most once is met by the frontier in the middles of edges.

## Main definitions

* `LowDimensionalTopology.Tower.IsCrossed`: the edges that cross a surface.
* `LowDimensionalTopology.Tower.IsMatchedPiece`: matched pieces.
-/

open Set Function NormalSurface NormalSurfaces Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A crossed edge of an edge-once surface. -/
def IsCrossed {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (y : τ × Fin 10 → ℕ) (a b : Fin N) :
    Prop :=
  ∃ t i j, V t i = a ∧ V t j = b ∧ edgeGaps y t i j = 2

/-- A pulled piece whose map of the frontier is simplicial. -/
structure IsMatchedPiece (s : ℕ) (dY : ℕ × List (List ℕ)) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ) (d : ℕ × List (List ℕ))
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : Fin (d.1 + 1) → Fin (dY.1 + 1))
    (π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))) : Prop
    extends IsPulledPiece s dY X g d P f π where
  vertex_frontier : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → ∀ i, u i ≠ 0 →
    g (P (Pi.single i 1)) = Pi.single (f i) 1

end LowDimensionalTopology.Tower
