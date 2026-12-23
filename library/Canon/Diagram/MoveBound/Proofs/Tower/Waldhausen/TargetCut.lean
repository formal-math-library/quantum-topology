/-
The surface along which the target of a level is cut.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Lemmas.NormalSurfaces.Crushing.Levels

/-!
# Cuts of a target

A target is subdivided so that a two-sided π₁-injective surface crosses every edge at most once;
what its open bands leave is the target of a smaller height.

## Main definitions

* `LowDimensionalTopology.Tower.IsSubdividedTarget`: a subdivision of a target.
* `LowDimensionalTopology.Tower.IsTargetCut`: the surface of a cut.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- `R` carries the space of `d` linearly and one to one onto that of `dY`; as a linear map of
weights it carries every tetrahedron into one. -/
structure IsSubdividedTarget (s : ℕ) (dY d : ℕ × List (List ℕ))
    (R : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ) : Prop where
  isList : IsTetrahedronList d
  card_tetraList_le : (tetraList d).length ≤ s
  card_label_le : d.1 ≤ s
  injOn : InjOn R (tetrahedraSpace d)
  image_eq : R '' tetrahedraSpace d = tetrahedraSpace dY

/-- The numbers `y` give a surface in the space of `d` that crosses every edge at most once, is
two-sided, meets the boundary in every component, has no disc in the space without one in itself,
and leaves a space of height `j`. -/
structure IsTargetCut (s j : ℕ) (d : ℕ × List (List ℕ))
    (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
    (y : Fin (tetraList d).length × Fin 10 → ℕ) : Prop where
  label : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b
  numbers : IsLabelledNumbers V y
  weight_le : ∀ t, ∑ k : Fin 10, y (t, k) ≤ s
  once : ∀ t a b, edgeGaps y t a b ≤ 2
  /-- A choice of the side of every crossed edge, the same along a disc. -/
  two_sided : ∃ pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop,
    ∀ t (k : Fin 7) (a b : Fin 4), y (t, k.castLE (by norm_num)) ≠ 0 →
      a ∈ separatedCorners k → b ∉ separatedCorners k →
      (pos (V t a) (V t b) ↔ ¬ pos (V t b) (V t a)) ∧
      ∀ a' b', a' ∈ separatedCorners k → b' ∉ separatedCorners k →
        (pos (V t a) (V t b) ↔ pos (V t a') (V t b'))
  nonempty : (placedBand V y {0}).Nonempty
  meets_boundary : ∀ z ∈ placedBand V y {0},
    (connectedComponentIn (placedBand V y {0}) z ∩ edgeSet (tetrahedraSpace d)).Nonempty
  discsRetreat : DiscsRetreat (tetrahedraSpace d) (placedBand V y {0})
  isManifold : TopManifold.IsTopologicalManifold 3 (cutComplement V y)
  isIrreducible : Manifold3.IsIrreducible (cutComplement V y)
  height : HasLevelHeight j (cutComplement V y)

end LowDimensionalTopology.Tower
