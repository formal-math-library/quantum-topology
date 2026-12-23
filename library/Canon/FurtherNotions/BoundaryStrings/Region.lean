/-
Lattices with smooth boundary in a three-dimensional region.
-/
import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Lattices with smooth boundary

The edges and plaquettes in a smooth boundary belong to the lattice like those inside, so that no
edge ends on the boundary. Such a lattice is given as for a closed manifold, by its resolved and
framed one-skeleton and the curves of its two-cells on the boundary surface of the thickened graph.
The surface cut along the curves has one piece for each three-cell, and one more for each component
of the boundary, which faces the outside.

## Main definitions

* `FurtherNotions.BoundaryStrings.region`: the region that the lattice fills.
* `FurtherNotions.BoundaryStrings.LatticeIn`: lattices with smooth boundary in a given region.
-/

open CombinatorialMapB LatticeConjectures

namespace FurtherNotions.BoundaryStrings

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The piece of the cut surface that belongs to the three-cell of a flag: it contains the gap
after the point of the flag or the one before it, depending on the side. -/
def flagCell (f : L.Flag) : Quot L.AreAdjacent :=
  Quot.mk _ ⟨f.1.1.1, f.1.1.2.1, f.1.1.2.2.1,
    if f.2 then f.1.1.2.2.2.succ else f.1.1.2.2.2.castSucc⟩

/-- The region that a lattice fills, when the pieces in `outside` face the outside: the union of its
closed cells without the three-cells of these pieces. Of a tetrahedron that belongs to such a piece
only the facet opposite to the centre of the piece is kept, which is part of a two-cell. -/
def region (outside : Set (Quot L.AreAdjacent)) : Set L.cellulatedSpace :=
  {y | ∃ f t, y = L.toCellulatedSpace f t ∧ (flagCell L f ∈ outside → (t : Fin 4 → ℝ) 3 = 0)}

/-- A lattice with smooth boundary in the three-dimensional region `X`, whose two-cells have the
curves `L`. A cellulation of a closed manifold is one, if no two-cell runs along an edge twice
(`FurtherTheorems.WalkerWang.nonempty_latticeIn`).

See more: kbs-three-dimensional-topological p.20 ; kbs-three-dimensional-topological p.34
Convention: any cellulation of a three-manifold X whose boundary edges and two-cells belong to it, given by its resolved framed trivalent one-skeleton and the loops of its two-cells, which run along no edge twice, as in a cubic lattice; X is its region up to homeomorphism and may be closed. -/
structure LatticeIn (X : Type*) [TopologicalSpace X] where
  /-- The pieces of the cut surface that face the outside of `X`. -/
  outside : Set (Quot L.AreAdjacent)
  /-- `X` is a three-manifold with boundary. -/
  isManifold : Nonempty (ChartedSpace (EuclideanHalfSpace 3) X)
  /-- The lattice fills `X`. -/
  fills : Nonempty (X ≃ₜ region L outside)
  /-- Every edge is on a two-cell, and the two-cells at a vertex connect its three legs. -/
  hasPassage : ∀ d, L.HasPassage d
  /-- No two-cell runs along an edge twice. -/
  once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
    Γ.edge x.1 = Γ.edge y.1 → x = y

end FurtherNotions.BoundaryStrings
