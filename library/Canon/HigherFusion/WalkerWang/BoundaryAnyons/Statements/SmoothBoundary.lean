/-
Cellulations of three-manifolds with smooth boundary.
-/
import Canon.LatticeConjectures.PlaquetteCurves

/-!
# Cellulations of three-manifolds with smooth boundary

The edges and two-cells in the boundary of a cellulated compact three-manifold belong to the
lattice like those inside, so that no edge ends on the boundary. The lattice is then given as
for a closed manifold, by the resolved and framed one-skeleton and the curves of the two-cells on
the boundary surface of its thickening. The surface cut along the curves has one piece for each
three-cell and one for each boundary component: the latter, with a disc on each of its boundary
curves, is a parallel copy of that component.

## Main definitions

* `FurtherNotions.WalkerWang.IsBoundedCellulation`: the curves make a compact oriented three-manifold
  whose boundary has a given total genus.
-/

open CombinatorialMapB LatticeConjectures

namespace FurtherNotions.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- The plaquette curves make a compact oriented three-manifold with smooth boundary, whose boundary
components have total genus `g`: the solid torus for instance has `g = 1`. It is the thickened
one-skeleton with a two-handle along each curve and a ball in each sphere that is left. For a
cellulation whose boundary edges and two-cells belong to the lattice, as in the source, this is the
cellulated manifold with a collar of its boundary. The two-cells need not cover the boundary, so
other lattices are allowed as well. As for a closed manifold every leg has a passage, so that the
link of each vertex is connected.

The pieces of the surface cut along the curves have, with a disc on each boundary curve, the Euler
characteristic `2 (V - E + P)` in all. So `V - E + P - C = -g`, with `C` the number of pieces, says
that the total genus of the pieces is `g`. Those of genus zero bound three-cells, the others are
the boundary of the manifold.

See more: kbs-three-dimensional-topological p.20 ; kbs-three-dimensional-topological p.34 ; thurston-gt3m-notes p.11
Convention: boundary edges and two-cells belong to the lattice; each vertex has a connected link graph and V − E + P − C = −g, C the number of pieces of the cut surface, so these have total genus g; a boundary sphere counts as a three-cell; sets counted are finite, as D is; the manifold may be disconnected. -/
def IsBoundedCellulation (L : PlaquetteCurves Γ P) (g : ℕ) : Prop :=
  (∀ d, L.HasPassage d) ∧
    Nat.card V + Nat.card P + g = Nat.card E + Nat.card (Quot L.AreAdjacent)

end FurtherNotions.WalkerWang
