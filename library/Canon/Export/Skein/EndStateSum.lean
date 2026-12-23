/-
The sum of the states of a stated tangle over an edge.
-/
import Canon.Skein.Stated

/-!
# Sums of states over an edge

Each end of a stated tangle of a surface carries a sign.  Adding the signs of the ends over a
boundary edge gives the degree of the tangle along that edge.

## Main definitions

* `Export.endStateSum K C`: the sum of the states of the ends of `K` over the set `C`.
-/

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The **sum of the states of the ends of the stated tangle `K` over the set `C`** of points of
the surface, the states counted as `1` and `-1`: the number of ends over `C` with the state `+`
less the number of those with the state `-`.  An end is a vertical segment over one boundary
point and the ends are disjoint, so the ends with the state `l` over `C` are the connected
components of the part of `K.1.2 l` over `C`.  For `C` a boundary edge this is the degree of `K`
along the edge.

See more: costantino-le-stated-skein p.16
Convention: `C` may be any set of points of the surface; the source takes a boundary edge. -/
noncomputable def endStateSum (K : Skein.StatedSurfaceTangle I S) (C : Set S) : ℤ :=
  (Nat.card (ConnectedComponents ↥(K.1.2 1 ∩ Prod.fst ⁻¹' C)) : ℤ) -
    Nat.card (ConnectedComponents ↥(K.1.2 (-1) ∩ Prod.fst ⁻¹' C))

end Export
