/-
Where strings start and end.
-/
import Canon.FurtherNotions.BoundaryStrings.StringPath

/-!
# Where strings start and end

The state in which a string is joined to an edge at its end depends on the sheet in which the string
runs along this edge. So the charges of strings can be compared at their two ends if both are in the
same sheet. They can be interchanged where two strings start side by side.

A dart stands for the place on the middle of its edge and for the direction to its vertex.

## Main definitions

* `FurtherTheorems.WalkerWang.IsAligned`: the paths from one place to another in the same sheet.
* `FurtherTheorems.WalkerWang.IsFork`: the pairs of paths that start side by side and end apart.
-/

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

variable {D V E F Q : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {K : PlaquetteCurves Γ Q}

/-- The path `C` leads from the edge of the dart `d` to that of `d'`, to another place in the same
sheet, and its ends point to the vertices of these darts. So if the two edges are directed in the
same way, then a string along `C` is joined to both of them alike.

See more: kbs-three-dimensional-topological p.48 ; kbs-three-dimensional-topological p.23
Convention: a path from a place A to another place B, in a position in which a string along it runs in the same way, over or under, along the edges at A and at B. A place is a point beside an edge, so both places may lie at one dart, d = d'. -/
def IsAligned (C : StringPath K) (d d' : D) : Prop :=
  C.stop ≠ C.start ∧ C.start.1 = d ∧ C.stop.1 = d' ∧ C.stop.2.2.1 = C.start.2.2.1

/-- The paths `C` and `C'` fork at the dart `d`. They start side by side on its edge, towards its
vertex, `C'` on the right of `C` as seen from outside the thickened graph. They end apart: on
different edges, and neither path passes the vertex to which the other one leads.

See more: kitaev-fault-tolerant-quantum p.23 ; kitaev-anyons p.34
Convention: two paths that connect one place with two others, on the left and on the right, are drawn on the boundary of the thickened graph; the common place is the middle of an edge; they end on different edges, and neither passes the vertex beyond the end of the other. -/
def IsFork [DecidableEq V] (d : D) (C C' : StringPath K) : Prop :=
  (∃ top k k', C.start = ⟨d, false, top, k⟩ ∧ C'.start = ⟨d, false, top, k'⟩ ∧
    if top then k < k' else k' < k) ∧
    Γ.edge C.stop.1 ≠ Γ.edge C'.stop.1 ∧ C'.target ∉ C.vertices ∧ C.target ∉ C'.vertices

end FurtherTheorems.WalkerWang
