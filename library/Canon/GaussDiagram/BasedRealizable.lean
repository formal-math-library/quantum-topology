import Canon.GaussDiagram.FormalSum
import Canon.GaussDiagram.KnotRealizable

/-!
# Realizable based Gauss diagrams

A based Gauss diagram is realizable if it is the Gauss diagram of a long knot, that is, of a plane
diagram of an oriented knot read from a base point on the knot.  The realizable diagrams form the
subset `GDre` of the set `GD` of all based Gauss diagrams, and they are the basis of the free
abelian group `ℤGDre`.

## Main definitions

* `BasedGaussDiagram.IsRealizable`: the based Gauss diagram comes from a long knot.
* `BasedGaussDiagram.ZGDre`: the group of formal sums of realizable based Gauss diagrams.
-/

namespace BasedGaussDiagram

/-- The based Gauss diagram `D` is the Gauss diagram `G` on one circle, cut open at a base point
which is not an arrow end: the arrow ends `e 0, e 1, …` of `G`, met along the circle from the base
point, are the points `0, 1, …` of `D`, with the same heads, the same pairs and the same signs. -/
def IsCutOf (D : BasedGaussDiagram) (G : GaussDiagramB 1) : Prop :=
  ∃ e : Fin (2 * D.arrows) → Fin G.arrows × Bool, G.circle 0 = ↑(List.ofFn e) ∧
    ∀ i, (e i).2 = D.isHead i ∧ (e (D.partner i)).1 = (e i).1 ∧ G.sign (e i).1 = D.sign i

/-- The based Gauss diagram `D` is realizable, an element of the subset `GDre` of `GD`: it is the
Gauss diagram of a long knot.  A long knot is an oriented knot with a base point, the point at
infinity of the long line; its Gauss diagram is the Gauss diagram of a plane diagram of the knot,
with the circle cut open at the base point.

See more: cdm-vassiliev-book p.384
Convention: a long knot is given by a plane diagram of an oriented knot and a base point on it that is not a crossing; the arrow of a crossing runs from the overcrossing to the undercrossing and its sign is the local writhe of the crossing, as in `GaussDiagramB.IsKnotRealizable`. -/
def IsRealizable (D : BasedGaussDiagram) : Prop :=
  ∃ G : GaussDiagramB 1, D.IsCutOf G ∧ G.IsKnotRealizable

/-- The group `ℤGDre` of formal sums `n₁ D₁ + ⋯ + n_k D_k` of realizable based Gauss diagrams, with
finitely many terms and integer coefficients, added coefficient by coefficient.  It is the free
abelian group with basis the set `GDre` of the realizable based Gauss diagrams.

See more: cdm-vassiliev-book p.384
See more: cdm-vassiliev-book p.384
Convention: the realizable diagram `D`, as a formal sum with one term, is `Finsupp.single ⟨D, h⟩ 1`, where `h` says that `D` is realizable; a function on the realizable diagrams with integer values extends to this group by additivity. -/
abbrev ZGDre : Type := {D : BasedGaussDiagram // D.IsRealizable} →₀ ℤ

end BasedGaussDiagram
