/-
The third Reidemeister move performed at a given triangle of a combinatorial link diagram.
-/
import Canon.Diagram.Reidemeister

/-!
# The third Reidemeister move at a triangle

The third Reidemeister move carries a strand of a link diagram across the crossing of two other
strands.  On the codes `Diagram.PD` it is the relation `Diagram.PD.IsOmega3`, which does not say
where the move is performed.  This file names the move together with its place: the corners of
the face with three sides across which the strand is moved, the crossing and the dart of the new
diagram that each crossing and each dart of the old one becomes, and the end of an arc of the new
diagram that each end of an arc of the old one becomes.

## Main definitions

* `Diagram.PD.IsOmega3At D D' x y z e r Ψ`: the diagram `D'` is the diagram `D` after a third
  Reidemeister move at the triangle with corners at the darts `x`, `y`, `z`.
-/

namespace Diagram

namespace PD

/-- The diagram `D'` is the diagram `D` after a third Reidemeister move `Ω₃` performed at the
triangle with corners at the darts `x`, `y`, `z`: the move with its place and the correspondence
of the two diagrams named.

The darts `x`, `y`, `z` lie at three different crossings; the arc leaving at the dart after `x`
ends at `y`, the one leaving at the dart after `y` ends at `z`, and the one leaving at the dart
after `z` ends at `x`, so that the three arcs bound a face with three sides; the three strands
through these arcs lie in three layers (it is not the case that each passes over the next).  The
move carries one of the strands across the crossing of the other two.  The crossing `k` of `D`
becomes the crossing `e k` of `D'`, its dart `i` the dart `i + r k`, and over strands stay over
strands.  Along each of the three strands the passages through its two crossings are exchanged:
an end `u` of an arc of `D` becomes the end `Ψ u` of an arc of `D'`, which is the dart of `D'`
that the dart exchanged with `u` becomes (for `u` at a fourth crossing, the dart that `u`
becomes), and `Ψ` carries the arcs of `D` to the arcs of `D'`.  The two diagrams have the same
number of components without crossings.

See more: cdm-vassiliev-book p.21
Convention: the source's move is a relation between two diagrams; here its place (the corners of the triangle) and the correspondence of the two diagrams (crossings, darts, ends of arcs) are data, and two codes differ by the move `IsOmega3` exactly when this holds for some such data. -/
def IsOmega3At (D D' : PD) (x y z : D.Dart) (e : D.Crossing ≃ D'.Crossing)
    (r : D.Crossing → ZMod 4) (Ψ : D.Dart → D'.Dart) : Prop :=
  x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1 ∧
    D.edge (D.rot x) = y ∧ D.edge (D.rot y) = z ∧ D.edge (D.rot z) = x ∧
    ¬ (D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z) ∧
    (∀ u : D.Dart, D'.isOver (e u.1, u.2 + r u.1) = D.isOver u) ∧
    (∀ u : D.Dart, Ψ u = (e (D.trianglePerm x y z u).1,
      (D.trianglePerm x y z u).2 + r (D.trianglePerm x y z u).1)) ∧
    (∀ u : D.Dart, D'.edge (Ψ u) = Ψ (D.edge u)) ∧ D'.loops = D.loops

instance (D D' : PD) (x y z : D.Dart) (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (Ψ : D.Dart → D'.Dart) : Decidable (D.IsOmega3At D' x y z e r Ψ) := by
  unfold IsOmega3At; infer_instance

end PD

end Diagram
