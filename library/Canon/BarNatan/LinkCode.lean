/-
The code of the oriented link diagram drawn by an oriented tangle diagram without ends.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Diagram.Basic
import Canon.Lemmas.BarNatan.ClosedDiagramFlow

/-!
# Link diagrams among tangle diagrams

A tangle diagram in a disk without ends on the boundary is a link diagram.  This file reads off
the code `Diagram.PD` of that link diagram, with its orientation, from the code
`BarNatan.OrientedTangleDiagram []` of the tangle diagram.

## Main definitions

* `BarNatan.OrientedTangleDiagram.toCode`: the oriented link diagram drawn by an oriented tangle
  diagram without ends.
-/

namespace BarNatan

namespace OrientedTangleDiagram

/-- A dart of a tangle diagram without ends, as a pair: a crossing and the number of one of its
four ends. -/
def dartOf {n : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) 0) : Fin n × ZMod 4 :=
  Sum.elim (fun q => q.elim0) (fun y => (y.1, y.2)) x

theorem inr_dartOf {n : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) 0) :
    (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩ : ArcEnd (Fin n) (fun _ => 4) 0) = x := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  · rfl

/-- The link diagram drawn by an oriented tangle diagram without ends: the same crossings with
the same four darts each, the same arcs between the darts, the same over strands and as many
closed curves without crossings. -/
def toPD (T : OrientedTangleDiagram []) : Diagram.PD where
  numCrossings := T.numCrossings
  edge d := dartOf (T.arcs.pair (Sum.inr ⟨d.1, d.2⟩))
  edge_edge d := by
    rw [inr_dartOf, T.arcs.pair_pair]
    rfl
  edge_ne d h := T.arcs.pair_ne (Sum.inr ⟨d.1, d.2⟩) (by
    have h2 := inr_dartOf (T.arcs.pair (Sum.inr ⟨d.1, d.2⟩))
    rw [h] at h2
    exact h2.symm)
  isOver := Diagram.PD.overOfOdd T.oddOver
  isOver_rot := Diagram.PD.overOfOdd_rot _
  loops := T.arcs.loops
  planar := ⟨⟨T.arcs.dartPair_dartPair, T.isRegions.1.faceCount_dartPair _⟩⟩

/-- The directions of an oriented tangle diagram without ends at the two ends of an arc of its
link diagram are opposite. -/
theorem start_edge (T : OrientedTangleDiagram []) (d : (toPD T).Dart) :
    T.start (Sum.inr ⟨((toPD T).edge d).1, ((toPD T).edge d).2⟩) =
      !T.start (Sum.inr ⟨d.1, d.2⟩) := by
  change T.start (Sum.inr ⟨(dartOf (T.arcs.pair (Sum.inr ⟨d.1, d.2⟩))).1,
    (dartOf (T.arcs.pair (Sum.inr ⟨d.1, d.2⟩))).2⟩) = _
  rw [inr_dartOf, T.start_pair]

/-- The directions of an oriented tangle diagram without ends at two opposite darts of a
crossing of its link diagram are opposite. -/
theorem start_toPD_opp (T : OrientedTangleDiagram []) (d : (toPD T).Dart) :
    T.start (Sum.inr ⟨((toPD T).opp d).1, ((toPD T).opp d).2⟩) =
      !T.start (Sum.inr ⟨d.1, d.2⟩) :=
  T.start_opp d.1 d.2

/-- The directions of the strands of an oriented tangle diagram without ends, as an orientation
of its link diagram: a strand leaves a crossing at a dart exactly when it is directed away from
that dart.  The closed curves without crossings all get the direction `false`: the code of a
link diagram has no regions, so it cannot tell on which side the left of such a curve lies. -/
def toOrientation (T : OrientedTangleDiagram []) : (toPD T).Orientation where
  out d := T.start (Sum.inr ⟨d.1, d.2⟩)
  out_edge d := by rw [start_edge]
  out_opp d := by rw [start_toPD_opp]
  loopDir _ := false

/-- The **oriented link diagram** drawn by an oriented tangle diagram without ends, as a code of
a link diagram together with an orientation: a tangle diagram in a disk that has no ends on the
boundary is a link diagram.  The crossings keep their numbers and their four darts, in the same
counterclockwise order; the arcs between the darts, the over strands, the directions of the
strands through the crossings and the number of closed curves without crossings are the same.

See more: bar-natan-tangles-cobordisms p.22
See more: cdm-vassiliev-book p.21
Convention: the direction bit of every closed curve without crossings is `false`, as the code of a link diagram, which has no regions, cannot record the direction that the tangle diagram gives to such a curve; the choice is harmless: the links of which the code is a diagram do not depend on these bits. -/
def toCode (T : OrientedTangleDiagram []) : Σ P : Diagram.PD, P.Orientation :=
  ⟨toPD T, toOrientation T⟩

end OrientedTangleDiagram

end BarNatan
