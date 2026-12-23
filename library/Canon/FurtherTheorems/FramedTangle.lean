/-
Tangle diagrams with projectors on some of their arcs, and their coloured complexes.
-/
import Canon.Khovanov.ColouredTangle
import Canon.FurtherTheorems.FramedTangle.Kom

/-!
# Tangle diagrams with projectors

In the coloured complex `F(T)` of an oriented tangle diagram `T` the categorified projector is
composed into the band of `m` parallel strands on every arc.  Here it is composed into the bands of
some arcs only, so that one can say how a projector slides along its band past a crossing, under or
over the strands that cross the band there.

## Main definitions

* `FurtherTheorems.FramedTangle.IsNextBox`: two successive arcs on a strand.
* `FurtherTheorems.FramedTangle.ProjectorDiagram`: tangle diagrams with projectors on some arcs.
* `FurtherTheorems.FramedTangle.ProjectorDiagram.Slide`: a projector slides past a crossing.
* `FurtherTheorems.FramedTangle.ProjectorDiagram.complex`: the complex of such a diagram.
-/

open CategoryTheory BarNatan

namespace FurtherTheorems.FramedTangle

variable {s : List Bool}

/-- The arc of the box `k` follows the arc of the box `j` on a strand of the diagram: the arc of `j`
ends at a crossing, and the arc of `k` starts on the opposite side of this crossing.  The strand
passes over or under the other strand there.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
Convention: a box is named by the dart or end at which its arc starts. -/
def IsNextBox (T : OrientedTangleDiagram s) (j k : T.ArcBox) : Prop :=
  ∃ (c : Fin T.numCrossings) (p : Fin 4),
    T.boxArc j = some (fun _ => T.arcs.pair (Sum.inr ⟨c, p⟩)) ∧
      T.boxArc k = some fun _ => Sum.inr ⟨c, p + 2⟩

/-- A **tangle diagram with projectors**, as in the pictures of the proof of invariance, where
projectors are slid under or over crossings: an oriented tangle diagram on some of whose arcs a
projector is drawn.  The arcs run from one crossing or end to the next; a closed curve without
crossings is an arc as well.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
Convention: there is at most one projector on an arc. -/
structure ProjectorDiagram (s : List Bool) where
  /-- The tangle diagram. -/
  diagram : OrientedTangleDiagram s
  /-- The arcs with a projector. -/
  marked : Set diagram.ArcBox

namespace ProjectorDiagram

/-- **A projector slides past a crossing**: the projector on the arc `j` is moved to the next arc
`k` of the strand, and those on the other arcs, which form the set `S`, stay.  One may as well say
that the strand which crosses the band between `j` and `k` is moved across the projector, over or
under it.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16 -/
inductive Slide : ProjectorDiagram s → ProjectorDiagram s → Prop
  | past {T : OrientedTangleDiagram s} {j k : T.ArcBox} (h : IsNextBox T j k) {S : Set T.ArcBox}
      (hj : j ∉ S) (hk : k ∉ S) : Slide ⟨T, insert j S⟩ ⟨T, insert k S⟩

variable (R : Type) [CommRing R] (m : ℕ) {c : ComplexShape ℤ} (hc : StepsByOne c)
  (D : ProjectorDiagram s)

open scoped Classical in
/-- What is put into the holes of the cabled diagram: at a crossing its cabled crossing, on an arc
the projector if the arc has one, and `m` vertical strands otherwise. -/
noncomputable def holes :
    ∀ x, HomologicalComplex (Mat_ (ShiftedDotted R (D.diagram.colouredSizes m x))) c
  | Sum.inl x => readAlong hc (cabledCrossing R m (D.diagram.oddOver x))
  | Sum.inr j => if j ∈ D.marked then categorifiedProjector R hc m else
      diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))

theorem boundedAbove_holes : ∀ x, boundedAbove (D.holes R m hc x)
  | Sum.inl x => boundedAbove_readAlong_cabledCrossing R hc m (D.diagram.oddOver x)
  | Sum.inr j => by
    by_cases h : j ∈ D.marked
    · exact (congrArg boundedAbove (if_pos h)).mpr (boundedAbove_categorifiedProjector R hc m)
    · exact (congrArg boundedAbove (if_neg h)).mpr (boundedAbove_diagramComplex R c _)

/-- The **complex of a tangle diagram with projectors**, an object of `Kom`: the one that a picture
in the proof of invariance stands for.  Every strand is `m` parallel strands, every crossing is the
crossing of two such bands, with the shifts of the skein relation, and the `m`-th projector is
composed into the band on each arc on which a projector is drawn.  With a projector on every arc and
falling differentials it is, its degrees negated, the coloured complex of the diagram,
`BarNatan.OrientedTangleDiagram.colouredTangleComplex`.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.8
Convention: it belongs to one diagram with its crossings, which are complexes by the skein relation (p.8), not to a complex of flat diagrams; bands without a projector occur in the pictures while a projector is slid. -/
noncomputable def complex : Kom R c (s.length * m) where
  obj := shiftedComplex
    (ShiftedDotted.shiftBy R (s.length * m)
      ((m * m : ℤ) * (D.diagram.numPositive - 2 * D.diagram.numNegative)))
    (c.next 0 * -((m * m : ℤ) * D.diagram.numNegative)) hc
    ((D.diagram.colouredArcs m).aboveComplexOp (D.diagram.isDrawable_colouredArcs m) hc
      (D.holes R m hc) (D.boundedAbove_holes R m hc))
  property := boundedAbove_shiftedComplex _ _ hc (boundedAbove_boundedAboveOperation _
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (D.diagram.isDrawable_colouredArcs m)) hc _ _)

end ProjectorDiagram

end FurtherTheorems.FramedTangle
