/-
Tests for flypes.
-/
import Canon.Diagram.Flype
import Canon.Diagram.Alternating
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.FlypeAlternating
import Canon.Lemmas.Diagram.FlypeComponents
import Canon.Lemmas.Diagram.FlypeExamples
import Canon.Lemmas.Diagram.FlypeIso
import Canon.Lemmas.Diagram.FlypeOrientation
import Canon.Lemmas.Diagram.FlypePieces
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.Diagram.TurnOver
import Canon.LinkPoly.Jones
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Lemmas.LinkPoly.JonesTransfer
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for flypes

The example is the closed braid diagram `sixThree` of the knot `6_3`.  The crossing `4` and the
two crossings `0`, `1` lie in a row along the braid; a curve through the crossing `4` that goes
round the crossings `0` and `1` is a flyping circle, and the flype carries the crossing `4` to the
other end of the row while the tangle of the crossings `0` and `1` is turned over.  The result is
the diagram `sixThreeFlyped` (`Diagram.PD.isFlype_sixThree_along`).

A second example is the diagram `threeKinks` of the unknot with three nugatory crossings.  A curve
through its middle crossing that crosses one arc twice is a flyping circle; the flype along it
carries the crossing to a kink on that arc and gives the diagram `threeKinksFlyped`, which is no
relabelling of `threeKinks` (`Diagram.PD.isFlype_threeKinks_along`,
`Diagram.PD.isFlype_threeKinks_and_not_iso`).  The flype that leads
back is along a curve that crosses two arcs (`Diagram.PD.isFlypeVia_threeKinksFlyped`), and the
flype along the same curve with the other tangle turned over gives the same diagram seen from the
other side of the sphere (`Diagram.PD.iso_threeKinksInner_turnOver`).

Besides the examples, the following is proved for all flypes:

* the result of a flype is read up to relabelling: every code of the flyped diagram is a flype
  (`Diagram.PD.IsFlype.iso`, `Diagram.PD.Iso.isFlype_iff`), for instance `sixThree` seen from
  the other side of the sphere (`Diagram.PD.isFlype_sixThree_turnOver`), and the codes that one
  flyping circle gives differ by a relabelling (`Diagram.PD.IsFlypeVia.iso`);
* a flype of a diagram is a flype of every relabelling of it, so that being a flype does not
  depend on the two codes (`Diagram.PD.IsFlype.of_iso`, `Diagram.PD.Iso.isFlype_congr`);
* a flype keeps the number of crossings (`Diagram.PD.IsFlype.numCrossings_eq`);
* the flypes of a connected diagram, and of a reduced one, are those along the flyping circles
  that run through three faces of one piece (`Diagram.PD.isFlype_iff_exists_isFlypeVia`);
* a flype of a connected alternating diagram is alternating (`Diagram.PD.IsFlype.isAlternating`),
  so a diagram with one crossing changed is no flype of `sixThree`
  (`Diagram.PD.not_isFlype_sixThree_crossingChange`);
* a flype keeps the sign of every crossing and hence the writhe
  (`Diagram.PD.IsFlypeVia.exists_orientation`, `Diagram.PD.IsFlype.exists_writhe_eq`);
* alternation of connected diagrams and the writhe are kept along a sequence of flypes and
  relabellings (`Diagram.PD.isAlternating_and_writhe_of_reflTransGen`);
* the orientations of a flyped diagram come from orientations of the diagram, with the same
  signs (`Diagram.PD.IsFlypeVia.exists_orientation_symm`), so flype-related diagrams have the
  same writhes (`Diagram.PD.FlypeRelated.exists_writhe_eq`) and the two trefoil diagrams, mirror
  images of each other, are not flype-related
  (`Diagram.PD.not_flypeRelated_trefoilLeft_trefoilRight`,
  `Diagram.PD.not_isFlype_trefoilLeft_trefoilRight`);
* a connected diagram whose flype is alternating is alternating
  (`Diagram.PD.IsFlype.isAlternating_symm`), so connected flype-related diagrams are alternating
  together (`Diagram.PD.FlypeRelated.isAlternating_iff`), and the flyped example with the
  crossings of its turned tangle changed back is not flype-related to `sixThree`
  (`Diagram.PD.not_flypeRelated_sixThree_crossingChange`);
* a flyping circle that crosses one arc twice passes through a nugatory crossing
  (`Diagram.PD.IsFlypingCircle.isNugatory`), and the flype along it carries that crossing to a
  kink on the arc (`Diagram.PD.IsFlypeVia.edge_kink`); at a crossing that is not nugatory a
  flyping circle crosses two different arcs (`Diagram.PD.isFlypingCircle_iff_of_not_isNugatory`);
* a flype can be read off the two codes (`Diagram.PD.IsFlype.exists_relabelled`), so that a
  diagram can be shown to be no flype of another: `threeKinksTwice` is two flypes away from
  `threeKinks` and is flype-related to it, but is not a flype of it
  (`Diagram.PD.isFlype_threeKinksFlyped_along`,
  `Diagram.PD.flypeRelated_threeKinks_threeKinksTwice`,
  `Diagram.PD.not_isFlype_threeKinks_threeKinksTwice`);
* the short curve that cuts the diagram next to a crossing, where it leaves the crossing at two
  neighbouring darts, is a flyping circle, and the flype along it gives back the diagram
  (`Diagram.PD.isFlypeVia_adjacent`, `Diagram.PD.isFlype_self_iff`), so every relabelling of a
  diagram with a crossing is a flype of it (`Diagram.PD.Iso.isFlype`), while a diagram without
  crossings has no flype (`Diagram.PD.not_isFlype_of_numCrossings_eq_zero`);
* the entire flype, along a curve round all crossings but one, gives the diagram seen from the
  other side of the sphere (`Diagram.PD.isFlypeVia_entire`, `Diagram.PD.isFlype_turnOverBy`,
  `Diagram.PD.isFlype_turnOver`), so that every diagram is flype-related to the diagram turned
  over (`Diagram.PD.flypeRelated_turnOver`);
* a flype keeps the number of components of the link that the diagram draws, and so does a
  sequence of flypes (`Diagram.PD.IsFlype.numComponents_eq`,
  `Diagram.PD.FlypeRelated.numComponents_eq`), so the diagram `curlCircle` with a circle beside
  its crossing is no flype of `curl` (`Diagram.PD.not_isFlype_curl_curlCircle`), and the diagrams
  made of circles are flype-related only when they have the same number of circles
  (`Diagram.PD.flypeRelated_unlink_iff`);
* a flype takes a connected diagram to a connected diagram and a diagram in several pieces to a
  diagram in several pieces (`Diagram.PD.IsFlype.isConnected_iff`,
  `Diagram.PD.FlypeRelated.isConnected_iff`); the standard diagram of the Hopf link, which is
  connected, is not flype-related to `twoCurls` (`Diagram.PD.not_flypeRelated_hopf_twoCurls`);
* a flype along a curve that goes round crossings joined by bigons does not change the diagram:
  the standard diagrams of the trefoil and of the Hopf link have no flype but their relabellings
  (`Diagram.PD.isFlype_trefoilLeft_iff`, `Diagram.PD.isFlype_hopf_iff`, through
  `Diagram.PD.IsFlype.iso_of_forall`);
* every diagram is flype-related to itself, also a diagram in several pieces and the diagram
  without components, and being flype-related is an equivalence relation
  (`Diagram.PD.flypeRelated_refl`, `Diagram.PD.flypeRelated_empty_self`,
  `Diagram.PD.flypeRelated_twoCurls_self`, `Diagram.PD.flypeRelated_equivalence`);
* the two clauses of each notion that ask both codes to be diagrams on the sphere hold for
  every code, so a flype is given by its curve with the second tangle and a relabelling of the
  result, and two diagrams are flype-related exactly when a sequence of flypes, inverses of
  flypes and relabellings joins them (`Diagram.PD.isFlype_iff_exists`,
  `Diagram.PD.flypeRelated_iff_eqvGen`).

Diagrams in several pieces have flypes as well.  The diagram `twoCurls` in two pieces is a flype
of itself (`Diagram.PD.isFlype_twoCurls_self`).  In the diagram `threeKinksHopf`, three kinks
with a Hopf link beside them, the flyping circle of `threeKinks` has the Hopf link on one of its
two sides (`Diagram.PD.isFlypeTangle_threeKinksHopf_iff`), as every piece that a flyping circle
does not meet may lie in either tangle (`Diagram.PD.IsFlypeTangle.union_sdiff_of_closed`); the
flype along it changes the piece with three kinks, and keeps the Hopf link or turns it over
(`Diagram.PD.isFlypeVia_threeKinksHopf`, `Diagram.PD.isFlype_threeKinksHopf`).

The curve of a flype may also cross another piece than that of its crossing, or a circle without
crossings, and the crossing, which is nugatory (`Diagram.PD.IsFlypeAcross.isNugatory`,
`Diagram.PD.IsFlypeAcrossLoop.isNugatory`), then goes over to that piece or circle.  Two kinks with
a circle apart from them become two separate diagrams with one crossing each, and the other way
round (`Diagram.PD.isFlype_twoKinksCircle_twoCurls`,
`Diagram.PD.isFlype_twoCurls_twoKinksCircle`), so that flype-related diagrams need not have equally
many components without crossings (`Diagram.PD.flypeRelated_twoKinksCircle_twoCurls`).  The curve
may cross two arcs of the other piece (`Diagram.PD.isFlypeAcross_curlAndKinks`) or one arc twice
(`Diagram.PD.isFlypeAcross_kinksAndCurl`).  Such a flype of an alternating diagram need not be
alternating (`Diagram.PD.isFlype_kinksAndCurl_crossed`).
-/

namespace Diagram

namespace PD

open FlypeExample

/-! ### Flyping circles -/

/-- The curve through the crossing `4` of `sixThree` and across the arcs leaving at the darts
`(1, 3)` and `(0, 0)` is a flyping circle. -/
theorem isFlypingCircle_sixThree : sixThree.IsFlypingCircle 4 0 (1, 3) (0, 0) := by decide

/-- No flyping circle of `sixThree` crosses one arc twice: the diagram has no nugatory
crossing. -/
theorem not_isFlypingCircle_sixThree_same_arc : ∀ (c : Fin 6) (j : ZMod 4) (y : Fin 6 × ZMod 4),
    ¬ sixThree.IsFlypingCircle c j y (sixThree.edge y) := by decide

/-- A curve that leaves the crossing `4` of `sixThree` through the corner before the dart
`(4, 1)` is one of three: the short one, the one round the crossings `0` and `1`, and the one
round all other crossings. -/
theorem isFlypingCircle_sixThree_iff : ∀ y₁ y₂ : Fin 6 × ZMod 4,
    sixThree.IsFlypingCircle 4 0 y₁ y₂ ↔
      (y₁, y₂) ∈ ({((4, 1), (4, 2)), ((1, 3), (0, 0)), ((3, 1), (5, 0))} :
        Finset ((Fin 6 × ZMod 4) × (Fin 6 × ZMod 4))) := by decide

/-- A short curve through a crossing `c` that cuts the diagram next to `c`, where it leaves `c`
at two neighbouring darts, is a flyping circle. -/
theorem isFlypingCircle_adjacent (D : PD) (c : D.Crossing) (j : ZMod 4) :
    D.IsFlypingCircle c j (c, j + 1) (c, j + 2) := by
  have h1 : ∀ j : ZMod 4, j + 2 ≠ j + 1 := by decide
  have h2 : ∀ j : ZMod 4, j + 1 + 1 = j + 2 ∧ j + 2 + 1 = j + 3 := by decide
  refine ⟨fun h' => h1 j (congrArg Prod.snd h'),
    Equiv.Perm.SameCycle.refl _ _, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · rw [zpow_one]
    show D.rot (D.edge (D.edge (c, j + 1))) = _
    rw [D.edge_edge, rot, (h2 j).1]
  · rw [zpow_one]
    show D.rot (D.edge (D.edge (c, j + 2))) = _
    rw [D.edge_edge, rot, (h2 j).2]

/-! ### Curves at a nugatory crossing -/

/-- A closed curve through a crossing `c` and two further points of one and the same arc exists
only when `c` is nugatory: if the three faces of a flyping circle are there but the two darts
`y₁`, `y₂` are the same dart or the two ends of one arc, then two opposite corners of `c` lie in
one face. -/
theorem isNugatory_of_sameCycle_of_same_arc {D : PD} {c : D.Crossing} {j : ZMod 4}
    {y₁ y₂ : D.Dart} (f₁ : (D.rotPerm * D.edgePerm).SameCycle (c, j + 1) y₁)
    (f₂ : (D.rotPerm * D.edgePerm).SameCycle (D.edge y₁) y₂)
    (f₃ : (D.rotPerm * D.edgePerm).SameCycle (D.edge y₂) (c, j + 3))
    (h : y₂ = y₁ ∨ y₂ = D.edge y₁) : D.IsNugatory c := by
  have hj : ∀ j : ZMod 4, j + 1 ≠ j + 3 := by decide
  refine ⟨j + 1, j + 3, hj j, ?_⟩
  rcases h with rfl | rfl
  · exact f₁.trans (f₂.symm.trans f₃)
  · rw [D.edge_edge] at f₃
    exact f₁.trans f₃

/-- A flyping circle that crosses one arc twice passes through a nugatory crossing. -/
theorem IsFlypingCircle.isNugatory {D : PD} {c : D.Crossing} {j : ZMod 4} {y : D.Dart}
    (h : D.IsFlypingCircle c j y (D.edge y)) : D.IsNugatory c :=
  isNugatory_of_sameCycle_of_same_arc h.2.1 h.2.2.1 h.2.2.2 (Or.inr rfl)

/-- At a crossing that is not nugatory the three faces alone make a flyping circle, and the circle
crosses two different arcs. -/
theorem isFlypingCircle_iff_of_not_isNugatory {D : PD} {c : D.Crossing} (hc : ¬ D.IsNugatory c)
    (j : ZMod 4) (y₁ y₂ : D.Dart) :
    D.IsFlypingCircle c j y₁ y₂ ↔
      y₂ ≠ D.edge y₁ ∧ (D.rotPerm * D.edgePerm).SameCycle (c, j + 1) y₁ ∧
        (D.rotPerm * D.edgePerm).SameCycle (D.edge y₁) y₂ ∧
        (D.rotPerm * D.edgePerm).SameCycle (D.edge y₂) (c, j + 3) :=
  ⟨fun h => ⟨fun h' => hc (isNugatory_of_sameCycle_of_same_arc h.2.1 h.2.2.1 h.2.2.2
    (Or.inr h')), h.2⟩, fun h => ⟨fun h' => hc (isNugatory_of_sameCycle_of_same_arc h.2.1 h.2.2.1
    h.2.2.2 (Or.inl h')), h.2⟩⟩

/-! ### The two sides of a flyping circle -/

/-- The side of the second tangle of the flyping circle of `sixThree` round the crossings `0` and
`1` consists of exactly these two crossings. -/
theorem isFlypeTangle_sixThree_iff : ∀ S : Finset (Fin 6),
    sixThree.IsFlypeTangle 4 0 (1, 3) (0, 0) S ↔ S = {0, 1} := by decide

/-- The short flyping circle at a corner of the crossing `4` of `sixThree` has no crossing on the
side of the second tangle. -/
theorem isFlypeTangle_sixThree_short_iff : ∀ S : Finset (Fin 6),
    sixThree.IsFlypeTangle 4 0 (4, 1) (4, 2) S ↔ S = ∅ := by decide

/-- The flyping circle of `sixThree` round all crossings but the crossing `0` has these five
crossings on the side of the second tangle. -/
theorem isFlypeTangle_sixThree_entire_iff : ∀ S : Finset (Fin 6),
    sixThree.IsFlypeTangle 0 0 (5, 1) (1, 0) S ↔ S = {1, 2, 3, 4, 5} := by decide

/-! ### The flype of the example -/

/-- The flype of `sixThree` along the curve through the crossing `4` round the crossings `0` and
`1` is `sixThreeFlyped`, with the same names of the crossings. -/
theorem isFlypeVia_sixThree :
    sixThree.IsFlypeVia sixThreeFlyped (Equiv.refl _) 4 0 (1, 3) (0, 0) {0, 1} := by decide

/-- The diagram `sixThreeFlyped` is obtained from `sixThree` by one flype. -/
theorem isFlype_sixThree : sixThree.IsFlype sixThreeFlyped := isFlypeVia_sixThree.isFlype

/-- The flype of the example with its curve and its tangle named: the flype of `sixThree` along
the curve through the crossing `4` that crosses the arcs of the darts `(1, 3)` and `(0, 0)`, with
the crossings `0` and `1` in the tangle that is turned over, gives the code `sixThreeFlyped`,
which is thus a flype of `sixThree`. -/
theorem isFlype_sixThree_along :
    sixThree.IsFlypeVia sixThreeFlyped (Equiv.refl _) 4 0 (1, 3) (0, 0) {0, 1} ∧
      sixThree.IsFlype sixThreeFlyped :=
  ⟨isFlypeVia_sixThree, isFlype_sixThree⟩

/-- A flype that is no relabelling: the diagram `sixThreeFlyped` is obtained from `sixThree` by
one flype, and the two codes differ by no relabelling. -/
theorem isFlype_sixThree_and_not_iso :
    sixThree.IsFlype sixThreeFlyped ∧ ¬ sixThree.Iso sixThreeFlyped :=
  ⟨isFlype_sixThree, not_iso_sixThree_sixThreeFlyped⟩

/-- The flype of the example can be undone by a flype: the curve through the new crossing round
the turned tangle is a flyping circle of `sixThreeFlyped`, and the flype along it gives back
`sixThree`. -/
theorem isFlypeVia_sixThreeFlyped :
    sixThreeFlyped.IsFlypeVia sixThree (Equiv.refl _) 4 2 (1, 2) (0, 3) {0, 1} := by decide

/-- The diagram `sixThree` is obtained from `sixThreeFlyped` by one flype. -/
theorem isFlype_sixThreeFlyped : sixThreeFlyped.IsFlype sixThree :=
  isFlypeVia_sixThreeFlyped.isFlype

/-- The flype along a short flyping circle does not change the diagram: with no crossing in the
second tangle, `sixThree` is a flype of itself, at every corner of every crossing. -/
theorem isFlypeVia_sixThree_short : ∀ (c : Fin 6) (j : ZMod 4),
    sixThree.IsFlypeVia sixThree (Equiv.refl _) c j (c, j + 1) (c, j + 2) ∅ := by decide

/-- The wrong side: the flype of the example does not give `sixThreeFlyped` when the crossings
`2`, `3`, `5` on the other side of the curve are taken for the second tangle. -/
theorem not_isFlypeVia_sixThree_other_side :
    ¬ sixThree.IsFlypeVia sixThreeFlyped (Equiv.refl _) 4 0 (1, 3) (0, 0) {2, 3, 5} := by decide

/-- The flype changes the diagram: `sixThree` is not the flype of itself along the flyping circle
of the example. -/
theorem not_isFlypeVia_sixThree_self :
    ¬ sixThree.IsFlypeVia sixThree (Equiv.refl _) 4 0 (1, 3) (0, 0) {0, 1} := by decide

/-! ### A flype along a curve that crosses one arc twice -/

/-- The curve through the crossing `1` of `threeKinks` that crosses the arc between the darts
`(0, 1)` and `(1, 0)` twice is a flyping circle. -/
theorem isFlypingCircle_threeKinks :
    threeKinks.IsFlypingCircle 1 0 (0, 1) (1, 0) ∧ threeKinks.edge (0, 1) = (1, 0) := by decide

/-- The flype of `threeKinks` along that curve, with the crossing `2` in the second tangle, is
`threeKinksFlyped`: the part at the crossing `2` is turned over, and the crossing `1` is carried
to a kink on the arc that the curve crosses twice. -/
theorem isFlypeVia_threeKinks :
    threeKinks.IsFlypeVia threeKinksFlyped (Equiv.refl _) 1 0 (0, 1) (1, 0) {2} := by decide

/-- A flype along a curve that crosses one arc twice, and no relabelling: `threeKinksFlyped` is
obtained from `threeKinks` by one flype, and the two codes differ by no relabelling. -/
theorem isFlype_threeKinks_and_not_iso :
    threeKinks.IsFlype threeKinksFlyped ∧ ¬ threeKinks.Iso threeKinksFlyped :=
  ⟨isFlypeVia_threeKinks.isFlype, not_iso_threeKinks_threeKinksFlyped⟩

/-- The flype of the diagram with three kinks with its curve and its tangle named: the flype of
`threeKinks` along the curve through the crossing `1` that crosses the arc with the ends `(0, 1)`
and `(1, 0)` twice, with the crossing `2` in the tangle that is turned over, gives the code
`threeKinksFlyped`, which is thus a flype of `threeKinks`. -/
theorem isFlype_threeKinks_along :
    threeKinks.IsFlypeVia threeKinksFlyped (Equiv.refl _) 1 0 (0, 1) (1, 0) {2} ∧
      threeKinks.IsFlype threeKinksFlyped :=
  ⟨isFlypeVia_threeKinks, isFlype_threeKinks_and_not_iso.1⟩

/-- That flype is undone by a flype along a curve that crosses two different arcs: the curve
through the kink `1` of `threeKinksFlyped` round the crossing `2`. -/
theorem isFlypeVia_threeKinksFlyped :
    threeKinksFlyped.IsFlypeVia threeKinks (Equiv.refl _) 1 2 (2, 2) (2, 1) {2} ∧
      threeKinksFlyped.edge (2, 2) ≠ (2, 1) := by decide

/-- With the names of the crossings kept, every flype of `threeKinks` that gives `threeKinksFlyped`
is along a curve that crosses one arc twice.  So the flype of `threeKinksFlyped` along a curve
across two arcs is undone only by flypes along curves that cross one arc twice. -/
theorem isFlypeVia_threeKinks_same_arc : ∀ (c : Fin 3) (j : ZMod 4) (y₁ y₂ : Fin 3 × ZMod 4)
    (S : Finset (Fin 3)), threeKinks.IsFlypeVia threeKinksFlyped (Equiv.refl _) c j y₁ y₂ S →
      y₂ = threeKinks.edge y₁ := by
  decide +kernel

/-- The same curve through the crossing `1` of `threeKinks`, read with the other tangle as the
second one: the crossing `0` now lies in the second tangle, and so do both ends of the arc that the
curve crosses twice.  The flype turns the part at the crossing `0` over and gives
`threeKinksInner`. -/
theorem isFlypeVia_threeKinks_inner :
    threeKinks.IsFlypeVia threeKinksInner (Equiv.refl _) 1 2 (0, 1) (1, 0) {0} ∧
      threeKinks.flypeSide 1 2 {0} (0, 1) = true := by decide

/-- The two flypes of `threeKinks` along that curve, one for each choice of the tangle that is
turned over, give the same diagram seen from the two sides of the sphere. -/
theorem iso_threeKinksInner_turnOver : threeKinksInner.Iso threeKinksFlyped.turnOver := by decide

/-- A flype along a curve that crosses one arc twice carries the crossing `c` to a kink on that
arc: in the flyped diagram an arc joins two neighbouring darts of the new crossing, the darts
`j + 1` and `j + 2` if the ends of the arc lie on the side of the second tangle, and the darts
`j` and `j + 3` otherwise. -/
theorem IsFlypeVia.edge_kink {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y : D.Dart} {S : Finset D.Crossing}
    (h : D.IsFlypeVia D' e c j y (D.edge y) S) :
    if D.flypeSide c j S y then D'.edge (e c, j + 1) = (e c, j + 2)
    else D'.edge (e c, j) = (e c, j + 3) := by
  obtain ⟨-, ⟨t₁, -⟩, -, he, -⟩ := h
  have r : ∀ a, D.flypeReflect S (c, a) = (c, a) := fun a => by simp [flypeReflect, t₁]
  have k : ∀ j : ZMod 4, j + 1 ≠ j + 3 ∧ j + 1 ≠ j ∧ j ≠ j + 2 ∧ j ≠ j + 1 := by decide
  obtain ⟨k1, k2, k3, k4⟩ := k j
  cases hs : D.flypeSide c j S y
  · have key := he (c, j)
    rw [r, hs] at key
    have e1 : D.flypeEdge c j y (D.edge y) false (c, j) = (c, j + 3) := by
      simp [flypeEdge, flypeInsert, flypeThrough, k3, k4]
    rw [e1, r] at key
    simpa using key
  · have key := he (c, j + 1)
    rw [r, hs] at key
    have e1 : D.flypeEdge c j y (D.edge y) true (c, j + 1) = (c, j + 2) := by
      simp [flypeEdge, flypeInsert, flypeThrough, k1, k2]
    rw [e1, r] at key
    simpa using key

/-- A flype along a curve that crosses one arc twice carries a nugatory crossing to a nugatory
crossing: the crossing `c` is nugatory, and the new crossing of the flyped diagram is a kink, so
it is nugatory too. -/
theorem IsFlypeVia.isNugatory_of_same_arc {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {y : D.Dart} {S : Finset D.Crossing}
    (h : D.IsFlypeVia D' e c j y (D.edge y) S) : D.IsNugatory c ∧ D'.IsNugatory (e c) := by
  refine ⟨h.1.isNugatory, ?_⟩
  have hk := h.edge_kink
  have k : ∀ j : ZMod 4, j + 1 ≠ j + 3 ∧ j + 3 ≠ j + 1 ∧ j + 2 + 1 = j + 3 := by decide
  obtain ⟨k1, k2, k3⟩ := k j
  split_ifs at hk
  · refine ⟨j + 1, j + 3, k1, 1, ?_⟩
    rw [zpow_one]
    show D'.rot (D'.edge (e c, j + 1)) = _
    rw [hk, rot, k3]
  · refine ⟨j + 3, j + 1, k2, 1, ?_⟩
    have hk' : D'.edge (e c, j + 3) = (e c, j) := by rw [← hk, D'.edge_edge]
    rw [zpow_one]
    show D'.rot (D'.edge (e c, j + 3)) = _
    rw [hk', rot]

/-! ### The two diagrams of a flype lie on the sphere -/

/-- The two clauses of `Diagram.PD.IsFlype` that ask both codes to be diagrams on the sphere hold
for every code (the field `planar` of `Diagram.PD`): a flype is given by its curve with the second
tangle and by a relabelling of the result.  The two further points of the curve lie on the piece
of its crossing, on another piece, or on a component without crossings. -/
theorem isFlype_iff_exists {D D' : PD} :
    D.IsFlype D' ↔ ∃ (D₁ : PD) (e : D.Crossing ≃ D₁.Crossing) (c : D.Crossing) (j : ZMod 4)
      (S : Finset D.Crossing), ((∃ y₁ y₂ : D.Dart,
        D.IsFlypeVia D₁ e c j y₁ y₂ S ∨ D.IsFlypeAcross D₁ e c j y₁ y₂ S) ∨
          D.IsFlypeAcrossLoop D₁ e c j S) ∧ D₁.Iso D' :=
  ⟨fun h => h.2.2, fun h => ⟨D.planar.out, D'.planar.out, h⟩⟩

/-- **The flypes of a connected diagram**, and of a reduced one, are those along the flyping circles
that run through three faces of one piece. -/
theorem isFlype_iff_exists_isFlypeVia {D D' : PD} (hD : D.IsConnected ∨ D.IsReduced) :
    D.IsFlype D' ↔ ∃ (D₁ : PD) (e : D.Crossing ≃ D₁.Crossing) (c : D.Crossing) (j : ZMod 4)
      (y₁ y₂ : D.Dart) (S : Finset D.Crossing), D.IsFlypeVia D₁ e c j y₁ y₂ S ∧ D₁.Iso D' := by
  refine ⟨fun h => h.exists_isFlypeVia hD, ?_⟩
  rintro ⟨D₁, e, c, j, y₁, y₂, S, h, hi⟩
  exact h.isFlype.iso hi

/-! ### What a flype keeps -/

/-- A flype keeps the number of crossings. -/
theorem IsFlype.numCrossings_eq {D D' : PD} (h : D.IsFlype D') :
    D'.numCrossings = D.numCrossings := by
  obtain ⟨-, -, D₁, e, -, -, -, -, hi⟩ := h
  have h₁ : D₁.numCrossings = D.numCrossings := by simpa using (Fintype.card_congr e).symm
  exact hi.numCrossings_eq.symm.trans h₁

/-- **A flype keeps the number of components** of the link that the diagram draws: the strands
of the flyped diagram are the strands of the diagram, followed across the new crossing instead
of the old one. -/
theorem IsFlype.numComponents_eq {D D' : PD} (h : D.IsFlype D') :
    D'.numComponentsB = D.numComponentsB := by
  obtain ⟨-, -, D₁, e, c, j, S, ⟨y₁, y₂, h | h⟩ | h, hi⟩ := h
  · exact hi.numComponents_eq.symm.trans h.numComponents_eq
  · exact hi.numComponents_eq.symm.trans h.numComponents_eq
  · exact hi.numComponents_eq.symm.trans h.numComponents_eq

/-- Relabelled diagrams are connected together. -/
theorem Iso.isConnected_iff {D D' : PD} (h : D.Iso D') : D.IsConnected ↔ D'.IsConnected := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  rw [D.isConnected_iff_numPieces_add_loops, D'.isConnected_iff_numPieces_add_loops,
    h.numPieces_eq, h.loops_eq]

/-- A flype takes a connected diagram to a connected diagram, and a diagram that is not
connected to a diagram that is not connected. -/
theorem IsFlype.isConnected_iff {D D' : PD} (h : D.IsFlype D') :
    D.IsConnected ↔ D'.IsConnected := by
  obtain ⟨-, -, D₁, e, c, j, S, ⟨y₁, y₂, h | h⟩ | h, hi⟩ := h
  · rw [← hi.isConnected_iff, D.isConnected_iff_numPieces_add_loops,
      D₁.isConnected_iff_numPieces_add_loops, h.numPieces_eq, h.2.2.2.2]
  · exact iff_of_false h.not_isConnected.1 (mt hi.isConnected_iff.2 h.not_isConnected.2)
  · exact iff_of_false h.not_isConnected.1 (mt hi.isConnected_iff.2 h.not_isConnected.2)

/-- Whether a diagram is a flype of `D` does not depend on its code. -/
theorem Iso.isFlype_iff {D D' D'' : PD} (hi : D'.Iso D'') : D.IsFlype D' ↔ D.IsFlype D'' :=
  ⟨fun h => h.iso hi, fun h => h.iso hi.symm⟩

/-- Being a flype is a relation between diagrams: it does not depend on the two codes. -/
theorem Iso.isFlype_congr {D E D' E' : PD} (hE : D.Iso E) (hE' : D'.Iso E') :
    D.IsFlype D' ↔ E.IsFlype E' :=
  ⟨fun h => (h.of_iso hE).iso hE', fun h => (h.of_iso hE.symm).iso hE'.symm⟩

/-- The two diagrams of the example are diagrams of a knot: each has one component. -/
theorem numComponents_sixThree :
    sixThree.numComponentsB = 1 ∧ sixThreeFlyped.numComponentsB = 1 := by decide

/-- The two diagrams of the example are alternating. -/
theorem isAlternating_sixThree : sixThree.IsAlternating ∧ sixThreeFlyped.IsAlternating := by
  decide

/-- The two diagrams of the example are reduced. -/
theorem isReduced_sixThree : sixThree.IsReduced ∧ sixThreeFlyped.IsReduced := by decide

/-- The flype of the example keeps the sign of every crossing, the new crossing having the sign
of the crossing `4`, for the directions of the two diagrams that agree away from the turned
tangle.  In particular the two diagrams have the same writhe. -/
theorem sign_sixThreeFlyped : ∀ c : Fin 6,
    sixThreeFlyped.sign sixThreeFlypedOrientation c = sixThree.sign sixThreeOrientation c := by
  decide

/-- The two diagrams of the example have the same writhe. -/
theorem writhe_sixThreeFlyped :
    sixThreeFlyped.writhe sixThreeFlypedOrientation = sixThree.writhe sixThreeOrientation := by
  decide

/-- The flype of the example keeps the Kauffman bracket and, for the directions of the two
diagrams that agree away from the turned tangle, the Jones polynomial: the diagram
`sixThreeFlyped` is `sixThree` seen from the other side of the sphere, up to a relabelling. -/
theorem isFlype_sixThree_jones : sixThree.IsFlype sixThreeFlyped ∧
    LinkPoly.kauffmanBracket sixThreeFlyped = LinkPoly.kauffmanBracket sixThree ∧
    LinkPoly.jones sixThreeFlyped sixThreeFlypedOrientation =
      LinkPoly.jones sixThree sixThreeOrientation := by
  have hB : LinkPoly.kauffmanBracket sixThreeFlyped = LinkPoly.kauffmanBracket sixThree :=
    (LinkPoly.kauffmanBracket_eq_of_iso iso_sixThreeFlyped_turnOver).trans
      (LinkPoly.kauffmanBracket_turnOver _)
  exact ⟨isFlype_sixThree, hB, LinkPoly.jonesSum_eq_of_kauffmanBracket_eq sixThreeOrientation
    sixThreeFlypedOrientation (Or.inl (by decide)) (Or.inl (by decide)) writhe_sixThreeFlyped hB⟩

/-- Another code of the flyped diagram, with other names of the darts, is a flype of `sixThree` as
well: the diagram `sixThree` seen from the other side of the sphere. -/
theorem isFlype_sixThree_turnOver : sixThree.IsFlype sixThree.turnOver :=
  isFlype_sixThree.iso iso_sixThreeFlyped_turnOver

/-- If the crossings of the turned tangle were not changed, the result would not be alternating:
the flyped diagram with the crossings `0` and `1` changed back is not alternating. -/
theorem not_isAlternating_sixThreeFlyped_crossingChange :
    ¬ ((sixThreeFlyped.crossingChange 0).crossingChange (1 : Fin 6)).IsAlternating := by decide

/-! ### Diagrams that are not flypes -/

/-- Diagrams with different numbers of crossings are not related by a flype. -/
theorem not_isFlype_sixThree_trefoil : ¬ sixThree.IsFlype Example.trefoilLeft := fun h =>
  absurd h.numCrossings_eq (by decide)

/-! ### Flypes of diagrams in several pieces -/

/-- The diagram `twoCurls`, two diagrams of the unknot side by side, is in two pieces, and so is
the diagram `threeKinksHopf`, three kinks with a Hopf link beside them. -/
theorem not_isConnected_twoCurls : twoCurls.numPieces = 2 ∧ ¬ twoCurls.IsConnected ∧
    threeKinksHopf.numPieces = 2 ∧ ¬ threeKinksHopf.IsConnected := by decide

/-- In the diagram `twoCurls` the short curve next to either crossing is a flyping circle, and the
flype along it gives back the diagram. -/
theorem isFlypeVia_twoCurls : ∀ (c : Fin 2) (j : ZMod 4),
    twoCurls.IsFlypeVia twoCurls (Equiv.refl _) c j (c, j + 1) (c, j + 2) ∅ := by decide

/-- A diagram in two pieces is a flype of itself: `twoCurls`, along the short curve next to its
crossing `0`. -/
theorem isFlype_twoCurls_self : twoCurls.IsFlype twoCurls := (isFlypeVia_twoCurls 0 0).isFlype

/-- A piece that the curve does not meet lies in either tangle.  Let `P` be a set of crossings
that no arc leaves, containing neither the crossing `c` nor the crossings of the darts `y₁`,
`y₂`: a union of pieces of the diagram other than the piece of `c`.  If `S` is the set of
crossings of a second tangle, then so is `S` with the crossings of `P` added, and so is `S` with
the crossings of `P` taken out. -/
theorem IsFlypeTangle.union_sdiff_of_closed {D : PD} {c : D.Crossing} {j : ZMod 4}
    {y₁ y₂ : D.Dart} {S P : Finset D.Crossing} (h : D.IsFlypeTangle c j y₁ y₂ S)
    (hP : ∀ d : D.Dart, d.1 ∈ P → (D.edge d).1 ∈ P) (hc : c ∉ P) (h₁ : y₁.1 ∉ P)
    (h₂ : y₂.1 ∉ P) :
    D.IsFlypeTangle c j y₁ y₂ (S ∪ P) ∧ D.IsFlypeTangle c j y₁ y₂ (S \ P) := by
  obtain ⟨t₁, t₂, t₃⟩ := h
  have hP' : ∀ d : D.Dart, (D.edge d).1 ∈ P ↔ d.1 ∈ P := fun d =>
    ⟨fun hd => by simpa [D.edge_edge] using hP (D.edge d) hd, hP d⟩
  -- off `P` the side of a dart is not changed
  have off : ∀ d : D.Dart, d.1 ∉ P → D.flypeSide c j (S ∪ P) d = D.flypeSide c j S d ∧
      D.flypeSide c j (S \ P) d = D.flypeSide c j S d := fun d hd => by
    simp [flypeSide, hd]
  -- on `P` the side of a dart is that of all of `P`
  have on : ∀ d : D.Dart, d.1 ∈ P → D.flypeSide c j (S ∪ P) d = true ∧
      D.flypeSide c j (S \ P) d = false := fun d hd => by
    have hdc : ∀ a, d ≠ (c, a) := fun a e => hc (by rw [e] at hd; exact hd)
    simp [flypeSide, hd, hdc]
  have e₁ : (D.edge y₁).1 ∉ P := fun hd => h₁ ((hP' y₁).1 hd)
  have e₂ : (D.edge y₂).1 ∉ P := fun hd => h₂ ((hP' y₂).1 hd)
  refine ⟨⟨by simp [t₁, hc], fun d d1 d2 d3 d4 => ?_, ?_⟩,
    ⟨by simp [t₁], fun d d1 d2 d3 d4 => ?_, ?_⟩⟩
  · by_cases hd : d.1 ∈ P
    · rw [(on d hd).1, (on _ ((hP' d).2 hd)).1]
    · rw [(off d hd).1, (off _ (mt (hP' d).1 hd)).1]
      exact t₂ d d1 d2 d3 d4
  · rw [(off y₁ h₁).1, (off y₂ h₂).1, (off _ e₁).1, (off _ e₂).1]
    exact t₃
  · by_cases hd : d.1 ∈ P
    · rw [(on d hd).2, (on _ ((hP' d).2 hd)).2]
    · rw [(off d hd).2, (off _ (mt (hP' d).1 hd)).2]
      exact t₂ d d1 d2 d3 d4
  · rw [(off y₁ h₁).2, (off y₂ h₂).2, (off _ e₁).2, (off _ e₂).2]
    exact t₃

/-- A flyping circle of one piece of a diagram in two pieces.  The curve through the crossing `1`
of `threeKinksHopf` that crosses the arc between the darts `(0, 1)` and `(1, 0)` twice runs in the
piece with three kinks.  The other piece, the Hopf link at the crossings `3` and `4`, lies on one
side of the curve: the second tangle contains the crossing `2`, and with it both crossings of the
Hopf link or neither. -/
theorem isFlypeTangle_threeKinksHopf_iff : ∀ S : Finset (Fin 5),
    threeKinksHopf.IsFlypingCircle 1 0 (0, 1) (1, 0) ∧
      (threeKinksHopf.IsFlypeTangle 1 0 (0, 1) (1, 0) S ↔ S = {2} ∨ S = {2, 3, 4}) := by
  decide

/-- The two flypes of `threeKinksHopf` along that curve.  With the Hopf link in the first tangle
the flype is the flype of `threeKinks` and the Hopf link is kept; with the Hopf link in the second
tangle it is turned over as well. -/
theorem isFlypeVia_threeKinksHopf :
    threeKinksHopf.IsFlypeVia threeKinksFlypedHopf (Equiv.refl _) 1 0 (0, 1) (1, 0) {2} ∧
      threeKinksHopf.IsFlypeVia threeKinksFlypedHopfTurned (Equiv.refl _) 1 0 (0, 1) (1, 0)
        {2, 3, 4} := by
  decide

/-- A flype of a diagram in two pieces that is no relabelling: the diagram `threeKinksFlypedHopf`
is obtained from `threeKinksHopf` by one flype, in the piece with three kinks, and so is its other
code `threeKinksFlypedHopfTurned`. -/
theorem isFlype_threeKinksHopf : threeKinksHopf.IsFlype threeKinksFlypedHopf ∧
    threeKinksHopf.IsFlype threeKinksFlypedHopfTurned ∧
    ¬ threeKinksHopf.Iso threeKinksFlypedHopf :=
  ⟨isFlypeVia_threeKinksHopf.1.isFlype, isFlypeVia_threeKinksHopf.2.isFlype,
    not_iso_threeKinksHopf_threeKinksFlypedHopf⟩

/-- A diagram with a component without crossings has flypes as well: the diagram `curlCircle`, a
diagram of the unknot with one crossing and a circle beside it, is a flype of itself along the
short curve next to its crossing. -/
theorem isFlype_curlCircle_self : curlCircle.IsFlype curlCircle :=
  IsFlypeVia.isFlype (e := Equiv.refl _) (c := 0) (j := 0) (y₁ := (0, 1)) (y₂ := (0, 2)) (S := ∅)
    (by decide)

/-- A flype does not add a component: the diagram `curlCircle` with a circle beside the crossing is
not a flype of the diagram `curl`. -/
theorem not_isFlype_curl_curlCircle : ¬ curl.IsFlype curlCircle := fun h =>
  absurd h.numComponents_eq (by decide)

/-! ### Flypes that carry a crossing over to another piece -/

/-- A flype along a curve that crosses a circle.  The diagram `twoKinksCircle` consists of a diagram
of the unknot with two nugatory crossings and a circle without crossings.  The curve through the
crossing `0` of the first piece that crosses the circle twice has no crossing in its second
tangle; the flype along it takes the crossing `0` out of the first piece and puts it on the
circle, which gives `twoCurls`. -/
theorem isFlypeAcrossLoop_twoKinksCircle :
    twoKinksCircle.IsFlypeAcrossLoop twoCurls (Equiv.refl _) 0 1 ∅ := by decide

/-- **A flype can change the number of components without crossings**: `twoCurls`, which has none,
is a flype of `twoKinksCircle`, which has one. -/
theorem isFlype_twoKinksCircle_twoCurls :
    twoKinksCircle.IsFlype twoCurls ∧ twoKinksCircle.loops = 1 ∧ twoCurls.loops = 0 :=
  ⟨isFlypeAcrossLoop_twoKinksCircle.isFlype, rfl, rfl⟩

/-- That flype is undone by a flype along a curve that crosses another piece: the curve through the
crossing `0` of `twoCurls` that crosses an arc of the piece of the crossing `1` twice.  The piece
of the crossing `0`, which has no other crossing, becomes a circle. -/
theorem isFlypeAcross_twoCurls :
    twoCurls.IsFlypeAcross twoKinksCircle (Equiv.refl _) 0 3 (1, 0) (1, 1) ∅ := by decide

/-- The diagram `twoKinksCircle` is obtained from `twoCurls` by one flype. -/
theorem isFlype_twoCurls_twoKinksCircle : twoCurls.IsFlype twoKinksCircle :=
  isFlypeAcross_twoCurls.isFlype

/-- A flype along a curve that crosses two arcs of another piece.  The diagram `curlAndKinks`
consists of a diagram of the unknot with the crossing `1` and one with the crossings `0` and `2`,
which are joined by two arcs.  The curve through the crossing `1` that crosses these two arcs has
the crossing `2` in its second tangle; the flype along it puts the crossing `1` between the other
two and leaves a circle, which gives `threeKinksCircle`. -/
theorem isFlypeAcross_curlAndKinks :
    curlAndKinks.IsFlypeAcross threeKinksCircle (Equiv.refl _) 1 2 (2, 2) (2, 1) {2} ∧
      curlAndKinks.edge (2, 2) ≠ (2, 1) := by decide

/-- That flype is undone by the flype along a curve through the crossing `1` of `threeKinksCircle`
that crosses the circle twice and has the crossing `2` in its second tangle. -/
theorem isFlypeAcrossLoop_threeKinksCircle :
    threeKinksCircle.IsFlypeAcrossLoop curlAndKinks (Equiv.refl _) 1 0 {2} := by decide

/-- A flype along a curve that crosses an arc of another piece twice.  In the diagram `kinksAndCurl`
the corners of the crossing `1` before its darts `(1, 1)` and `(1, 3)` lie on one face of the
first piece, and a curve through them is closed across the second piece, where it crosses the arc
with the ends `(3, 0)` and `(3, 1)` twice.  The flype along it, with the crossing `2` in the second
tangle, carries the crossing `1` over to the second piece. -/
theorem isFlypeAcross_kinksAndCurl :
    kinksAndCurl.IsFlypeAcross kinksAndCurlCrossed (Equiv.refl _) 1 0 (3, 0) (3, 1) {2} := by
  decide

/-- A flype of an alternating diagram in two pieces need not be alternating: `kinksAndCurl` is
alternating, and its flype `kinksAndCurlCrossed` is not. -/
theorem isFlype_kinksAndCurl_crossed : kinksAndCurl.IsFlype kinksAndCurlCrossed ∧
    kinksAndCurl.IsAlternating ∧ ¬ kinksAndCurlCrossed.IsAlternating :=
  ⟨isFlypeAcross_kinksAndCurl.isFlype, by decide, by decide⟩

/-! ### The result of a flype is determined -/

/-- Two results of the flype along the same curve, with the same second tangle, differ by a
relabelling: the result of a flype does not depend on the names given to its crossings. -/
theorem IsFlypeVia.iso {D D' D'' : PD} {e : D.Crossing ≃ D'.Crossing}
    {e' : D.Crossing ≃ D''.Crossing} {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart}
    {S : Finset D.Crossing} (h : D.IsFlypeVia D' e c j y₁ y₂ S)
    (h' : D.IsFlypeVia D'' e' c j y₁ y₂ S) : D'.Iso D'' := by
  refine ⟨h.2.2.2.2.trans h'.2.2.2.2.symm, e.symm.trans e', fun _ => 0, fun x i => ?_,
    fun x i => ?_⟩
  · have key := h.2.2.2.1 (D.flypeReflect S (e.symm x, i))
    have key' := h'.2.2.2.1 (D.flypeReflect S (e.symm x, i))
    rw [flypeReflect_flypeReflect] at key key'
    simp only [Equiv.apply_symm_apply] at key
    simp only [add_zero, Equiv.trans_apply]
    rw [key', key]
    simp
  · simp only [add_zero, Equiv.trans_apply]
    rw [D'.isOver_eq, D''.isOver_eq, h'.2.2.1 (e.symm x)]
    have := h.2.2.1 (e.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [this]

/-! ### Alternating diagrams and the writhe -/

/-- A relabelling of an alternating diagram is alternating. -/
theorem Iso.isAlternating {D D' : PD} (hi : D.Iso D') (ha : D.IsAlternating) :
    D'.IsAlternating := by
  obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 hi
  intro d'
  obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d'
  rw [hv.edge_dartEquiv, hv.isOver_dartEquiv, hv.isOver_dartEquiv, ha d]

/-- Every orientation of a diagram gives an orientation of a relabelling with the same writhe. -/
theorem Iso.exists_writhe_eq {D D' : PD} (hi : D.Iso D') (o : D.Orientation) :
    ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o := by
  obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 hi
  exact ⟨hv.mapOrientation o, hv.writhe_mapOrientation o⟩

/-- **A flype of a connected alternating diagram is alternating**, and so is a flype of a reduced
one. -/
theorem IsFlype.isAlternating {D D' : PD} (h : D.IsFlype D') (hD : D.IsConnected ∨ D.IsReduced)
    (ha : D.IsAlternating) : D'.IsAlternating := by
  obtain ⟨D₁, e, c, j, y₁, y₂, S, h, hi⟩ := (isFlype_iff_exists_isFlypeVia hD).1 h
  exact hi.isAlternating (h.isAlternating ha)

/-- A flype does not change a single crossing: the diagram `sixThree` with its crossing `0`
changed, which is not alternating, is not obtained from `sixThree` by one flype, whatever the names
of its crossings and darts. -/
theorem not_isFlype_sixThree_crossingChange :
    ¬ sixThree.IsFlype (sixThree.crossingChange (0 : Fin 6)) := fun h =>
  absurd (h.isAlternating (Or.inl (by decide)) isAlternating_sixThree.1) (by decide)

/-- **A flype keeps the writhe**: every orientation of a diagram gives an orientation of its
flype with the same writhe. -/
theorem IsFlype.exists_writhe_eq {D D' : PD} (h : D.IsFlype D') (o : D.Orientation) :
    ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o := by
  obtain ⟨-, -, D₁, e, c, j, S, h, hi⟩ := h
  obtain ⟨o₁, hs⟩ : ∃ o₁ : D₁.Orientation, ∀ x, D₁.sign o₁ (e x) = D.sign o x := by
    obtain ⟨y₁, y₂, h | h⟩ | h := h
    · exact (h.exists_orientation o).imp fun _ h => h.2
    · exact (h.exists_orientation o).imp fun _ h => h.2
    · exact (h.exists_orientation o).imp fun _ h => h.2
  obtain ⟨o', ho'⟩ := hi.exists_writhe_eq o₁
  exact ⟨o', ho'.trans (Fintype.sum_equiv e _ _ fun x => (hs x).symm).symm⟩

/-- Every orientation of the flype of a diagram comes with an orientation of the diagram with the
same writhe. -/
theorem IsFlype.exists_writhe_eq_symm {D D' : PD} (h : D.IsFlype D') (o' : D'.Orientation) :
    ∃ o : D.Orientation, D.writhe o = D'.writhe o' := by
  obtain ⟨-, -, D₁, e, c, j, S, h, hi⟩ := h
  obtain ⟨o₁, ho₁⟩ := hi.symm.exists_writhe_eq o'
  obtain ⟨o, hs⟩ : ∃ o : D.Orientation, ∀ x, D₁.sign o₁ (e x) = D.sign o x := by
    obtain ⟨y₁, y₂, h | h⟩ | h := h
    · exact (h.exists_orientation_symm o₁).imp fun _ h => h.2
    · exact (h.exists_orientation_symm o₁).imp fun _ h => h.2
    · exact (h.exists_orientation_symm o₁).imp fun _ h => h.2
  exact ⟨o, (Fintype.sum_equiv e _ _ fun x => (hs x).symm).trans ho₁⟩

/-- Observation 2.10 along a sequence: a diagram reached from a connected diagram `D` by flypes and
relabellings is connected, is alternating if `D` is, and has, for each orientation of `D`, an
orientation with the same writhe. -/
theorem isAlternating_and_writhe_of_reflTransGen {D D' : PD} (hD : D.IsConnected)
    (h : Relation.ReflTransGen (fun D D' => D.IsFlype D' ∨ D.Iso D') D D') :
    D'.IsConnected ∧ (D.IsAlternating → D'.IsAlternating) ∧
      ∀ o : D.Orientation, ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o := by
  induction h with
  | refl => exact ⟨hD, id, fun o => ⟨o, rfl⟩⟩
  | tail _ hs ih =>
    obtain ⟨hc, ha, ho⟩ := ih
    rcases hs with hf | hi
    · refine ⟨hf.isConnected_iff.1 hc, fun h => hf.isAlternating (Or.inl hc) (ha h), fun o => ?_⟩
      obtain ⟨o₁, h₁⟩ := ho o
      obtain ⟨o₂, h₂⟩ := hf.exists_writhe_eq o₁
      exact ⟨o₂, h₂.trans h₁⟩
    · refine ⟨hi.isConnected_iff.1 hc, fun h => hi.isAlternating (ha h), fun o => ?_⟩
      obtain ⟨o₁, h₁⟩ := ho o
      obtain ⟨o₂, h₂⟩ := hi.exists_writhe_eq o₁
      exact ⟨o₂, h₂.trans h₁⟩

/-! ### Flypes along short curves -/

/-- A dart of the flyped diagram is not an old dart of `c`, so a path stops there. -/
theorem flypeThrough_flypeStart (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (b : Bool)
    (z : D.Dart) : D.flypeThrough c j y₁ y₂ b (D.flypeStart c z) = D.flypeStart c z := by
  unfold flypeStart
  split_ifs with h
  · rfl
  · simp [flypeThrough, h]

/-- The arcs of the flyped diagram, read in the picture with the new crossing: the dart `d` is
joined to the dart `d'` if the path from `d` along an arc and at most twice across `c` ends
at `d'`. -/
theorem flypeEdge_eq_of_flypeStart (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart)
    (b : Bool) (d d' : D.Dart)
    (h : D.flypeThrough c j y₁ y₂ b (D.flypeThrough c j y₁ y₂ b
      (D.flypeInsert j y₁ y₂ b (D.flypeStart c d))) = D.flypeStart c d') :
    D.flypeEdge c j y₁ y₂ b d = d' := by
  unfold flypeEdge
  change Sum.elim id (fun a => (c, a)) (D.flypeThrough c j y₁ y₂ b (D.flypeThrough c j y₁ y₂ b
      (D.flypeInsert j y₁ y₂ b (D.flypeStart c d)))) = d'
  rw [h]
  unfold flypeStart
  split_ifs with h'
  · simp [← h']
  · rfl

/-- The flype along a short curve, which cuts the diagram right next to `c` where it leaves `c` at
two neighbouring darts, does not change the arcs: the new crossing takes the place of `c`.  The
two darts may be the ends of one arc, a kink at `c`, which the curve then crosses twice. -/
theorem flypeEdge_adjacent (D : PD) (c : D.Crossing) (j : ZMod 4) (d : D.Dart) :
    D.flypeEdge c j (c, j + 1) (c, j + 2) true d = D.edge d := by
  have k : ∀ j : ZMod 4, j + 3 ≠ j + 1 ∧ j + 3 ≠ j + 2 ∧ j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 ∧
      j + 3 + 2 = j + 1 ∧ j + 1 + 2 = j + 3 ∧ j + 3 ≠ j ∧ j + 2 + 2 = j ∧
      ∀ a, a ≠ j + 1 → a ≠ j + 2 → a ≠ j + 3 → a = j := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := k j
  have e1 := D.edge_ne (c, j + 1)
  have e2 := D.edge_ne (c, j + 2)
  have hh : D.edge (c, j + 1) = (c, j + 2) ↔ (c, j + 2) = D.edge (c, j + 1) := eq_comm
  have hh' : D.edge (c, j + 2) = (c, j + 1) ↔ (c, j + 2) = D.edge (c, j + 1) :=
    ⟨fun e => by rw [← e, D.edge_edge], fun e => by rw [e, D.edge_edge]⟩
  -- the place of a dart of `D` in the picture with the new crossing
  let σ : D.Dart → D.Dart ⊕ ZMod 4 := fun z =>
    if z = (c, j + 1) then Sum.inr (j + 1) else if z = (c, j + 2) then Sum.inr (j + 2)
    else Sum.inl z
  have F1 : D.flypeInsert j (c, j + 1) (c, j + 2) true (Sum.inl (c, j + 1)) = Sum.inr (j + 3) := by
    by_cases hk : (c, j + 2) = D.edge (c, j + 1) <;> simp [flypeInsert, hk]
  have F2 : D.flypeInsert j (c, j + 1) (c, j + 2) true (Sum.inl (c, j + 2)) = Sum.inr j := by
    by_cases hk : (c, j + 2) = D.edge (c, j + 1) <;> simp [flypeInsert, k5.symm, hk, e1]
  have F3 : ∀ z, z ≠ (c, j + 1) → z ≠ (c, j + 2) →
      D.flypeInsert j (c, j + 1) (c, j + 2) true (Sum.inl z) = σ (D.edge z) := by
    intro z z1 z2
    have z3 : D.edge z = (c, j + 1) ↔ z = D.edge (c, j + 1) :=
      ⟨fun e => by rw [← e, D.edge_edge], fun e => by rw [e, D.edge_edge]⟩
    have z4 : D.edge z = (c, j + 2) ↔ z = D.edge (c, j + 2) :=
      ⟨fun e => by rw [← e, D.edge_edge], fun e => by rw [e, D.edge_edge]⟩
    by_cases hk : (c, j + 2) = D.edge (c, j + 1)
    · have z5 : ¬ z = D.edge (c, j + 1) := by rw [← hk]; exact z2
      have z6 : ¬ z = D.edge (c, j + 2) := by rw [hh'.2 hk]; exact z1
      simp only [flypeInsert, σ, if_pos hk, z1, z2, if_false, z3, z4, z5, z6]
    · simp only [flypeInsert, σ, hk, z1, z2, if_false, z3, z4]
  have L : ∀ z, D.flypeThrough c j (c, j + 1) (c, j + 2) true (σ z) = D.flypeStart c z := by
    rintro ⟨x, a⟩
    by_cases hx : x = c
    · subst hx
      by_cases a1 : a = j + 1
      · subst a1; simp [σ, flypeThrough, flypeStart]
      by_cases a2 : a = j + 2
      · subst a2; simp [σ, flypeThrough, flypeStart, k5.symm]
      by_cases a3 : a = j + 3
      · subst a3
        simp only [σ, Prod.mk.injEq, true_and, k1, k2, if_false, flypeThrough_inl_self, k6, F1]
        simp [flypeStart]
      · obtain rfl := k10 a a1 a2 a3
        simp only [σ, Prod.mk.injEq, true_and, k3, k4, if_false, flypeThrough_inl_self, F2]
        simp [flypeStart]
    · simp [σ, flypeThrough, flypeStart, hx]
  refine D.flypeEdge_eq_of_flypeStart c j _ _ true d _ ?_
  obtain ⟨x, a⟩ := d
  by_cases hx : x = c
  · subst hx
    have hs : D.flypeStart x (x, a) = Sum.inr a := by simp [flypeStart]
    rw [hs]
    by_cases a1 : a = j + 1
    · subst a1
      have : D.flypeInsert j (x, j + 1) (x, j + 2) true (Sum.inr (j + 1)) =
          σ (D.edge (x, j + 1)) := by
        by_cases hk : (x, j + 2) = D.edge (x, j + 1)
        · simp [flypeInsert, σ, k1.symm, k3.symm, ← hk]
        · simp [flypeInsert, σ, k1.symm, e1, hh.not.2 hk, hk]
      rw [this, L, flypeThrough_flypeStart]
    by_cases a2 : a = j + 2
    · subst a2
      have : D.flypeInsert j (x, j + 1) (x, j + 2) true (Sum.inr (j + 2)) =
          σ (D.edge (x, j + 2)) := by
        by_cases hk : (x, j + 2) = D.edge (x, j + 1)
        · simp [flypeInsert, σ, k2.symm, k5.symm, k4.symm, if_pos hk, hh'.2 hk]
        · simp [flypeInsert, σ, k2.symm, k5.symm, k4.symm, e2, hh'.not.2 hk, hk]
      rw [this, L, flypeThrough_flypeStart]
    by_cases a3 : a = j + 3
    · subst a3
      have : D.flypeInsert j (x, j + 1) (x, j + 2) true (Sum.inr (j + 3)) = Sum.inl (x, j + 1) := by
        by_cases hk : (x, j + 2) = D.edge (x, j + 1) <;> simp [flypeInsert, hk]
      rw [this, flypeThrough_inl_self, k7, F3 _ (by simp [k1]) (by simp [k2]), L]
    · obtain rfl := k10 a a1 a2 a3
      have : D.flypeInsert a (x, a + 1) (x, a + 2) true (Sum.inr a) = Sum.inl (x, a + 2) := by
        by_cases hk : (x, a + 2) = D.edge (x, a + 1) <;> simp [flypeInsert, k8.symm, k3, hk]
      rw [this, flypeThrough_inl_self, k9, F3 _ (by simp [k3]) (by simp [k4]), L]
  · have hs : D.flypeStart c (x, a) = Sum.inl (x, a) := by simp [flypeStart, hx]
    rw [hs, F3 _ (by simp [hx]) (by simp [hx]), L, flypeThrough_flypeStart]

/-- The flype along a short curve through `c`, which cuts the diagram right next to `c` where it
leaves `c` at two neighbouring darts, has no crossing in its second tangle and gives back the
diagram.  This holds also at a kink, where the two darts are the ends of one arc. -/
theorem isFlypeVia_adjacent (D : PD) (c : D.Crossing) (j : ZMod 4) :
    D.IsFlypeVia D (Equiv.refl _) c j (c, j + 1) (c, j + 2) ∅ := by
  have hs : D.flypeSide c j ∅ (c, j + 1) = true := by simp [flypeSide]
  refine ⟨D.isFlypingCircle_adjacent c j, ⟨by simp, ?_, ?_⟩, fun x => by simp, fun d => ?_, rfl⟩
  · intro d d1 d2 d3 d4
    have d5 : D.edge d ≠ (c, j + 1) := fun e => d3 (by rw [← e, D.edge_edge])
    have d6 : D.edge d ≠ (c, j + 2) := fun e => d4 (by rw [← e, D.edge_edge])
    simp [flypeSide, d1, d2, d5, d6]
  · split_ifs with h
    · simp [flypeSide]
    · have h1 : D.edge (c, j + 1) ≠ (c, j + 2) := fun e => h e.symm
      have h' : D.edge (c, j + 2) ≠ (c, j + 1) := fun e => h1 (by rw [← e, D.edge_edge])
      refine ⟨by simp [flypeSide], by simp [flypeSide], ?_, ?_⟩
      · simp [flypeSide, D.edge_ne, h1]
      · simp [flypeSide, D.edge_ne, h']
  · simp [flypeReflect, hs, D.flypeEdge_adjacent c j]

/-- The two arcs that leave a crossing at two neighbouring darts are cut by a flyping circle, and
the flype along it does not change the diagram: every diagram with a crossing is a flype of
itself, whether it is connected or in several pieces, and a diagram without crossings is not. -/
theorem isFlype_self_iff {D : PD} : D.IsFlype D ↔ 0 < D.numCrossings := by
  constructor
  · rintro ⟨-, -, -, -, c, -⟩
    exact c.pos
  · intro hn
    exact (D.isFlypeVia_adjacent ⟨0, hn⟩ 0).isFlype

/-- A diagram without crossings has no flype: a flyping circle passes through a crossing.  So the
empty diagram and the diagrams made of circles are flypes of no diagram, not even of
themselves. -/
theorem not_isFlype_of_numCrossings_eq_zero {D : PD} (h : D.numCrossings = 0) (D' : PD) :
    ¬ D.IsFlype D' := by
  rintro ⟨-, -, -, -, c, -⟩
  exact absurd c.pos (by omega)

/-- A relabelling of a diagram with a crossing is a flype of it, along a short curve next to a
crossing. -/
theorem Iso.isFlype {D D' : PD} (hi : D.Iso D') (hn : 0 < D.numCrossings) : D.IsFlype D' :=
  (isFlype_self_iff.2 hn).iso hi

/-! ### Two flypes away -/

/-- A flype read off the two codes: if `D'` is a flype of a connected diagram `D`, there are a
flyping circle of `D` with its second tangle, a bijection `f` of the crossings and a renumbering
`ρ` of the darts at each crossing, such that the arcs and the over strands of `D'` are those that
the flype gives, renamed by `f` and `ρ`. -/
theorem IsFlype.exists_relabelled {D D' : PD} (h : D.IsFlype D') (hD : D.IsConnected) :
    ∃ (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (S : Finset D.Crossing),
      (D.IsFlypingCircle c j y₁ y₂ ∧ D.IsFlypeTangle c j y₁ y₂ S) ∧
      ∃ (f : D.Crossing ≃ D'.Crossing) (ρ : D.Crossing → ZMod 4),
        (∀ x, D'.isOver (f x, 1 + ρ x) = (D.oddOver x != decide (x ∈ S))) ∧
        ∀ d, D'.edge (f (D.flypeReflect S d).1,
            (D.flypeReflect S d).2 + ρ (D.flypeReflect S d).1) =
          (f (D.flypeReflect S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d)).1,
            (D.flypeReflect S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d)).2 +
              ρ (D.flypeReflect S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d)).1) := by
  obtain ⟨D₁, e, c, j, y₁, y₂, S, ⟨hc, ht, ho, he, -⟩, -, e', r', hedge, hover⟩ :=
    (isFlype_iff_exists_isFlypeVia (Or.inl hD)).1 h
  refine ⟨c, j, y₁, y₂, S, ⟨hc, ht⟩, e.trans e', fun x => r' (e x), fun x => ?_, fun d => ?_⟩
  · rw [← ho x]
    exact hover (e x) 1
  · have h₁ := hedge (e (D.flypeReflect S d).1) (D.flypeReflect S d).2
    rw [he d] at h₁
    exact h₁

/-- A second flype of the diagram with three kinks: the flype of `threeKinksFlyped` along the
curve through its crossing `0` that crosses the kink at the crossing `2` twice, with no crossing
in the second tangle, is `threeKinksTwice`. -/
theorem isFlypeVia_threeKinksTwice :
    threeKinksFlyped.IsFlypeVia threeKinksTwice (Equiv.refl _) 0 1 (2, 3) (2, 0) ∅ := by decide

/-- The diagram `threeKinksTwice` is obtained from `threeKinksFlyped` by one flype. -/
theorem isFlype_threeKinksFlyped_threeKinksTwice : threeKinksFlyped.IsFlype threeKinksTwice :=
  isFlypeVia_threeKinksTwice.isFlype

/-- The second flype of the diagram with three kinks with its curve named: the flype of
`threeKinksFlyped` along the curve through the crossing `0` that crosses the arc with the ends
`(2, 3)` and `(2, 0)` twice, with no crossing in the tangle that is turned over, gives the code
`threeKinksTwice`, which is thus a flype of `threeKinksFlyped`.  On its way the arc that leaves
the crossing `0` comes back to that crossing. -/
theorem isFlype_threeKinksFlyped_along :
    threeKinksFlyped.IsFlypeVia threeKinksTwice (Equiv.refl _) 0 1 (2, 3) (2, 0) ∅ ∧
      threeKinksFlyped.IsFlype threeKinksTwice :=
  ⟨isFlypeVia_threeKinksTwice, isFlype_threeKinksFlyped_threeKinksTwice⟩

/-- No flyping circle of `threeKinks`, with any renaming of the crossings and the darts of the
result, gives `threeKinksTwice`. -/
theorem not_exists_relabelled_threeKinks_threeKinksTwice :
    ¬ ∃ (c : Fin 3) (j : ZMod 4) (y₁ y₂ : Fin 3 × ZMod 4) (S : Finset (Fin 3)),
      (threeKinks.IsFlypingCircle c j y₁ y₂ ∧ threeKinks.IsFlypeTangle c j y₁ y₂ S) ∧
      ∃ (f : Fin 3 ≃ Fin 3) (ρ : Fin 3 → ZMod 4),
        (∀ x, threeKinksTwice.isOver (f x, 1 + ρ x) =
          (threeKinks.oddOver x != decide (x ∈ S))) ∧
        ∀ d, threeKinksTwice.edge (f (threeKinks.flypeReflect S d).1,
            (threeKinks.flypeReflect S d).2 + ρ (threeKinks.flypeReflect S d).1) =
          (f (threeKinks.flypeReflect S
              (threeKinks.flypeEdge c j y₁ y₂ (threeKinks.flypeSide c j S y₁) d)).1,
            (threeKinks.flypeReflect S
              (threeKinks.flypeEdge c j y₁ y₂ (threeKinks.flypeSide c j S y₁) d)).2 +
              ρ (threeKinks.flypeReflect S
                (threeKinks.flypeEdge c j y₁ y₂ (threeKinks.flypeSide c j S y₁) d)).1) := by
  decide +kernel

/-- One flype is not enough: the diagram `threeKinksTwice`, which is obtained from `threeKinks` by
two flypes, is not a flype of `threeKinks`, whatever the names of its crossings and darts. -/
theorem not_isFlype_threeKinks_threeKinksTwice : ¬ threeKinks.IsFlype threeKinksTwice := fun h =>
  not_exists_relabelled_threeKinks_threeKinksTwice (h.exists_relabelled (by decide))

/-! ### Diagrams whose flypes give the diagram back -/

/-- If every flyping circle of a connected diagram `D`, with every choice of the second tangle,
gives a code `T` up to the names of the crossings and the numbering of their darts, then every
flype of `D` is a relabelling of `T`. -/
theorem IsFlype.iso_of_forall {D D' T : PD} (h : D.IsFlype D') (hD : D.IsConnected)
    (hl : T.loops = 0)
    (hT : ∀ (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (S : Finset D.Crossing),
      D.IsFlypingCircle c j y₁ y₂ → D.IsFlypeTangle c j y₁ y₂ S →
      ∃ (g : D.Crossing ≃ T.Crossing) (σ : D.Crossing → ZMod 4),
        (∀ x, T.isOver (g x, 1 + σ x) = (D.oddOver x != decide (x ∈ S))) ∧
        ∀ d, T.edge (g (D.flypeReflect S d).1,
            (D.flypeReflect S d).2 + σ (D.flypeReflect S d).1) =
          (g (D.flypeReflect S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d)).1,
            (D.flypeReflect S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d)).2 +
              σ (D.flypeReflect S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d)).1)) :
    D'.Iso T := by
  have hov : ∀ (E : PD) (c : E.Crossing) (a k : ZMod 4),
      E.isOver (c, a + k) = (E.isOver (c, a) != decide (k = 1 ∨ k = 3)) := by
    have key : ∀ (a k : ZMod 4) (b : Bool), (decide (a + k = 1 ∨ a + k = 3) == b) =
        ((decide (a = 1 ∨ a = 3) == b) != decide (k = 1 ∨ k = 3)) := by decide
    intro E c a k
    rw [E.isOver_eq, E.isOver_eq]
    exact key a k _
  obtain ⟨c, j, y₁, y₂, S, ⟨hc, ht⟩, f, ρ, hO, hE⟩ := h.exists_relabelled hD
  have hl' : D'.loops = 0 := by
    have h1 := D'.isConnected_iff_numPieces_add_loops.1 (h.isConnected_iff.1 hD)
    have h2 := D'.numPieces_pos_iff.2 (f c).pos
    omega
  obtain ⟨g, σ, hO', hE'⟩ := hT c j y₁ y₂ S hc ht
  refine ⟨hl'.trans hl.symm, f.symm.trans g, fun c' => σ (f.symm c') - ρ (f.symm c'),
    fun c' i => ?_, fun c' i => ?_⟩
  · have h1 := hE (D.flypeReflect S (f.symm c', i - ρ (f.symm c')))
    have h2 := hE' (D.flypeReflect S (f.symm c', i - ρ (f.symm c')))
    rw [D.flypeReflect_flypeReflect] at h1 h2
    simp only [Equiv.apply_symm_apply, sub_add_cancel] at h1
    rw [h1]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have e1 : i + (σ (f.symm c') - ρ (f.symm c')) = i - ρ (f.symm c') + σ (f.symm c') := by abel
    rw [e1, h2]
    refine Prod.ext rfl ?_
    simp only
    abel
  · have k1 : i + (σ (f.symm c') - ρ (f.symm c')) =
        1 + σ (f.symm c') + (i - ρ (f.symm c') - 1) := by abel
    have k2 : i = 1 + ρ (f.symm c') + (i - ρ (f.symm c') - 1) := by abel
    have h3 := hO (f.symm c')
    rw [Equiv.apply_symm_apply] at h3
    simp only [Equiv.trans_apply]
    rw [k1, hov, hO']
    conv_rhs => rw [k2, hov, h3]

set_option maxRecDepth 1000000 in
/-- Every flyping circle of the standard diagram of the trefoil, with every choice of the second
tangle, gives the same diagram back: the circle goes round a row of crossings joined by bigons,
and the flype carries the crossing from one end of the row to the other. -/
theorem exists_relabelled_trefoilLeft : ∀ (c : Example.trefoilLeft.Crossing) (j : ZMod 4)
    (y₁ y₂ : Example.trefoilLeft.Dart) (S : Finset Example.trefoilLeft.Crossing),
    Example.trefoilLeft.IsFlypingCircle c j y₁ y₂ → Example.trefoilLeft.IsFlypeTangle c j y₁ y₂ S →
    ∃ (g : Equiv.Perm Example.trefoilLeft.Crossing) (σ : Example.trefoilLeft.Crossing → ZMod 4),
      (∀ x, Example.trefoilLeft.isOver (g x, 1 + σ x) =
        (Example.trefoilLeft.oddOver x != decide (x ∈ S))) ∧
      ∀ d, Example.trefoilLeft.edge (g (Example.trefoilLeft.flypeReflect S d).1,
          (Example.trefoilLeft.flypeReflect S d).2 +
            σ (Example.trefoilLeft.flypeReflect S d).1) =
        (g (Example.trefoilLeft.flypeReflect S (Example.trefoilLeft.flypeEdge c j y₁ y₂
            (Example.trefoilLeft.flypeSide c j S y₁) d)).1,
          (Example.trefoilLeft.flypeReflect S (Example.trefoilLeft.flypeEdge c j y₁ y₂
            (Example.trefoilLeft.flypeSide c j S y₁) d)).2 +
            σ (Example.trefoilLeft.flypeReflect S (Example.trefoilLeft.flypeEdge c j y₁ y₂
              (Example.trefoilLeft.flypeSide c j S y₁) d)).1) := by
  decide

/-- The standard diagram of the trefoil has no flype but its relabellings: a flype along a curve
that goes round crossings joined by bigons does not change the diagram. -/
theorem isFlype_trefoilLeft_iff (D' : PD) :
    Example.trefoilLeft.IsFlype D' ↔ Example.trefoilLeft.Iso D' :=
  ⟨fun h => (h.iso_of_forall (by decide) rfl exists_relabelled_trefoilLeft).symm,
    fun h => h.isFlype (by decide)⟩

set_option maxRecDepth 1000000 in
/-- Every flyping circle of the standard diagram of the Hopf link gives the same diagram back. -/
theorem exists_relabelled_hopf : ∀ (c : Example.hopf.Crossing) (j : ZMod 4)
    (y₁ y₂ : Example.hopf.Dart) (S : Finset Example.hopf.Crossing),
    Example.hopf.IsFlypingCircle c j y₁ y₂ → Example.hopf.IsFlypeTangle c j y₁ y₂ S →
    ∃ (g : Equiv.Perm Example.hopf.Crossing) (σ : Example.hopf.Crossing → ZMod 4),
      (∀ x, Example.hopf.isOver (g x, 1 + σ x) =
        (Example.hopf.oddOver x != decide (x ∈ S))) ∧
      ∀ d, Example.hopf.edge (g (Example.hopf.flypeReflect S d).1,
          (Example.hopf.flypeReflect S d).2 + σ (Example.hopf.flypeReflect S d).1) =
        (g (Example.hopf.flypeReflect S (Example.hopf.flypeEdge c j y₁ y₂
            (Example.hopf.flypeSide c j S y₁) d)).1,
          (Example.hopf.flypeReflect S (Example.hopf.flypeEdge c j y₁ y₂
            (Example.hopf.flypeSide c j S y₁) d)).2 +
            σ (Example.hopf.flypeReflect S (Example.hopf.flypeEdge c j y₁ y₂
              (Example.hopf.flypeSide c j S y₁) d)).1) := by
  decide

/-- The standard diagram of the Hopf link has no flype but its relabellings. -/
theorem isFlype_hopf_iff (D' : PD) : Example.hopf.IsFlype D' ↔ Example.hopf.Iso D' :=
  ⟨fun h => (h.iso_of_forall (by decide) rfl exists_relabelled_hopf).symm,
    fun h => h.isFlype (by decide)⟩

/-! ### The entire flype -/

/-- The flype along the curve that goes round all crossings but `c`: the arcs of the result are
the arcs of `D`, with the darts `j`, `j + 3` of `c` exchanged and the darts `j + 1`, `j + 2` of
`c` exchanged.  If one arc joins the darts `j` and `j + 3` of `c`, the curve crosses that arc
twice, and its two ends do not lie on the side of the second tangle. -/
theorem flypeEdge_entire (D : PD) (c : D.Crossing) (j : ZMod 4) (b : Bool)
    (hb : D.edge (c, j + 3) = (c, j) → b = false) (d : D.Dart) :
    D.flypeEdge c j (D.edge (c, j)) (D.edge (c, j + 3)) b
        (if d.1 = c then (c, 2 * j + 3 - d.2) else d) =
      if (D.edge d).1 = c then (c, 2 * j + 3 - (D.edge d).2) else D.edge d := by
  have k : ∀ j : ZMod 4, j + 3 ≠ j + 1 ∧ j + 3 ≠ j + 2 ∧ j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 ∧
      j + 3 + 2 = j + 1 ∧ j + 1 + 2 = j + 3 ∧ j + 3 ≠ j ∧ j + 2 + 2 = j ∧
      2 * j + 3 - j = j + 3 ∧ 2 * j + 3 - (j + 3) = j ∧ 2 * j + 3 - (j + 1) = j + 2 ∧
      2 * j + 3 - (j + 2) = j + 1 ∧
      ∀ a, a ≠ j + 1 → a ≠ j + 2 → a ≠ j + 3 → a = j := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, q0, q3, q1, q2, k10⟩ := k j
  have e1 := D.edge_ne (c, j)
  have e2 := D.edge_ne (c, j + 3)
  set y₁ := D.edge (c, j) with hy₁
  set y₂ := D.edge (c, j + 3) with hy₂
  have ey₁ : D.edge y₁ = (c, j) := D.edge_edge _
  have ey₂ : D.edge y₂ = (c, j + 3) := D.edge_edge _
  let κ : D.Dart → D.Dart := fun d => if d.1 = c then (c, 2 * j + 3 - d.2) else d
  -- the place of a dart of `D` in the picture with the new crossing
  let σ : D.Dart → D.Dart ⊕ ZMod 4 := fun z =>
    if z = (c, j) then Sum.inr (j + 3) else if z = (c, j + 3) then Sum.inr j else Sum.inl z
  -- the arcs of the picture with the new crossing
  have G : D.flypeInsert j y₁ y₂ b (Sum.inl (c, j)) = Sum.inr (j + 1) ∧
      D.flypeInsert j y₁ y₂ b (Sum.inl (c, j + 3)) = Sum.inr (j + 2) ∧
      (∀ z, z ≠ (c, j) → z ≠ (c, j + 3) →
        D.flypeInsert j y₁ y₂ b (Sum.inl z) = σ (D.edge z)) ∧
      D.flypeInsert j y₁ y₂ b (Sum.inr (j + 2)) = Sum.inl (c, j + 3) ∧
      D.flypeInsert j y₁ y₂ b (Sum.inr (j + 1)) = Sum.inl (c, j) ∧
      D.flypeInsert j y₁ y₂ b (Sum.inr j) = σ (D.edge (c, j + 3)) ∧
      D.flypeInsert j y₁ y₂ b (Sum.inr (j + 3)) = σ (D.edge (c, j)) := by
    by_cases h : y₂ = (c, j)
    · -- one arc joins the darts `j` and `j + 3` of `c`
      obtain rfl := hb h
      have h' : y₁ = (c, j + 3) := by rw [← ey₂, h]
      have E : D.edge (c, j + 3) = (c, j) := hy₂.symm.trans h
      have E' : D.edge (c, j) = (c, j + 3) := hy₁.symm.trans h'
      rw [h', h]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [flypeInsert, E, k8.symm]
      · simp [flypeInsert, E]
      · intro z z1 z2
        have z3 : D.edge z ≠ (c, j) := fun e => z2 (by rw [← E', ← e, D.edge_edge])
        have z4 : D.edge z ≠ (c, j + 3) := fun e => z1 (by rw [← E, ← e, D.edge_edge])
        simp [flypeInsert, σ, E, z1, z2, z3, z4]
      · simp [flypeInsert, E]
      · simp [flypeInsert, E, k5]
      · simp [flypeInsert, σ, E, k4, k3]
      · simp [flypeInsert, σ, E, E', k2, k1, k8]
    · -- the curve crosses two arcs
      have h' : y₁ ≠ (c, j + 3) := fun e => h (by rw [hy₂, ← e, ey₁])
      have hn : ¬ y₂ = D.edge y₁ := by rw [ey₁]; exact h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [flypeInsert, h, ey₁, Ne.symm e1]
      · simp [flypeInsert, h, ey₁, ey₂, Ne.symm h', Ne.symm e2, k8]
      · intro z z1 z2
        have z3 : z = y₁ ↔ D.edge z = (c, j) :=
          ⟨fun e => by rw [e, ey₁], fun e => by rw [hy₁, ← e, D.edge_edge]⟩
        have z4 : z = y₂ ↔ D.edge z = (c, j + 3) :=
          ⟨fun e => by rw [e, ey₂], fun e => by rw [hy₂, ← e, D.edge_edge]⟩
        simp only [flypeInsert, σ, h, ey₁, ey₂, z1, z2, if_false, z3, z4]
      · simp [flypeInsert, hn, k2.symm, k5.symm, k4.symm, ey₂]
      · simp [flypeInsert, h, k1.symm, ey₁]
      · simp [flypeInsert, hn, σ, k8.symm, k3, ← hy₂, h, e2]
      · simp [flypeInsert, hn, σ, ← hy₁, h', e1]
  obtain ⟨G1, G2, G3, H1, H2, H3, H4⟩ := G
  have L : ∀ z, D.flypeThrough c j y₁ y₂ b (σ z) = D.flypeStart c (κ z) := by
    rintro ⟨x, a⟩
    by_cases hx : x = c
    · subst hx
      by_cases a1 : a = j + 1
      · subst a1
        simp only [σ, κ, Prod.mk.injEq, true_and, k3.symm, k1.symm, if_false,
          flypeThrough_inl_self, k7, G2, q1]
        simp [flypeStart]
      by_cases a2 : a = j + 2
      · subst a2
        simp only [σ, κ, Prod.mk.injEq, true_and, k4.symm, k2.symm, if_false,
          flypeThrough_inl_self, k9, G1, q2]
        simp [flypeStart]
      by_cases a3 : a = j + 3
      · subst a3
        simp [σ, κ, flypeThrough, flypeStart, k8, q3]
      · obtain rfl := k10 a a1 a2 a3
        simp [σ, κ, flypeThrough, flypeStart, q0]
    · simp [σ, κ, flypeThrough, flypeStart, hx]
  change D.flypeEdge c j y₁ y₂ b (κ d) = κ (D.edge d)
  refine D.flypeEdge_eq_of_flypeStart c j _ _ b _ _ ?_
  obtain ⟨x, a⟩ := d
  by_cases hx : x = c
  · subst hx
    by_cases a1 : a = j + 1
    · subst a1
      have hs : D.flypeStart x (κ (x, j + 1)) = Sum.inr (j + 2) := by simp [flypeStart, κ, q1]
      rw [hs, H1, flypeThrough_inl_self, k6, G3 _ (by simp [k3.symm]) (by simp [k1.symm]), L]
    by_cases a2 : a = j + 2
    · subst a2
      have hs : D.flypeStart x (κ (x, j + 2)) = Sum.inr (j + 1) := by simp [flypeStart, κ, q2]
      rw [hs, H2, flypeThrough_inl_self, G3 _ (by simp [k4.symm]) (by simp [k2.symm]), L]
    by_cases a3 : a = j + 3
    · subst a3
      have hs : D.flypeStart x (κ (x, j + 3)) = Sum.inr j := by simp [flypeStart, κ, q3]
      rw [hs, H3, L, flypeThrough_flypeStart]
    · obtain rfl := k10 a a1 a2 a3
      have hs : D.flypeStart x (κ (x, a)) = Sum.inr (a + 3) := by simp [flypeStart, κ, q0]
      rw [hs, H4, L, flypeThrough_flypeStart]
  · have hs : D.flypeStart c (κ (x, a)) = Sum.inl (x, a) := by simp [flypeStart, κ, hx]
    rw [hs, G3 _ (by simp [hx]) (by simp [hx]), L, flypeThrough_flypeStart]

/-- The entire flype.  The curve through the crossing `c` that cuts the two arcs leaving `c` at
the darts `j` and `j + 3`, at their far ends, goes round all other crossings, so that the first
tangle has no crossing; if one arc joins these two darts, the curve crosses that arc twice.  The
flype along it gives the code of `D` seen from the other side of the sphere, in which the dart
`a` of `c` takes the name `2 j + 3 - a` and the dart `a` of any other crossing the name `-a`. -/
theorem isFlypeVia_entire (D : PD) (c : D.Crossing) (j : ZMod 4) :
    D.IsFlypeVia (D.turnOverBy fun x => if x = c then 2 * j + 3 else 0) (Equiv.refl _) c j
      (D.edge (c, j)) (D.edge (c, j + 3)) (Finset.univ.erase c) := by
  have k : ∀ j : ZMod 4, j + 3 ≠ j ∧ j + 3 + 1 = j ∧ j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 3 ≠ j + 1 ∧
      j + 3 ≠ j + 2 ∧ (∀ a, a ≠ j → a ≠ j + 3 → a = j + 1 ∨ a = j + 2) ∧
      ∀ b : Bool, (!(decide (2 * j + 3 - 1 = 1 ∨ 2 * j + 3 - 1 = 3) == b)) = b := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k j
  have side : ∀ z : D.Dart, D.flypeSide c j (Finset.univ.erase c) z =
      !(decide (z = (c, j)) || decide (z = (c, j + 3))) := by
    rintro ⟨x, a⟩
    by_cases hx : x = c
    · subst hx
      by_cases a0 : a = j
      · subst a0; simp [flypeSide, k3, k4]
      by_cases a3 : a = j + 3
      · subst a3; simp [flypeSide, k5, k6]
      · rcases k7 a a0 a3 with rfl | rfl <;> simp [flypeSide, k3.symm, k4.symm, k5.symm, k6.symm]
    · simp [flypeSide, hx]
  have hb : D.edge (c, j + 3) = (c, j) →
      D.flypeSide c j (Finset.univ.erase c) (D.edge (c, j)) = false := by
    intro h
    have h' : D.edge (c, j) = (c, j + 3) := by rw [← h, D.edge_edge]
    rw [side, h']; simp
  refine ⟨⟨fun e => k1 (by simpa [D.edge_edge] using congrArg D.edge e), ?_, ?_, ?_⟩,
    ⟨by simp, ?_, ?_⟩, fun x => ?_, fun d => ?_, rfl⟩
  · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    rw [zpow_one]
    show D.rot (D.edge (D.edge (c, j))) = _
    rw [D.edge_edge, rot]
  · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    rw [zpow_one, D.edge_edge]
    show D.rot (D.edge (D.edge (c, j + 3))) = _
    rw [D.edge_edge, rot, k2]
  · rw [D.edge_edge]
  · intro d d1 d2 d3 d4
    rw [D.edge_edge] at d3 d4
    have d5 : D.edge d ≠ (c, j) := fun e => d1 (by rw [← e, D.edge_edge])
    have d6 : D.edge d ≠ (c, j + 3) := fun e => d2 (by rw [← e, D.edge_edge])
    rw [side, side]; simp [d3, d4, d5, d6]
  · rw [D.edge_edge]
    by_cases h : D.edge (c, j + 3) = (c, j)
    · have h' : D.edge (c, j) = (c, j + 3) := by rw [← h, D.edge_edge]
      rw [if_pos h, side, side, h, h']; simp
    · have h' : D.edge (c, j) ≠ (c, j + 3) := fun e => h (by rw [← e, D.edge_edge])
      rw [if_neg h]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [side]; simp [D.edge_ne, h']
      · rw [side]; simp [D.edge_ne, h]
      · rw [side]; simp
      · rw [side, D.edge_edge]; simp
  · change (!D.isOver (x, (if x = c then 2 * j + 3 else 0) - 1)) = _
    by_cases hx : x = c
    · subst hx
      rw [if_pos rfl, D.isOver_eq, k8]; simp
    · rw [if_neg hx, show ((0 : ZMod 4) - 1) = 3 by decide, D.isOver_eq]; simp [hx]
  · -- the reflection of the darts and the exchange of the darts of `c`
    let μ : D.Dart → D.Dart := fun z => (z.1, (if z.1 = c then 2 * j + 3 else 0) - z.2)
    let κ : D.Dart → D.Dart := fun z => if z.1 = c then (c, 2 * j + 3 - z.2) else z
    have P1 : ∀ z, μ (D.flypeReflect (Finset.univ.erase c) z) = κ z := by
      rintro ⟨x, a⟩
      by_cases hx : x = c
      · subst hx; simp [μ, κ, flypeReflect]
      · simp [μ, κ, flypeReflect, hx]
    have P2 : ∀ z, D.flypeReflect (Finset.univ.erase c) (κ z) = μ z := by
      rintro ⟨x, a⟩
      by_cases hx : x = c
      · subst hx; simp [μ, κ, flypeReflect]
      · simp [μ, κ, flypeReflect, hx]
    have P3 : ∀ z, κ (κ z) = z := by
      rintro ⟨x, a⟩
      by_cases hx : x = c
      · subst hx; simp [κ]
      · simp [κ, hx]
    have hF := D.flypeEdge_entire c j
      (D.flypeSide c j (Finset.univ.erase c) (D.edge (c, j))) hb (κ d)
    change D.flypeEdge c j _ _ _ (κ (κ d)) = κ (D.edge (κ d)) at hF
    rw [P3] at hF
    change μ (D.edge (μ (D.flypeReflect (Finset.univ.erase c) d))) =
      D.flypeReflect (Finset.univ.erase c) (D.flypeEdge c j _ _ _ d)
    rw [P1, hF, P2]

/-- If the first tangle has no crossing, the flype turns the whole diagram over: the flype of a
diagram `D` along the curve through `c` round all other crossings is a code of `D` seen from the
other side of the sphere.  If `D` is in several pieces, the other pieces lie in the second tangle
and are turned over with it. -/
theorem isFlype_turnOverBy (D : PD) (c : D.Crossing) (j : ZMod 4) :
    D.IsFlype (D.turnOverBy fun x => if x = c then 2 * j + 3 else 0) :=
  (D.isFlypeVia_entire c j).isFlype

/-- Every diagram with a crossing has an entire flype: the diagram seen from the other side of
the sphere is a flype of it.  It has the same number of components and the same Kauffman
bracket. -/
theorem isFlype_turnOver {D : PD} (hn : 0 < D.numCrossings) :
    D.IsFlype D.turnOver ∧ D.turnOver.numComponentsB = D.numComponentsB ∧
      LinkPoly.kauffmanBracket D.turnOver = LinkPoly.kauffmanBracket D :=
  ⟨(D.isFlype_turnOverBy ⟨0, hn⟩ 0).iso (D.iso_turnOverBy _).symm, D.turnOver_numComponents,
    LinkPoly.kauffmanBracket_turnOver D⟩

/-- The flype of `sixThree` along the flyping circle round all crossings but the crossing `0`,
whose first tangle has no crossing, is `sixThreeTurned`. -/
theorem isFlypeVia_sixThree_entire :
    sixThree.IsFlypeVia sixThreeTurned (Equiv.refl _) 0 0 (5, 1) (1, 0) {1, 2, 3, 4, 5} := by
  decide

/-- The diagram `sixThreeTurned` is the diagram `sixThree` seen from the other side of the sphere,
up to the names of the darts of the crossing `0`. -/
theorem iso_sixThreeTurned : sixThreeTurned.Iso sixThree.turnOver :=
  ⟨rfl, Equiv.refl _, fun c => if c = 0 then 1 else 0, by decide, by decide⟩

/-- The entire flype of the example turns the whole diagram over. -/
theorem isFlype_sixThree_entire : sixThree.IsFlype sixThreeTurned :=
  isFlypeVia_sixThree_entire.isFlype

/-- An entire flype of the closed braid diagram `eightSeventeen` of the knot `8_17`: the flype
along the flyping circle round all crossings but the crossing `0` is `eightSeventeenTurned`. -/
theorem isFlypeVia_eightSeventeen_entire :
    eightSeventeen.IsFlypeVia eightSeventeenTurned (Equiv.refl _) 0 0 (7, 3) (5, 2)
      {1, 2, 3, 4, 5, 6, 7} := by
  decide

/-- The entire flype of the diagram of `8_17` gives the diagram seen from the other side of the
sphere, up to the names of the darts of the crossing `0`. -/
theorem isFlype_eightSeventeen_entire : eightSeventeen.IsFlype eightSeventeenTurned ∧
    eightSeventeenTurned.Iso eightSeventeen.turnOver :=
  ⟨isFlypeVia_eightSeventeen_entire.isFlype, rfl, Equiv.refl _, fun c => if c = 0 then 1 else 0,
    by decide, by decide⟩

/-! ### Flype-related diagrams -/

/-- Two diagrams are flype-related exactly when a sequence of flypes, inverses of flypes and
relabellings joins them: the two clauses of `Diagram.PD.FlypeRelated` that ask both codes to be
diagrams on the sphere hold for every code. -/
theorem flypeRelated_iff_eqvGen {D D' : PD} :
    D.FlypeRelated D' ↔ Relation.EqvGen (fun D D' => D.IsFlype D' ∨ D.Iso D') D D' :=
  ⟨fun h => h.2.2, fun h => ⟨D.planar.out, D'.planar.out, h⟩⟩

/-- Every diagram is flype-related to itself, whether it is connected, in several pieces or
without any component. -/
theorem flypeRelated_refl (D : PD) : D.FlypeRelated D :=
  ⟨D.planar.out, D.planar.out, Relation.EqvGen.refl _⟩

/-- The diagram without components and the diagrams made of circles are flype-related to
themselves, though none of them is a flype of itself. -/
theorem flypeRelated_empty_self : Example.empty.FlypeRelated Example.empty ∧
    ¬ Example.empty.IsFlype Example.empty ∧
    ∀ k, (Example.unlink k).FlypeRelated (Example.unlink k) ∧
      ¬ (Example.unlink k).IsFlype (Example.unlink k) :=
  ⟨flypeRelated_refl _, not_isFlype_of_numCrossings_eq_zero rfl _,
    fun _ => ⟨flypeRelated_refl _, not_isFlype_of_numCrossings_eq_zero rfl _⟩⟩

/-- A diagram in two pieces is flype-related to itself: the diagram `twoCurls`. -/
theorem flypeRelated_twoCurls_self : twoCurls.FlypeRelated twoCurls :=
  flypeRelated_refl _

/-- Being flype-related is symmetric. -/
theorem FlypeRelated.symm {D D' : PD} (h : D.FlypeRelated D') : D'.FlypeRelated D :=
  ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

/-- Being flype-related is transitive. -/
theorem FlypeRelated.trans {D D' D'' : PD} (h : D.FlypeRelated D') (h' : D'.FlypeRelated D'') :
    D.FlypeRelated D'' :=
  ⟨h.1, h'.2.1, Relation.EqvGen.trans _ _ _ h.2.2 h'.2.2⟩

/-- Being flype-related is an equivalence relation on diagrams. -/
theorem flypeRelated_equivalence : Equivalence FlypeRelated :=
  ⟨flypeRelated_refl, FlypeRelated.symm, FlypeRelated.trans⟩

/-- A flype of a diagram is flype-related to it. -/
theorem IsFlype.flypeRelated {D D' : PD} (h : D.IsFlype D') : D.FlypeRelated D' :=
  ⟨h.1, h.2.1, Relation.EqvGen.rel _ _ (Or.inl h)⟩

/-- A relabelling of a diagram is flype-related to it. -/
theorem Iso.flypeRelated {D D' : PD} (h : D.Iso D') : D.FlypeRelated D' :=
  ⟨D.planar.out, D'.planar.out, Relation.EqvGen.rel _ _ (Or.inr h)⟩

/-- A quantity kept by flypes and by relabellings takes the same value on two diagrams joined by
a sequence of flypes, inverses of flypes and relabellings. -/
theorem eq_of_eqvGen_isFlype_or_iso {α : Sort*} (f : PD → α)
    (hf : ∀ D D', D.IsFlype D' → f D = f D') (hi : ∀ D D', D.Iso D' → f D = f D') {D D' : PD}
    (h : Relation.EqvGen (fun D D' => D.IsFlype D' ∨ D.Iso D') D D') : f D = f D' := by
  induction h with
  | rel D D' h => exact h.elim (hf D D') (hi D D')
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- The two diagrams of the example are flype-related. -/
theorem flypeRelated_sixThree : sixThree.FlypeRelated sixThreeFlyped :=
  isFlype_sixThree.flypeRelated

/-- A sequence of two flypes: the diagrams `threeKinks` and `threeKinksTwice` are flype-related,
by the flype from `threeKinks` to `threeKinksFlyped` followed by the flype from `threeKinksFlyped`
to `threeKinksTwice`, though the second is neither a flype nor a relabelling of the first
(`Diagram.PD.not_isFlype_threeKinks_threeKinksTwice`,
`Diagram.FlypeExample.not_iso_threeKinks_threeKinksTwice`). -/
theorem flypeRelated_threeKinks_threeKinksTwice : threeKinks.FlypeRelated threeKinksTwice :=
  isFlype_threeKinks_and_not_iso.1.flypeRelated.trans
    isFlype_threeKinksFlyped_threeKinksTwice.flypeRelated

/-- A diagram and the same diagram seen from the other side of the sphere are flype-related: by
an entire flype followed by a relabelling if there is a crossing, by a relabelling if there is
none. -/
theorem flypeRelated_turnOver (D : PD) : D.FlypeRelated D.turnOver := by
  rcases Nat.eq_zero_or_pos D.numCrossings with hn | hn
  · have hi : D.Iso D.turnOver :=
      ⟨rfl, Equiv.refl _, fun _ => 0, fun c => absurd c.pos (by omega),
        fun c => absurd c.pos (by omega)⟩
    exact hi.flypeRelated
  · exact (isFlype_turnOver hn).1.flypeRelated

/-- A relabelling is not a flype, but relabelled diagrams are flype-related: the diagram `curl`
and the same diagram with the darts of its crossing renumbered by a quarter turn. -/
theorem iso_curl_curlRotated : curl.Iso curlRotated :=
  ⟨rfl, Equiv.refl _, fun _ => 1, by decide, by decide⟩

/-- The diagram `curl` and its renumbering `curlRotated` are flype-related. -/
theorem flypeRelated_curl_curlRotated : curl.FlypeRelated curlRotated :=
  iso_curl_curlRotated.flypeRelated

/-- Flype-related diagrams have the same number of crossings. -/
theorem FlypeRelated.numCrossings_eq {D D' : PD} (h : D.FlypeRelated D') :
    D.numCrossings = D'.numCrossings :=
  eq_of_eqvGen_isFlype_or_iso (fun D => D.numCrossings) (fun _ _ h => h.numCrossings_eq.symm)
    (fun _ _ h => h.numCrossings_eq) h.2.2

/-- Flype-related diagrams have the same number of components: they draw links with equally many
components. -/
theorem FlypeRelated.numComponents_eq {D D' : PD} (h : D.FlypeRelated D') :
    D.numComponentsB = D'.numComponentsB :=
  eq_of_eqvGen_isFlype_or_iso (fun D => D.numComponentsB) (fun _ _ h => h.numComponents_eq.symm)
    (fun _ _ h => h.numComponents_eq) h.2.2

/-- A diagram that is flype-related to a connected diagram is connected. -/
theorem FlypeRelated.isConnected_iff {D D' : PD} (h : D.FlypeRelated D') :
    D.IsConnected ↔ D'.IsConnected :=
  Eq.to_iff (eq_of_eqvGen_isFlype_or_iso (fun D => D.IsConnected)
    (fun _ _ h => propext h.isConnected_iff) (fun _ _ h => propext h.isConnected_iff) h.2.2)

/-- Flype-related diagrams need not have equally many components without crossings:
`twoKinksCircle`, two kinks with a circle apart from them, is flype-related to `twoCurls`. -/
theorem flypeRelated_twoKinksCircle_twoCurls : twoKinksCircle.FlypeRelated twoCurls ∧
    twoKinksCircle.loops ≠ twoCurls.loops :=
  ⟨isFlype_twoKinksCircle_twoCurls.1.flypeRelated, by decide⟩

/-- The standard diagram of the Hopf link is connected and the diagram `twoCurls` is in two
pieces, so the two are not flype-related, although both are alternating diagrams on the sphere
with two crossings, two components and no component without crossings. -/
theorem not_flypeRelated_hopf_twoCurls : ¬ Example.hopf.FlypeRelated twoCurls := fun h =>
  absurd h.isConnected_iff (by decide)

/-- The diagrams made of circles are flype-related exactly when they have the same number of
circles; in particular the empty diagram is flype-related to none of the others. -/
theorem flypeRelated_unlink_iff {k l : ℕ} :
    (Example.unlink k).FlypeRelated (Example.unlink l) ↔ k = l :=
  ⟨fun h => Nat.add_left_cancel h.numComponents_eq, fun h => h ▸ flypeRelated_refl _⟩

/-- A flype in one piece of a diagram in two pieces gives a flype-related diagram: `threeKinksHopf`
is flype-related to `threeKinksFlypedHopf`, and the two codes of the flyped diagram to each
other.  The diagram `twoCurls` is not flype-related to the empty diagram. -/
theorem flypeRelated_threeKinksHopf : threeKinksHopf.FlypeRelated threeKinksFlypedHopf ∧
    threeKinksFlypedHopf.FlypeRelated threeKinksFlypedHopfTurned ∧
    ¬ twoCurls.FlypeRelated Example.empty :=
  ⟨isFlype_threeKinksHopf.1.flypeRelated,
    iso_threeKinksFlypedHopf_turned.flypeRelated,
    fun h => absurd h.numCrossings_eq (by decide)⟩

/-- The trefoil diagram and the figure-eight diagram are not flype-related. -/
theorem not_flypeRelated_trefoil_figureEight :
    ¬ Example.trefoilLeft.FlypeRelated Example.figureEight := fun h =>
  absurd h.numCrossings_eq (by decide)

/-- **Flype-related diagrams have the same writhes.**  For every orientation of one of two
flype-related diagrams there is an orientation of the other with the same writhe: flypes keep the
writhe in both directions, and so do relabellings. -/
theorem FlypeRelated.exists_writhe_eq {D D' : PD} (h : D.FlypeRelated D') (o : D.Orientation) :
    ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o := by
  have key := eq_of_eqvGen_isFlype_or_iso (fun D => {w : ℤ | ∃ o : D.Orientation, D.writhe o = w})
    (fun D D' hf => Set.ext fun w =>
      ⟨fun ⟨o, ho⟩ => (hf.exists_writhe_eq o).imp fun _ ho' => ho'.trans ho,
        fun ⟨o', ho'⟩ => (hf.exists_writhe_eq_symm o').imp fun _ ho => ho.trans ho'⟩)
    (fun D D' hi => by
      obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 hi
      exact Set.ext fun w =>
        ⟨fun ⟨o, ho⟩ => ⟨hv.mapOrientation o, (hv.writhe_mapOrientation o).trans ho⟩,
          fun ⟨o', ho'⟩ =>
            ⟨hv.symm.mapOrientation o', (hv.symm.writhe_mapOrientation o').trans ho'⟩⟩)
    h.2.2
  have ho : D.writhe o ∈ {w : ℤ | ∃ o : D.Orientation, D.writhe o = w} := ⟨o, rfl⟩
  rw [key] at ho
  exact ho

/-- The diagrams of the left-handed and of the right-handed trefoil are not flype-related, though
both lie on the sphere and have three crossings and no further component: every orientation of
the first has writhe `-3`, every orientation of the second has writhe `3`. -/
theorem not_flypeRelated_trefoilLeft_trefoilRight :
    ¬ Example.trefoilLeft.FlypeRelated Example.trefoilRight := fun h => by
  obtain ⟨o', ho'⟩ := h.exists_writhe_eq
    ⟨fun d => decide (d.2 = 2 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩
  rw [LinkPoly.KauffmanBracketSanity.writhe_trefoilRight,
    LinkPoly.KauffmanBracketSanity.writhe_trefoilLeft] at ho'
  exact absurd ho' (by decide)

/-- A flype does not change all crossings: the diagram of the right-handed trefoil, the mirror
image of the diagram of the left-handed one, is not a flype of it. -/
theorem not_isFlype_trefoilLeft_trefoilRight :
    ¬ Example.trefoilLeft.IsFlype Example.trefoilRight := fun h =>
  not_flypeRelated_trefoilLeft_trefoilRight h.flypeRelated

/-! ### A diagram whose flype is alternating is alternating -/

/-- **A connected diagram with an alternating flype is alternating.** -/
theorem IsFlype.isAlternating_symm {D D' : PD} (h : D.IsFlype D')
    (hD : D.IsConnected ∨ D.IsReduced) (ha : D'.IsAlternating) : D.IsAlternating := by
  obtain ⟨D₁, e, c, j, y₁, y₂, S, h, hi⟩ := (isFlype_iff_exists_isFlypeVia hD).1 h
  exact h.isAlternating_symm (hi.symm.isAlternating ha)

/-- A flype of a connected diagram is alternating exactly when the diagram is. -/
theorem IsFlype.isAlternating_iff {D D' : PD} (h : D.IsFlype D')
    (hD : D.IsConnected ∨ D.IsReduced) : D.IsAlternating ↔ D'.IsAlternating :=
  ⟨h.isAlternating hD, h.isAlternating_symm hD⟩

/-- **Connected flype-related diagrams are alternating together**: flypes keep alternation in both
directions, and so do relabellings. -/
theorem FlypeRelated.isAlternating_iff {D D' : PD} (h : D.FlypeRelated D') (hD : D.IsConnected) :
    D.IsAlternating ↔ D'.IsAlternating := by
  have key := eq_of_eqvGen_isFlype_or_iso (fun D => D.IsConnected ∧ D.IsAlternating)
    (fun _ _ hf => propext ⟨fun h => ⟨hf.isConnected_iff.1 h.1, hf.isAlternating (Or.inl h.1) h.2⟩,
      fun h => ⟨hf.isConnected_iff.2 h.1,
        hf.isAlternating_symm (Or.inl (hf.isConnected_iff.2 h.1)) h.2⟩⟩)
    (fun _ _ hi => propext ⟨fun h => ⟨hi.isConnected_iff.1 h.1, hi.isAlternating h.2⟩,
      fun h => ⟨hi.isConnected_iff.2 h.1, hi.symm.isAlternating h.2⟩⟩) h.2.2
  exact ⟨fun ha => (key.mp ⟨hD, ha⟩).2,
    fun ha => (key.mpr ⟨h.isConnected_iff.1 hD, ha⟩).2⟩

/-- The crossings of the turned tangle must be changed: the flyped diagram of the example with
the crossings `0` and `1` changed back, which is not alternating, is not flype-related to the
alternating diagram `sixThree`. -/
theorem not_flypeRelated_sixThree_crossingChange :
    ¬ sixThree.FlypeRelated ((sixThreeFlyped.crossingChange 0).crossingChange (1 : Fin 6)) :=
  fun h => not_isAlternating_sixThreeFlyped_crossingChange
    ((h.isAlternating_iff (by decide)).1 isAlternating_sixThree.1)

end PD

end Diagram
