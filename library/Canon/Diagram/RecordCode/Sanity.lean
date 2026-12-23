import Canon.Diagram.RecordCode
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Code.Sanity
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Complexity.PolyTime.Orbits
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Topology.Knot.Polynomial.Jones.Complexity

/-!
# Tests for the record words of oriented link diagrams

* Words of the standard diagrams of `Canon/Diagram/Witnesses/Standard.lean`: the empty diagram,
  loops, the unknot with one crossing, the Hopf link, the trefoils, the figure-eight knot and
  the Whitehead link.
* The records are those of a planar-diagram code: the labels are `1, …, 2 n`, each at exactly two
  places, the two ends of an edge, at one of which the edge leaves and at the other of which it
  enters; a record begins where the under strand enters; its sign is `+1` exactly when the over
  strand leaves along its second edge.  Together: the word is the string encoding of a code that
  the oriented diagram realises (`exists_labelling_recordCode_eq`).
* What the word holds: two oriented diagrams with one word differ by a renumbering of the four
  ends at each crossing, and in the directions of the components without crossings
  (`isoCarrying_of_recordCode_eq`).  The word, the marks of the first end of each crossing and
  these directions determine the oriented diagram (`sigma_eq_of_recordCode_eq`): so the word is
  an injective code of the oriented diagrams whose crossings are numbered from the end at which
  the under strand enters (`recordCode_injective`), and followed by these marks and directions
  it is an injective code of all oriented diagrams (`recordCode_append_injective`); with the
  marks of the first ends alone it determines the word `Diagram.PD.code` of the diagram without
  directions (`code_eq_of_recordCode_eq`).
* The numbering of the ends: renaming the ends at the crossings by rotations
  (`Diagram.BasicTest.turn`) does not change the word (`recordCode_turn`), and every oriented
  diagram has the word of one whose crossings are numbered from the end at which the under strand
  enters (`exists_recordCode_eq`).
* The planar-diagram codes of the library: the record word is the word of a code `(X, f)` in the
  form `Khovanov.PDCode` (`recordCode_eq_natListCode_sanityPDCode`); it tells apart the same
  oriented diagrams as the string encoding `Khovanov.PDCode.encoding` of that code
  (`recordCode_eq_iff_encode_sanityPDCode_eq`); a reader that cuts the word at its commas gives
  the code back (`sanityDecode_recordCode`); the codes of the standard diagrams are valid.
* Length: `2 (5 n + f + 1) ≤ |recordCode D o| ≤ (5 n + 1) (log₂ (2 n) + 2) + 2 f` for `n`
  crossings and `f` components without crossings; the number of crossings plus the number of
  components is at most the length, which is at most a polynomial in it.
* Polynomial time: one program computes the code `(X, f)` from the word
  (`exists_polyTime_decode_recordCode`), another writes one symbol for each free circle, and a
  third the factor `2 ^ f` that the free circles put into the values of link polynomials
  (`exists_polyTime_loops`, `exists_polyTime_two_pow_loops`).
* Words that write no diagram.
-/

namespace Diagram

namespace PD

open Computability Complexity Example

/-! ### Computed words -/

/-- The empty diagram is written `0,`. -/
theorem recordCode_unlink_zero :
    (unlink 0).recordCode (unlinkOrientation 0 ![]) = [Γ'.bit false, Γ'.comma] := by decide

/-- Two loops are written `0,0,0,`: no crossing, then one numeral for each loop. -/
theorem recordCode_unlink_two :
    (unlink 2).recordCode (unlinkOrientation 2 ![true, false]) = natListCode [0, 0, 0] := by
  decide

/-- The unknot with one positive crossing has the record `(2, 2, 1, 1; +1)`: the under strand
enters along the edge `2`, along which the over strand has left, and leaves along the edge `1`,
along which the over strand then enters. -/
theorem recordCode_kink : kink.recordCode kinkOrientation = natListCode [1, 2, 2, 1, 1, 1] := by
  decide

/-- The unknot with one negative crossing has the record `(2, 1, 1, 2; -1)`: the over strand
leaves along the fourth edge. -/
theorem recordCode_kinkNeg :
    kinkNeg.recordCode kinkNegOrientation = natListCode [1, 2, 1, 1, 2, 0] := by decide

/-- The Hopf link with linking number `+1`: the two records `(4, 2, 1, 3; +1)` and
`(2, 4, 3, 1; +1)` on the four edges `1`, `2`, `3`, `4`. -/
theorem recordCode_hopf :
    hopf.recordCode hopfOrientation = natListCode [2, 4, 2, 1, 3, 1, 2, 4, 3, 1, 1] := by decide

/-- Reversing one component of the Hopf link changes the signs and the records. -/
theorem recordCode_hopfNeg :
    hopf.recordCode hopfOrientationNeg = natListCode [2, 4, 3, 1, 2, 0, 2, 1, 3, 4, 0] := by
  decide

/-- The left-handed trefoil: three negative crossings, six edges. -/
theorem recordCode_trefoilLeft :
    trefoilLeft.recordCode trefoilLeftOrientation =
      natListCode [3, 4, 3, 1, 2, 0, 6, 5, 3, 4, 0, 2, 1, 5, 6, 0] := by decide

/-- The right-handed trefoil: three positive crossings. -/
theorem recordCode_trefoilRight :
    trefoilRight.recordCode trefoilRightOrientation =
      natListCode [3, 4, 2, 1, 3, 1, 6, 4, 3, 5, 1, 2, 6, 5, 1, 1] := by decide

/-- The right-handed trefoil in the usual planar-diagram code `X1524 X3146 X5362` of the trefoil,
all crossings positive: its word is the word of these three records with the edges `1, …, 6` of
that code renamed `4, 1, 6, 3, 2, 5`. -/
theorem recordCode_trefoilRight_eq :
    trefoilRight.recordCode trefoilRightOrientation =
      natListCode (3 :: [(1, 5, 2, 4), (3, 1, 4, 6), (5, 3, 6, 2)].flatMap
        fun x : ℕ × ℕ × ℕ × ℕ =>
          [[4, 1, 6, 3, 2, 5].getD (x.1 - 1) 0, [4, 1, 6, 3, 2, 5].getD (x.2.1 - 1) 0,
            [4, 1, 6, 3, 2, 5].getD (x.2.2.1 - 1) 0, [4, 1, 6, 3, 2, 5].getD (x.2.2.2 - 1) 0,
            1]) := by
  decide

/-- Reversing the orientation of a knot keeps the signs and changes the word. -/
theorem recordCode_trefoilLeftRev :
    trefoilLeft.recordCode trefoilLeftOrientationRev =
      natListCode [3, 6, 5, 1, 2, 0, 2, 1, 3, 4, 0, 4, 3, 5, 6, 0] := by decide

/-- Reversing the orientation of the right-handed trefoil keeps the signs and changes the word. -/
theorem recordCode_trefoilRightRev :
    trefoilRight.recordCode trefoilRightOrientationRev =
      natListCode [3, 6, 2, 1, 5, 1, 2, 4, 3, 1, 1, 4, 6, 5, 3, 1] := by decide

/-- A diagram of the unknot with two crossings, the first positive and the second negative. -/
theorem recordCode_twoCrossingUnknot :
    twoCrossingUnknot.recordCode twoCrossingUnknotOrientation =
      natListCode [2, 3, 2, 1, 1, 1, 4, 2, 3, 4, 0] := by decide

/-- The figure-eight knot, the first diagram of Burton's Figure 1: four crossings, two positive
and two negative, and eight edges. -/
theorem recordCode_figureEight :
    figureEight.recordCode figureEightOrientation =
      natListCode [4, 6, 2, 1, 3, 1, 8, 4, 3, 1, 1, 4, 7, 5, 6, 0, 2, 5, 7, 8, 0] := by
  decide

/-- An orientation of the Whitehead link diagram, of writhe `-1` as in the source
(`writhe_sanityWhiteheadOrientation`). -/
def sanityWhiteheadOrientation : whitehead.Orientation :=
  ⟨fun d => if d.1.val < 3 then decide (d.2 = 2 ∨ d.2 = 3) else decide (d.2 = 1 ∨ d.2 = 2),
    by decide, by decide, fun i => i.elim0⟩

/-- The writhe of the oriented Whitehead link diagram is `-1`. -/
theorem writhe_sanityWhiteheadOrientation : whitehead.writhe sanityWhiteheadOrientation = -1 := by
  decide

/-- The Whitehead link, the second diagram of Burton's Figure 1, with the orientation
`sanityWhiteheadOrientation`: two components, five crossings,
three negative and two positive, and ten edges. -/
theorem recordCode_whitehead :
    whitehead.recordCode sanityWhiteheadOrientation =
      natListCode [5, 6, 5, 1, 2, 0, 8, 1, 3, 4, 0, 10, 3, 5, 6, 0, 2, 8, 7, 9, 1,
        4, 10, 9, 7, 1] := by
  decide

/-- The word of the trefoil diagram has `49` symbols. -/
theorem length_recordCode_trefoilLeft :
    (trefoilLeft.recordCode trefoilLeftOrientation).length = 49 := by decide

/-- The word does not hold the direction of a component without crossings. -/
theorem recordCode_unlink_one_eq :
    (unlink 1).recordCode (unlinkOrientation 1 ![true]) =
      (unlink 1).recordCode (unlinkOrientation 1 ![false]) := by decide

/-- The diagram of the unknot with one positive crossing, directed the other way: the under
strand enters at the dart `2`. -/
def sanityKinkOrientationRev : kink.Orientation :=
  ⟨outOf fun _ => 3, by decide, by decide, fun i => i.elim0⟩

/-- The word does not hold the place from which the ends of a crossing are numbered: the kink and
the kink directed the other way, which is the same diagram numbered from the opposite end, have
one word. -/
theorem recordCode_kink_rev :
    kink.recordCode sanityKinkOrientationRev = kink.recordCode kinkOrientation := by decide

/-- The unknot with one positive crossing together with two components without crossings. -/
def sanityKinkLoops : PD := { kink with loops := 2 }

/-- An orientation of it: the strands at the crossing as in `kinkOrientation`, the two components
without crossings in opposite directions. -/
def sanityKinkLoopsOrientation : sanityKinkLoops.Orientation :=
  ⟨outOf fun _ => 1, by decide, by decide, ![true, false]⟩

/-- A diagram with a crossing and two components without crossings is written `1,2,2,1,1,1,0,0,`:
the number of crossings, the record of the crossing, and after the records one `0` for each of
the two components without crossings. -/
theorem recordCode_kinkLoops :
    sanityKinkLoops.recordCode sanityKinkLoopsOrientation =
      natListCode [1, 2, 2, 1, 1, 1, 0, 0] := by decide

/-- The diagram of the unknot with one negative crossing, directed the other way: the strands
leave the crossing at the darts `3` and `0`. -/
def sanityKinkNegOrientationRev : kinkNeg.Orientation :=
  ⟨outOf fun _ => 3, by decide, by decide, fun i => i.elim0⟩

/-- The negative kink directed the other way has the record `(2, 1, 1, 2; -1)` again: the under
strand now enters at the opposite dart, the sign of the crossing stays `-1`, and the over strand
still leaves along the fourth edge of the record. -/
theorem recordCode_kinkNeg_rev :
    kinkNeg.recordCode sanityKinkNegOrientationRev = natListCode [1, 2, 1, 1, 2, 0] := by decide

/-- The Hopf link diagram together with one component without crossings. -/
def sanityHopfLoop : PD := { hopf with loops := 1 }

/-- An orientation of it: the strands at the two crossings as in `hopfOrientation`. -/
def sanityHopfLoopOrientation : sanityHopfLoop.Orientation :=
  ⟨outOf fun c => if c.1 = 0 then 1 else 3, by decide, by decide, ![false]⟩

/-- The Hopf link with a third component without crossings is written `2,4,2,1,3,1,2,4,3,1,1,0,`:
the two records of `recordCode_hopf`, each with its own sign, and one `0` after them. -/
theorem recordCode_hopfLoop :
    sanityHopfLoop.recordCode sanityHopfLoopOrientation =
      natListCode [2, 4, 2, 1, 3, 1, 2, 4, 3, 1, 1, 0] := by decide

/-! ### The records -/

variable (D : PD) (o : D.Orientation)

/-- The record of a crossing begins at a dart of that crossing. -/
theorem underIn_fst (c : D.Crossing) : (D.underIn o c).1 = c := by
  unfold underIn
  split_ifs <;> rfl

/-- The record of a crossing begins on the under strand. -/
theorem isOver_underIn (c : D.Crossing) : D.isOver (D.underIn o c) = false := by
  have key : ∀ b : Bool, ((decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b) = !b) ∧
      ((decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == b) = !b) ∧
      ((decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == b) = b) := by decide
  have h0 : D.isOver (c, 0) = !D.oddOver c := (D.isOver_eq c 0).trans (key _).1
  have h1 : D.isOver (c, 1) = D.oddOver c := rfl
  have h2 : D.isOver (c, 2) = !D.oddOver c := (D.isOver_eq c 2).trans (key _).2.1
  have h3 : D.isOver (c, 3) = D.oddOver c := (D.isOver_eq c 3).trans (key _).2.2
  unfold underIn
  cases h : D.oddOver c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
    simp_all

/-- The record of a crossing begins where the under strand enters. -/
theorem out_underIn (c : D.Crossing) : o.out (D.underIn o c) = false := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  unfold underIn
  cases h : D.oddOver c <;> split_ifs with h' <;> simp_all

/-- The third edge of a record is the one along which the under strand leaves. -/
theorem out_opp_underIn (c : D.Crossing) : o.out (D.opp (D.underIn o c)) = true := by
  rw [o.out_opp, out_underIn]
  rfl

/-- An edge leaves a crossing at its leaving end. -/
theorem out_leavingEnd (d : D.Dart) : o.out (D.leavingEnd o d) = true := by
  unfold leavingEnd
  cases h : o.out d
  · simp [o.out_edge, h]
  · simpa using h

/-- The two ends of an edge have the same leaving end. -/
theorem leavingEnd_edge (d : D.Dart) : D.leavingEnd o (D.edge d) = D.leavingEnd o d := by
  unfold leavingEnd
  cases h : o.out d <;> simp [o.out_edge, h, D.edge_edge]

/-- The two ends of an edge carry the same label. -/
theorem edgeLabel_edge (d : D.Dart) : D.edgeLabel o (D.edge d) = D.edgeLabel o d := by
  unfold edgeLabel
  rw [leavingEnd_edge]

/-- At a crossing, a strand leaves at one end only: two darts of one crossing that lie both on
the over strand or both on the under strand, and at which the strands leave, are equal. -/
theorem eq_of_out_of_isOver {d d' : D.Dart} (hc : d.1 = d'.1) (hov : D.isOver d = D.isOver d')
    (hd : o.out d = true) (hd' : o.out d' = true) : d = d' := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := hc
  rw [D.isOver_eq, D.isOver_eq] at hov
  have key : ∀ (b : Bool) (i j : ZMod 4),
      (decide (i = 1 ∨ i = 3) == b) = (decide (j = 1 ∨ j = 3) == b) → j = i ∨ j = i + 2 := by
    decide
  rcases key _ i j hov with rfl | rfl
  · rfl
  · have h := o.out_opp (c, i)
    rw [hd] at h
    exact absurd (hd'.symm.trans h) (by decide)

/-- Two darts with the same label lie on edges with the same leaving end. -/
theorem leavingEnd_eq_of_edgeLabel_eq {d d' : D.Dart}
    (h : D.edgeLabel o d' = D.edgeLabel o d) : D.leavingEnd o d' = D.leavingEnd o d := by
  unfold edgeLabel at h
  refine eq_of_out_of_isOver D o ?_ ?_ (out_leavingEnd D o d') (out_leavingEnd D o d)
  · apply Fin.ext
    split_ifs at h <;> omega
  · cases h1 : D.isOver (D.leavingEnd o d') <;> cases h2 : D.isOver (D.leavingEnd o d) <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega

/-- Condition (i) of a planar-diagram code, first half: each label stands at exactly two places,
the two ends of one edge. -/
theorem edgeLabel_eq_iff (d d' : D.Dart) :
    D.edgeLabel o d' = D.edgeLabel o d ↔ d' = d ∨ d' = D.edge d := by
  constructor
  · intro h
    have h' := leavingEnd_eq_of_edgeLabel_eq D o h
    unfold leavingEnd at h'
    cases hd : o.out d <;> cases hd' : o.out d' <;>
      simp only [hd, hd', Bool.false_eq_true, ↓reduceIte] at h'
    · left
      rw [← D.edge_edge d', h', D.edge_edge]
    · exact Or.inr h'
    · right
      rw [← h', D.edge_edge]
    · exact Or.inl h'
  · rintro (rfl | rfl)
    · rfl
    · exact edgeLabel_edge D o d

/-- Condition (i), second half: the labels of a diagram with `n` crossings are among
`1, …, 2 n`. -/
theorem edgeLabel_mem_Icc (d : D.Dart) :
    D.edgeLabel o d ∈ Finset.Icc 1 (2 * D.numCrossings) := by
  have h := (D.leavingEnd o d).1.isLt
  simp only [Finset.mem_Icc, edgeLabel]
  split_ifs <;> omega

/-- Condition (ii) of a planar-diagram code: of the two places of a label, the edge leaves a
crossing at one and enters a crossing at the other. -/
theorem out_ne_of_edgeLabel_eq {d d' : D.Dart} (h : D.edgeLabel o d' = D.edgeLabel o d)
    (hne : d' ≠ d) : o.out d' = !o.out d := by
  rcases (edgeLabel_eq_iff D o d d').1 h with rfl | rfl
  · exact absurd rfl hne
  · exact o.out_edge d

/-- The third label of the record of the crossing number `c` is `2 c + 1`: the edge along which
the under strand leaves this crossing. -/
theorem edgeLabel_opp_underIn (c : D.Crossing) :
    D.edgeLabel o (D.opp (D.underIn o c)) = 2 * c.val + 1 := by
  have h1 : D.leavingEnd o (D.opp (D.underIn o c)) = D.opp (D.underIn o c) := by
    simp [leavingEnd, out_opp_underIn]
  have h2 : D.isOver (D.opp (D.underIn o c)) = false := by
    have h := isOver_underIn D o c
    have h3 := D.isOver_rot (D.underIn o c).1 (D.underIn o c).2
    have h4 := D.isOver_rot (D.underIn o c).1 ((D.underIn o c).2 + 1)
    rw [add_assoc, show (1 : ZMod 4) + 1 = 2 from rfl] at h4
    show D.isOver ((D.underIn o c).1, (D.underIn o c).2 + 2) = false
    rw [h4, h3, Bool.not_not]
    exact h
  rw [edgeLabel, h1, h2]
  show 2 * (D.underIn o c).1.val + 1 = 2 * c.val + 1
  rw [underIn_fst]

/-- Condition (iii) of a planar-diagram code: the sign of a crossing is `+1` exactly when the over
strand leaves along the second edge of the record, so that it has entered along the fourth. -/
theorem sign_eq_one_iff_out_rot_underIn (c : D.Crossing) :
    D.sign o c = 1 ↔ o.out (D.rot (D.underIn o c)) = true := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have e1 : ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧ ((2 : ZMod 4) + 1 = 3) ∧
      ((3 : ZMod 4) + 1 = 0) := by decide
  unfold sign underIn rot
  cases hb : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp_all

/-- The label `2 c + 2` of the edge along which the over strand leaves the crossing number `c`
is the second label of its record if the sign is `+1`, and the fourth if it is `-1`. -/
theorem edgeLabel_rot_underIn (c : D.Crossing) :
    (if D.sign o c = 1 then D.edgeLabel o (D.rot (D.underIn o c))
      else D.edgeLabel o (D.rot (D.opp (D.underIn o c)))) = 2 * c.val + 2 := by
  have hu := isOver_underIn D o c
  have hc := underIn_fst D o c
  have h1 : D.isOver (D.rot (D.underIn o c)) = true := by
    have h := D.isOver_rot (D.underIn o c).1 (D.underIn o c).2
    rw [show D.isOver ((D.underIn o c).1, (D.underIn o c).2) = false from hu] at h
    exact h
  have h2 : D.isOver (D.rot (D.opp (D.underIn o c))) = true := by
    have h := D.isOver_rot (D.underIn o c).1 ((D.underIn o c).2 + 1)
    have h' := D.isOver_rot (D.underIn o c).1 ((D.underIn o c).2 + 1 + 1)
    rw [h, show D.isOver ((D.underIn o c).1, (D.underIn o c).2 + 1) = true from h1] at h'
    show D.isOver ((D.underIn o c).1, (D.underIn o c).2 + 2 + 1) = true
    rw [show (D.underIn o c).2 + 2 + 1 = (D.underIn o c).2 + 1 + 1 + 1 by ring]
    simpa using h'
  split_ifs with hs
  · have ho := (sign_eq_one_iff_out_rot_underIn D o c).1 hs
    rw [edgeLabel, show D.leavingEnd o (D.rot (D.underIn o c)) = D.rot (D.underIn o c) by
      simp [leavingEnd, ho], h1]
    show 2 * (D.underIn o c).1.val + 2 = 2 * c.val + 2
    rw [hc]
  · have ho : o.out (D.rot (D.underIn o c)) = false := by
      rw [← Bool.not_eq_true]
      exact fun h => hs ((sign_eq_one_iff_out_rot_underIn D o c).2 h)
    have ho' : o.out (D.rot (D.opp (D.underIn o c))) = true := by
      have h := o.out_opp (D.rot (D.underIn o c))
      rw [ho] at h
      have e : D.opp (D.rot (D.underIn o c)) = D.rot (D.opp (D.underIn o c)) := by
        show ((D.underIn o c).1, (D.underIn o c).2 + 1 + 2) =
          ((D.underIn o c).1, (D.underIn o c).2 + 2 + 1)
        rw [add_right_comm]
      rw [e] at h
      exact h
    rw [edgeLabel, show D.leavingEnd o (D.rot (D.opp (D.underIn o c))) =
      D.rot (D.opp (D.underIn o c)) by simp [leavingEnd, ho'], h2]
    show 2 * (D.underIn o c).1.val + 2 = 2 * c.val + 2
    rw [hc]

/-- The record of the crossing number `c` holds the two labels of the edges that leave it:
`2 c + 1` at its third place, where the under strand leaves, and `2 c + 2` at its second place
if the sign is `+1` and at its fourth if the sign is `-1`, where the over strand leaves. -/
theorem recordList_getElem (c : D.Crossing) :
    (D.recordList o c)[2]? = some (2 * c.val + 1) ∧
      (D.recordList o c)[if D.sign o c = 1 then 1 else 3]? = some (2 * c.val + 2) := by
  have h1 := edgeLabel_opp_underIn D o c
  have h2 := edgeLabel_rot_underIn D o c
  refine ⟨by simp [recordList, h1], ?_⟩
  split_ifs with hs
  · rw [if_pos hs] at h2
    simp [recordList, h2]
  · rw [if_neg hs] at h2
    simp [recordList, h2]

/-- Condition (i) of a planar-diagram code, last part: each of the numbers `1, …, 2 n` is the
label of an edge. -/
theorem exists_edgeLabel_eq {a : ℕ} (ha : a ∈ Finset.Icc 1 (2 * D.numCrossings)) :
    ∃ d, D.edgeLabel o d = a := by
  rw [Finset.mem_Icc] at ha
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hc : k - 1 < D.numCrossings := by omega
    have h := edgeLabel_rot_underIn D o ⟨k - 1, hc⟩
    split_ifs at h
    · exact ⟨_, h.trans (by show 2 * (k - 1) + 2 = a; omega)⟩
    · exact ⟨_, h.trans (by show 2 * (k - 1) + 2 = a; omega)⟩
  · have hc : k < D.numCrossings := by omega
    exact ⟨_, (edgeLabel_opp_underIn D o ⟨k, hc⟩).trans (by show 2 * k + 1 = a; omega)⟩

/-- The sign of a crossing is `+1` or `-1`, so the last numeral of a record, which is `1` for the
sign `+1`, is `0` exactly for the sign `-1`. -/
theorem sign_eq_neg_one_iff_ne_one (c : D.Crossing) : D.sign o c = -1 ↔ ¬ D.sign o c = 1 := by
  unfold sign
  split_ifs <;> simp

/-- A crossing is numbered from the end at which the under strand enters exactly when its dart
`0` lies on the under strand and the strand enters there. -/
theorem underIn_eq_zero_iff (c : D.Crossing) :
    D.underIn o c = (c, 0) ↔ D.isOver (c, 0) = false ∧ o.out (c, 0) = false := by
  constructor
  · intro h
    have h1 := isOver_underIn D o c
    have h2 := out_underIn D o c
    rw [h] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : D.oddOver c = true := by
      have h := D.isOver_rot c 0
      rw [zero_add, h1] at h
      exact h
    simp [underIn, h3, h2]

/-- The word is the string encoding of a planar-diagram code that the oriented diagram realises:
there are an end `u c` of each crossing `c` and labels `lab` of the darts such that the under
strand enters `c` at `u c`; the labels are exactly the numbers `1, …, 2 n`, and two darts have
one label exactly when they are the two ends of one edge; and the word lists `n`, then for each
crossing the labels at `u c` and at the next three ends counterclockwise, followed by `1` or `0`
as the over strand leaves along the second of these edges or along the fourth, then one `0` for
each component without crossings. -/
theorem exists_labelling_recordCode_eq :
    ∃ (u : D.Crossing → D.Dart) (lab : D.Dart → ℕ),
      (∀ c, (u c).1 = c ∧ D.isOver (u c) = false ∧ o.out (u c) = false) ∧
      (∀ a, a ∈ Finset.Icc 1 (2 * D.numCrossings) ↔ ∃ d, lab d = a) ∧
      (∀ d d', lab d' = lab d ↔ d' = d ∨ d' = D.edge d) ∧
      D.recordCode o = natListCode (D.numCrossings ::
        ((List.finRange D.numCrossings).flatMap (fun c =>
          [lab (u c), lab (D.rot (u c)), lab (D.opp (u c)), lab (D.rot (D.opp (u c))),
            if o.out (D.rot (u c)) = true then 1 else 0]) ++ List.replicate D.loops 0)) := by
  refine ⟨D.underIn o, D.edgeLabel o,
    fun c => ⟨underIn_fst D o c, isOver_underIn D o c, out_underIn D o c⟩,
    fun a => ⟨exists_edgeLabel_eq D o, ?_⟩, fun d d' => edgeLabel_eq_iff D o d d', ?_⟩
  · rintro ⟨d, rfl⟩
    exact edgeLabel_mem_Icc D o d
  · unfold recordCode recordList
    simp only [sign_eq_one_iff_out_rot_underIn]

/-! ### What the word holds -/

/-- Two lists of blocks of one length that agree as lists agree block by block. -/
private theorem flatMap_inj_of_length {α β : Type*} {k : ℕ} {f g : α → List β}
    (hf : ∀ a, (f a).length = k) (hg : ∀ a, (g a).length = k) :
    ∀ {l : List α}, l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hf, hg])
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact flatMap_inj_of_length hf hg h2 b hb

/-- Two oriented diagrams on the same crossings with the same records differ by a renumbering of
the four ends at each crossing: the turn `r c` that takes the end at which the under strand enters
the crossing `c` of the first to that end of the second carries edges to edges, over strands to
over strands and directions to directions. -/
private theorem renumbering_aux (edge' : D.Dart → D.Dart)
    (e1' : ∀ d, edge' (edge' d) = d) (e2' : ∀ d, edge' d ≠ d) (ov' : D.Dart → Bool)
    (hr' : ∀ c i, ov' (c, i + 1) = !ov' (c, i)) (l' : ℕ) [Fact (IsPlanarPairing edge')] :
    let D₂ : PD := ⟨D.numCrossings, edge', e1', e2', ov', hr', l'⟩
    ∀ o' : D₂.Orientation, (∀ c, D.recordList o c = D₂.recordList o' c) →
      ∃ r : D.Crossing → ZMod 4,
        (∀ c i, edge' (c, i + r c) =
          ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1)) ∧
        (∀ c i, ov' (c, i + r c) = D.isOver (c, i)) ∧
        ∀ c i, o'.out (c, i + r c) = o.out (c, i) := by
  intro D₂ o' hrec
  let r : D.Crossing → ZMod 4 := fun c => (D₂.underIn o' c).2 - (D.underIn o c).2
  have frame : ∀ c, ∃ s s' : ZMod 4, D.underIn o c = (c, s) ∧ D₂.underIn o' c = (c, s') ∧
      ∀ i, i + r c = s' + (i - s) := by
    intro c
    refine ⟨(D.underIn o c).2, (D₂.underIn o' c).2, Prod.ext (underIn_fst D o c) rfl,
      Prod.ext (underIn_fst D₂ o' c) rfl, fun i => ?_⟩
    show i + ((D₂.underIn o' c).2 - (D.underIn o c).2) = _
    ring
  have key : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 2 + 1 := by decide
  -- the labels
  have hlab : ∀ c i, D₂.edgeLabel o' (c, i + r c) = D.edgeLabel o (c, i) := by
    intro c i
    obtain ⟨s, s', hs, hs', hi⟩ := frame c
    have h := hrec c
    simp only [recordList, List.cons.injEq] at h
    rw [hs, hs'] at h
    rw [hi i]
    obtain ⟨k, rfl⟩ : ∃ k, i = s + k := ⟨i - s, by ring⟩
    rw [add_sub_cancel_left]
    rcases key k with rfl | rfl | rfl | rfl
    · rw [add_zero, add_zero]; exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.1.symm
    · rw [← add_assoc, ← add_assoc]; exact h.2.2.2.1.symm
  -- the over and under strands
  have hov : ∀ c i, D₂.isOver (c, i + r c) = D.isOver (c, i) := by
    intro c i
    obtain ⟨s, s', hs, hs', hi⟩ := frame c
    have h1 := isOver_underIn D o c
    have h2 := isOver_underIn D₂ o' c
    rw [hs] at h1
    rw [hs'] at h2
    have alt : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
        ∀ s k, f (s + k) = (f s != decide (k = 1 ∨ k = 3)) := by decide
    rw [hi i]
    have e1 := alt (fun j => D₂.isOver (c, j)) (D₂.isOver_rot c) s' (i - s)
    have e2 := alt (fun j => D.isOver (c, j)) (D.isOver_rot c) s (i - s)
    rw [add_sub_cancel] at e2
    exact e1.trans (by rw [h2, e2, h1])
  -- the directions
  have hout : ∀ c i, o'.out (c, i + r c) = o.out (c, i) := by
    intro c i
    obtain ⟨s, s', hs, hs', hi⟩ := frame c
    have h0 : o.out (c, s) = false := by have h := out_underIn D o c; rwa [hs] at h
    have h0' : o'.out (c, s') = false := by have h := out_underIn D₂ o' c; rwa [hs'] at h
    have h1 : o'.out (c, s' + 1) = o.out (c, s + 1) := by
      have h := hrec c
      simp only [recordList, List.cons.injEq] at h
      have h5 := h.2.2.2.2.1
      have e1 := sign_eq_one_iff_out_rot_underIn D o c
      have e2 := sign_eq_one_iff_out_rot_underIn D₂ o' c
      rw [hs] at e1
      rw [hs'] at e2
      have e3 : D.sign o c = 1 ↔ D₂.sign o' c = 1 := by
        by_cases hp : D.sign o c = 1 <;> by_cases hq : D₂.sign o' c = 1 <;> simp_all
      exact Bool.eq_iff_iff.2 (e2.symm.trans (e3.symm.trans e1))
    rw [hi i]
    obtain ⟨k, rfl⟩ : ∃ k, i = s + k := ⟨i - s, by ring⟩
    rw [add_sub_cancel_left]
    rcases key k with rfl | rfl | rfl | rfl
    · rw [add_zero, add_zero, h0, h0']
    · exact h1
    · exact (o'.out_opp (c, s')).trans (by rw [h0', ← h0]; exact (o.out_opp (c, s)).symm)
    · rw [← add_assoc, ← add_assoc, show s' + 2 + 1 = s' + 1 + 2 by ring,
        show s + 2 + 1 = s + 1 + 2 by ring]
      exact (o'.out_opp (c, s' + 1)).trans (by rw [h1]; exact (o.out_opp (c, s + 1)).symm)
  -- the edges
  have hedge_in : ∀ c i, o.out (c, i) = false →
      edge' (c, i + r c) = ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) := by
    intro c i hd
    have hd' : o'.out (c, i + r c) = false := (hout c i).trans hd
    have h := hlab c i
    have e1 : D.leavingEnd o (c, i) = D.edge (c, i) := by simp [leavingEnd, hd]
    have e2 : D₂.leavingEnd o' (c, i + r c) = edge' (c, i + r c) := by
      simp [leavingEnd, hd']; rfl
    have ho1 : o.out (D.edge (c, i)) = true := by rw [o.out_edge, hd]; rfl
    have ho2 : o'.out (edge' (c, i + r c)) = true := by
      have := o'.out_edge (c, i + r c)
      rw [hd'] at this
      exact this
    have ho3 : o'.out ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) = true :=
      (hout _ _).trans ho1
    have hv3 : D₂.isOver ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) =
        D.isOver (D.edge (c, i)) := hov _ _
    unfold edgeLabel at h
    rw [e1, e2] at h
    refine eq_of_out_of_isOver D₂ o' ?_ ?_ ho2 ho3
    · apply Fin.ext
      show ((edge' (c, i + r c)).1 : ℕ) = ((D.edge (c, i)).1 : ℕ)
      have h6 : ((edge' (c, i + r c)).1 : ℕ) =
        (Prod.fst (α := Fin D.numCrossings) (edge' (c, i + r c))).val := rfl
      split_ifs at h <;> omega
    · rw [hv3]
      cases h1 : D₂.isOver (edge' (c, i + r c)) <;> cases h2 : D.isOver (D.edge (c, i)) <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
  have hedge : ∀ c i,
      edge' (c, i + r c) = ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) := by
    intro c i
    cases hd : o.out (c, i)
    · exact hedge_in c i hd
    · have he : o.out (D.edge (c, i)) = false := by rw [o.out_edge, hd]; rfl
      have h1 := hedge_in (D.edge (c, i)).1 (D.edge (c, i)).2 he
      rw [show ((D.edge (c, i)).1, (D.edge (c, i)).2) = D.edge (c, i) from rfl, D.edge_edge] at h1
      have h2 := congrArg edge' h1
      rw [e1'] at h2
      exact h2.symm
  exact ⟨r, hedge, hov, hout⟩


/-- The word determines the oriented diagram up to the numbering of the four ends at each
crossing and the directions of the components without crossings: two oriented diagrams with one
word differ by a renumbering of the ends at each crossing, which carries edges to edges, over
strands to over strands and directions to directions. -/
theorem isoCarrying_of_recordCode_eq (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (h : D.recordCode o = D'.recordCode o') : IsoCarrying D D' o.out o'.out := by
  have h1 := natListCode_injective h
  obtain ⟨n', edge', e1', e2', ov', hr', l'⟩ := D'
  obtain ⟨hn, h2⟩ := List.cons.inj h1
  change D.numCrossings = n' at hn
  subst hn
  obtain ⟨hA, hB⟩ := List.append_inj h2 (by
    rw [List.length_flatMap, List.length_flatMap]
    simp [recordList])
  have hl : D.loops = l' := by simpa using congrArg List.length hB
  have hrec := flatMap_inj_of_length (k := 5) (fun _ => rfl) (fun _ => rfl) hA
  obtain ⟨r, hE, hV, hO⟩ := renumbering_aux D o edge' e1' e2' ov' hr' l' o'
    (fun c => hrec c (List.mem_finRange c))
  exact ⟨hl, Equiv.refl _, r, hE, hV, hO⟩

/-- The word, the marks of the first end of each crossing (whether it lies on the over strand,
and whether the strand leaves there) and the directions of the components without crossings
determine the oriented diagram: nothing else is lost. -/
theorem sigma_eq_of_recordCode_eq (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (h : D.recordCode o = D'.recordCode o')
    (hov : List.ofFn (fun c => D.isOver (c, 0)) = List.ofFn fun c => D'.isOver (c, 0))
    (hout : List.ofFn (fun c => o.out (c, 0)) = List.ofFn fun c => o'.out (c, 0))
    (hdir : List.ofFn o.loopDir = List.ofFn o'.loopDir) :
    (⟨D, o⟩ : Σ D : PD, D.Orientation) = ⟨D', o'⟩ := by
  have h1 := natListCode_injective h
  obtain ⟨n', edge', e1', e2', ov', hr', l'⟩ := D'
  obtain ⟨hn, h2⟩ := List.cons.inj h1
  change D.numCrossings = n' at hn
  subst hn
  obtain ⟨hA, hB⟩ := List.append_inj h2 (by
    rw [List.length_flatMap, List.length_flatMap]
    simp [recordList])
  have hl : D.loops = l' := by simpa using congrArg List.length hB
  subst hl
  have hrec := flatMap_inj_of_length (k := 5) (fun _ => rfl) (fun _ => rfl) hA
  obtain ⟨r, hE, hV, hO⟩ := renumbering_aux D o edge' e1' e2' ov' hr' D.loops o'
    (fun c => hrec c (List.mem_finRange c))
  have hov0 : ∀ c, D.isOver (c, 0) = ov' (c, 0) := fun c =>
    congrFun (List.ofFn_injective hov) c
  have hout0 : ∀ c, o.out (c, 0) = o'.out (c, 0) := fun c =>
    congrFun (List.ofFn_injective hout) c
  have hr0 : ∀ c, r c = 0 := by
    intro c
    have a1 := hV c 0
    have a2 := hO c 0
    rw [hov0 c] at a1
    rw [hout0 c] at a2
    have alt : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
        ∀ k, f (0 + k) = f 0 → k = 0 ∨ k = 2 := by decide
    rcases alt (fun j => ov' (c, j)) (hr' c) (r c) a1 with h0 | h2
    · exact h0
    · rw [h2] at a2
      have h3 := o'.out_opp (c, 0)
      have h4 : o'.out (c, 0 + 2) = !o'.out (c, 0) := h3
      rw [a2] at h4
      exact absurd h4 (by cases o'.out (c, 0) <;> decide)
  have hedge : D.edge = edge' := by
    funext ⟨c, i⟩
    have h3 := hE c i
    rw [hr0 c, hr0 (D.edge (c, i)).1, add_zero, add_zero] at h3
    exact h3.symm
  have hov' : D.isOver = ov' := by
    funext ⟨c, i⟩
    have h3 := hV c i
    rw [hr0 c, add_zero] at h3
    exact h3.symm
  have hout' : o.out = o'.out := by
    funext ⟨c, i⟩
    have h3 := hO c i
    rw [hr0 c, add_zero] at h3
    exact h3.symm
  have hdir' : o.loopDir = o'.loopDir := List.ofFn_injective hdir
  obtain ⟨n, edge, e1, e2, ov, hr, l⟩ := D
  obtain rfl : edge = edge' := hedge
  obtain rfl : ov = ov' := hov'
  obtain ⟨out, he, ho, dir⟩ := o
  obtain ⟨out', he', ho', dir'⟩ := o'
  obtain rfl : out = out' := hout'
  obtain rfl : dir = dir' := hdir'
  rfl

/-- The word is an injective code of the oriented diagrams that are given as planar-diagram
codes are: every crossing numbered from the end at which the under strand enters, and no
direction chosen on the components without crossings (all their bits `true`). -/
theorem recordCode_injective :
    Function.Injective fun x : {x : Σ D : PD, D.Orientation //
        (∀ c, x.1.isOver (c, 0) = false ∧ x.2.out (c, 0) = false) ∧ ∀ i, x.2.loopDir i = true} =>
      x.1.1.recordCode x.1.2 := by
  rintro ⟨⟨D, o⟩, hs, hd⟩ ⟨⟨D', o'⟩, hs', hd'⟩ h
  have h1 := natListCode_injective h
  have hn : D.numCrossings = D'.numCrossings := (List.cons.inj h1).1
  have hl : D.loops = D'.loops := by
    have h2 := congrArg List.length h1
    simp [List.length_flatMap, recordList, hn] at h2
    exact h2
  refine Subtype.ext (sigma_eq_of_recordCode_eq D D' o o' h ?_ ?_ ?_)
  · apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      exact (hs _).1.trans (hs' _).1.symm
  · apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      exact (hs _).2.trans (hs' _).2.symm
  · apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      exact (hd _).trans (hd' _).symm

/-- A word that ends with a separator and is followed by letters other than the separator is cut
in one way only. -/
private theorem append_inj_of_notMem {α : Type*} {a : α} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, a ∉ l₁ → a ∉ l₂ → l₁ ++ a :: r₁ = l₂ ++ a :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], b :: l₂, _, _, _, h2, h => absurd (List.cons.inj h).1 fun e => h2 (e ▸ List.mem_cons_self)
  | b :: l₁, [], _, _, h1, _, h => absurd (List.cons.inj h).1.symm fun e =>
      h1 (e ▸ List.mem_cons_self)
  | b :: l₁, c :: l₂, _, _, h1, h2, h => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    obtain ⟨e1, e2⟩ := append_inj_of_notMem (fun m => h1 (List.mem_cons_of_mem _ m))
      (fun m => h2 (List.mem_cons_of_mem _ m)) h'
    exact ⟨by rw [e1], e2⟩

/-- The word of a list of numbers that is not empty ends with a comma. -/
private theorem natListCode_eq_append_comma {l : List ℕ} (hl : l ≠ []) :
    ∃ w, natListCode l = w ++ [Γ'.comma] := by
  obtain ⟨l₀, x, rfl⟩ := (List.eq_nil_or_concat l).resolve_left hl
  exact ⟨natListCode l₀ ++ binaryNat x, by simp [natListCode]⟩

/-- A word of numerals followed by bits is cut in one way only. -/
private theorem append_bits_inj {l l' : List ℕ} {b b' : List Bool} (hl : l ≠ []) (hl' : l' ≠ [])
    (h : natListCode l ++ b.map Γ'.bit = natListCode l' ++ b'.map Γ'.bit) :
    natListCode l = natListCode l' ∧ b = b' := by
  obtain ⟨w, hw⟩ := natListCode_eq_append_comma hl
  obtain ⟨w', hw'⟩ := natListCode_eq_append_comma hl'
  have hb : ∀ l : List Bool, Γ'.comma ∉ (l.map Γ'.bit).reverse := by
    intro l hm
    obtain ⟨b, -, hb⟩ := List.mem_map.1 (List.mem_reverse.1 hm)
    cases hb
  rw [hw, hw'] at h ⊢
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at h'
  obtain ⟨e1, e2⟩ := append_inj_of_notMem (hb b) (hb b') h'
  exact ⟨by rw [List.reverse_injective e2],
    List.map_injective_iff.2 (fun _ _ hab => Γ'.bit.inj hab) (List.reverse_injective e1)⟩

/-- Followed by three rows of bits, the marks of the first end of each crossing (over or under;
leaving or entering) and the directions of the components without crossings, the word is an
injective code of all oriented diagrams. -/
theorem recordCode_append_injective :
    Function.Injective fun x : Σ D : PD, D.Orientation =>
      x.1.recordCode x.2 ++ ((List.ofFn fun c => x.1.isOver (c, 0)) ++
        (List.ofFn fun c => x.2.out (c, 0)) ++ List.ofFn x.2.loopDir).map Γ'.bit := by
  rintro ⟨D, o⟩ ⟨D', o'⟩ h
  obtain ⟨h1, e3⟩ := append_bits_inj (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h
  have h1' : D.recordCode o = D'.recordCode o' := h1
  have hn : D.numCrossings = D'.numCrossings := (List.cons.inj (natListCode_injective h1)).1
  obtain ⟨hAB, hC⟩ := List.append_inj e3 (by simp [hn])
  obtain ⟨hA, hB⟩ := List.append_inj hAB (by simp [hn])
  exact sigma_eq_of_recordCode_eq D D' o o' h1' hA hB hC

/-- The link with the word `Diagram.PD.code` of a diagram without directions: oriented diagrams
with one record word and the same marks at the first ends of their crossings, and with the same
directions of the components without crossings, have one word. -/
theorem code_eq_of_recordCode_eq (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (h : D.recordCode o = D'.recordCode o')
    (hA : (List.ofFn fun c => D.isOver (c, 0)) = (List.ofFn fun c => D'.isOver (c, 0)))
    (hB : (List.ofFn fun c => o.out (c, 0)) = (List.ofFn fun c => o'.out (c, 0)))
    (hC : List.ofFn o.loopDir = List.ofFn o'.loopDir) : D.code = D'.code := by
  cases sigma_eq_of_recordCode_eq D D' o o' h hA hB hC
  rfl

/-! ### The numbering of the ends -/

open BasicTest (turn turnOrientation sign_turn)

/-- The end at which the under strand enters a crossing is the only end of the under strand at
which the strand does not leave. -/
theorem eq_underIn {d : D.Dart} (hov : D.isOver d = false) (hd : o.out d = false) :
    d = D.underIn o d.1 := by
  have h := eq_of_out_of_isOver D o (d := D.opp d) (d' := D.opp (D.underIn o d.1))
    (by simp [PD.opp, underIn_fst])
    (by
      have h1 : ∀ x : D.Dart, D.isOver (D.opp x) = D.isOver x := fun x => by
        have e : x.2 + 2 = x.2 + 1 + 1 := by ring
        simp [PD.opp, e, D.isOver_rot]
      rw [h1, h1, hov, isOver_underIn])
    (by rw [o.out_opp, hd]; rfl) (out_opp_underIn D o d.1)
  have h2 := congrArg Prod.snd h
  simp only [PD.opp, add_left_inj] at h2
  exact Prod.ext (underIn_fst D o d.1).symm h2

/-- Renaming the ends at the crossings moves the end at which the under strand enters with
them. -/
theorem underIn_turn (r : D.Crossing → ZMod 4) (c : D.Crossing) :
    (turn D r).underIn (turnOrientation r o) c = (c, (D.underIn o c).2 + r c) := by
  have hu : (c, (D.underIn o c).2) = D.underIn o c := Prod.ext (underIn_fst D o c).symm rfl
  refine (eq_underIn (turn D r) (turnOrientation r o) (d := (c, (D.underIn o c).2 + r c))
    ?_ ?_).symm
  · show D.isOver (c, (D.underIn o c).2 + r c - r c) = false
    rw [add_sub_cancel_right, hu, isOver_underIn]
  · show o.out (c, (D.underIn o c).2 + r c - r c) = false
    rw [add_sub_cancel_right, hu, out_underIn]

/-- The labels of the edges do not depend on the names of the ends at the crossings. -/
theorem edgeLabel_turn (r : D.Crossing → ZMod 4) (c : D.Crossing) (i : ZMod 4) :
    (turn D r).edgeLabel (turnOrientation r o) (c, i + r c) = D.edgeLabel o (c, i) := by
  have hl : (turn D r).leavingEnd (turnOrientation r o) (c, i + r c) =
      ((D.leavingEnd o (c, i)).1, (D.leavingEnd o (c, i)).2 + r (D.leavingEnd o (c, i)).1) := by
    unfold leavingEnd
    show (if o.out (c, i + r c - r c) = true then ((c, i + r c) : D.Dart) else
      ((D.edge (c, i + r c - r c)).1,
        (D.edge (c, i + r c - r c)).2 + r (D.edge (c, i + r c - r c)).1)) = _
    rw [add_sub_cancel_right]
    split_ifs <;> rfl
  unfold edgeLabel
  rw [hl]
  show 2 * (D.leavingEnd o (c, i)).1.val + (if D.isOver ((D.leavingEnd o (c, i)).1,
    (D.leavingEnd o (c, i)).2 + r (D.leavingEnd o (c, i)).1 - r (D.leavingEnd o (c, i)).1) = true
      then 2 else 1) = _
  rw [add_sub_cancel_right]

/-- The word does not depend on the names of the ends at the crossings: a code and the code with
the ends at each crossing renamed by a rotation have one word. -/
theorem recordCode_turn (r : D.Crossing → ZMod 4) :
    (turn D r).recordCode (turnOrientation r o) = D.recordCode o := by
  have hrec : ∀ c : D.Crossing,
      (turn D r).recordList (turnOrientation r o) c = D.recordList o c := by
    intro c
    obtain ⟨u, hu⟩ : ∃ u, D.underIn o c = (c, u) :=
      ⟨(D.underIn o c).2, Prod.ext (underIn_fst D o c) rfl⟩
    have hu' : (turn D r).underIn (turnOrientation r o) c = (c, u + r c) := by
      rw [underIn_turn, hu]
    have h1 : (turn D r).edgeLabel (turnOrientation r o) (c, u + r c + 1) =
        D.edgeLabel o (c, u + 1) :=
      (congrArg (fun j => (turn D r).edgeLabel (turnOrientation r o) (c, j))
        (add_right_comm u (r c) 1)).trans (edgeLabel_turn D o r c (u + 1))
    have h2 : (turn D r).edgeLabel (turnOrientation r o) (c, u + r c + 2) =
        D.edgeLabel o (c, u + 2) :=
      (congrArg (fun j => (turn D r).edgeLabel (turnOrientation r o) (c, j))
        (add_right_comm u (r c) 2)).trans (edgeLabel_turn D o r c (u + 2))
    have h3 : (turn D r).edgeLabel (turnOrientation r o) (c, u + r c + 2 + 1) =
        D.edgeLabel o (c, u + 2 + 1) :=
      (congrArg (fun j => (turn D r).edgeLabel (turnOrientation r o) (c, j + 1))
        (add_right_comm u (r c) 2)).trans
        ((congrArg (fun j => (turn D r).edgeLabel (turnOrientation r o) (c, j))
          (add_right_comm (u + 2) (r c) 1)).trans (edgeLabel_turn D o r c (u + 2 + 1)))
    unfold recordList
    rw [hu', hu, sign_turn]
    show [(turn D r).edgeLabel (turnOrientation r o) (c, u + r c),
        (turn D r).edgeLabel (turnOrientation r o) (c, u + r c + 1),
        (turn D r).edgeLabel (turnOrientation r o) (c, u + r c + 2),
        (turn D r).edgeLabel (turnOrientation r o) (c, u + r c + 2 + 1),
        if D.sign o c = 1 then 1 else 0] =
      [D.edgeLabel o (c, u), D.edgeLabel o (c, u + 1), D.edgeLabel o (c, u + 2),
        D.edgeLabel o (c, u + 2 + 1), if D.sign o c = 1 then 1 else 0]
    rw [edgeLabel_turn D o r c u, h1, h2, h3]
  unfold recordCode
  show natListCode (D.numCrossings :: ((List.finRange D.numCrossings).flatMap
    ((turn D r).recordList (turnOrientation r o)) ++ List.replicate D.loops 0)) = _
  rw [funext hrec]
  rfl

/-- The word depends on the directions of the strands at the crossings only, not on those of the
components without crossings. -/
theorem recordCode_congr {o o' : D.Orientation} (h : o.out = o'.out) :
    D.recordCode o = D.recordCode o' := by
  obtain ⟨out, h1, h2, l⟩ := o
  obtain ⟨out', h1', h2', l'⟩ := o'
  obtain rfl : out = out' := h
  rfl

/-- No oriented diagram is left out by the diagrams whose crossings are numbered from the end at
which the under strand enters and whose components without crossings have the fixed direction:
renumbering the ends and redirecting these components carries every oriented diagram to one of
them, which has the same word. -/
theorem exists_recordCode_eq :
    ∃ x : {x : Σ D : PD, D.Orientation //
        (∀ c, x.1.isOver (c, 0) = false ∧ x.2.out (c, 0) = false) ∧ ∀ i, x.2.loopDir i = true},
      x.1.1.recordCode x.1.2 = D.recordCode o ∧ IsoCarrying D x.1.1 o.out x.1.2.out := by
  obtain ⟨r, hr⟩ : ∃ r : D.Crossing → ZMod 4, ∀ c, 0 - r c = (D.underIn o c).2 :=
    ⟨fun c => -(D.underIn o c).2, fun c => by rw [zero_sub, neg_neg]⟩
  have hu : ∀ c, (c, 0 - r c) = D.underIn o c := fun c =>
    Prod.ext (underIn_fst D o c).symm (hr c)
  have h1 : ∀ c : D.Crossing, (turn D r).isOver (c, 0) = false ∧
      (turnOrientation r o).out (c, 0) = false := fun c =>
    ⟨(congrArg D.isOver (hu c)).trans (isOver_underIn D o c),
      (congrArg o.out (hu c)).trans (out_underIn D o c)⟩
  refine ⟨⟨⟨turn D r, { turnOrientation r o with loopDir := fun _ => true }⟩, h1, fun _ => rfl⟩,
    (recordCode_congr (turn D r) rfl).trans (recordCode_turn D o r), rfl, Equiv.refl _, r,
    fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · show ((D.edge (c, i + r c - r c)).1,
      (D.edge (c, i + r c - r c)).2 + r (D.edge (c, i + r c - r c)).1) = _
    rw [add_sub_cancel_right]
    rfl
  · show D.isOver (c, i + r c - r c) = _
    rw [add_sub_cancel_right]
  · show o.out (c, i + r c - r c) = _
    rw [add_sub_cancel_right]

/-! ### The planar-diagram codes of the library -/

/-- The planar-diagram code `(X, f)`, in the form `Khovanov.PDCode` of the same library, that the
record word of an oriented diagram writes: the records of its crossings, with the signs `±1`, and
the number of its components without crossings. -/
def sanityPDCode : Khovanov.PDCode :=
  ⟨(List.finRange D.numCrossings).map fun c =>
      ((D.edgeLabel o (D.underIn o c), D.edgeLabel o (D.rot (D.underIn o c)),
        D.edgeLabel o (D.opp (D.underIn o c)), D.edgeLabel o (D.rot (D.opp (D.underIn o c)))),
        if D.sign o c = 1 then 1 else -1),
    D.loops⟩

/-- The record word is the word of this code: the number of its records, then the four labels and
the sign of each record, then one numeral for each free circle. -/
theorem recordCode_eq_natListCode_sanityPDCode :
    D.recordCode o = natListCode ((D.sanityPDCode o).crossings.length ::
      ((D.sanityPDCode o).crossings.flatMap (fun x =>
          [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, if x.2 = 1 then 1 else 0]) ++
        List.replicate (D.sanityPDCode o).freeCircles 0)) := by
  have hs : ∀ c, (if (if D.sign o c = 1 then (1 : SignType) else -1) = 1 then 1 else 0) =
      if D.sign o c = 1 then 1 else 0 := fun c => by
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd rfl h2
    · exact absurd h2 (by decide)
    · rfl
  unfold recordCode sanityPDCode
  simp only [List.flatMap_map, List.length_map, List.length_finRange, hs]
  rfl

/-- The record word and the string encoding `Khovanov.PDCode.encoding` of planar-diagram codes
tell the same oriented diagrams apart: two oriented diagrams have one record word exactly when
their codes have one word in that encoding. -/
theorem recordCode_eq_iff_encode_sanityPDCode_eq (D D' : PD) (o : D.Orientation)
    (o' : D'.Orientation) :
    D.recordCode o = D'.recordCode o' ↔
      Khovanov.PDCode.encoding.encode (D.sanityPDCode o) =
        Khovanov.PDCode.encoding.encode (D'.sanityPDCode o') := by
  rw [Khovanov.PDCode.encoding.encode_injective.eq_iff]
  constructor
  · intro h
    have h1 := natListCode_injective h
    obtain ⟨n', edge', e1', e2', ov', hr', l'⟩ := D'
    obtain ⟨hn, h2⟩ := List.cons.inj h1
    change D.numCrossings = n' at hn
    subst hn
    obtain ⟨hA, hB⟩ := List.append_inj h2 (by
      rw [List.length_flatMap, List.length_flatMap]
      simp [recordList])
    have hl : D.loops = l' := by simpa using congrArg List.length hB
    have hrec := flatMap_inj_of_length (k := 5) (fun _ => rfl) (fun _ => rfl) hA
    unfold sanityPDCode
    refine congrArg₂ Khovanov.PDCode.mk (List.map_congr_left fun c hc => ?_) hl
    have h5 := hrec c hc
    simp only [recordList, List.cons.injEq, and_true] at h5
    obtain ⟨h50, h51, h52, h53, h54⟩ := h5
    refine Prod.ext (Prod.ext h50 (Prod.ext h51 (Prod.ext h52 h53))) ?_
    show (if D.sign o c = 1 then (1 : SignType) else -1) = if _ = 1 then 1 else -1
    split_ifs at h54 ⊢ <;> rfl
  · intro h
    rw [recordCode_eq_natListCode_sanityPDCode, recordCode_eq_natListCode_sanityPDCode, h]

/-- The list of natural numbers that a word denotes: the word is cut at its commas, and each
piece before a comma is read as a binary numeral.  What follows the last comma is not read. -/
def sanityReadNats (w : List Γ') : List ℕ :=
  (w.splitOn Γ'.comma).dropLast.map numeralValue

/-- Reading the word of a list of natural numbers gives the list back. -/
theorem sanityReadNats_natListCode (l : List ℕ) : sanityReadNats (natListCode l) = l := by
  unfold sanityReadNats natListCode
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      List.splitOn_append_cons_self_of_not_mem (comma_notMem_binaryNat a),
      List.dropLast_cons_of_ne_nil (List.splitOn_ne_nil _ _), List.map_cons, ih,
      numeralValue_binaryNat]

/-- Reading `k` records from a list of numbers, five numbers for each record, the four labels and
then `1` or `0` for the sign `+1` or `-1`: the records and the numbers that are left. -/
def sanityReadRecords : ℕ → List ℕ → Option (List ((ℕ × ℕ × ℕ × ℕ) × SignType) × List ℕ)
  | 0, l => some ([], l)
  | k + 1, a :: b :: c :: d :: s :: l =>
    (sanityReadRecords k l).map fun x => (((a, b, c, d), if s = 1 then 1 else -1) :: x.1, x.2)
  | _ + 1, _ => none

/-- Reading the records that a list of numbers begins with gives them back, with what follows
them. -/
theorem sanityReadRecords_flatMap {α : Type*} (f : α → (ℕ × ℕ × ℕ × ℕ) × Bool) (rest : List ℕ) :
    ∀ l : List α, sanityReadRecords l.length
      (l.flatMap (fun a => [(f a).1.1, (f a).1.2.1, (f a).1.2.2.1, (f a).1.2.2.2,
        if (f a).2 then 1 else 0]) ++ rest) =
      some (l.map fun a => ((f a).1, if (f a).2 then 1 else -1), rest)
  | [] => rfl
  | a :: l => by
    have ih := sanityReadRecords_flatMap f rest l
    have hs : (if (if (f a).2 = true then 1 else 0) = 1 then (1 : SignType) else -1) =
        if (f a).2 = true then 1 else -1 := by
      cases (f a).2 <;> rfl
    simp only [List.flatMap_cons, List.length_cons, List.cons_append, List.nil_append,
      sanityReadRecords, ih, Option.map_some, List.map_cons, hs]

/-- A reader of words: the word is cut at its commas; the first numeral is the number `n` of
crossings, the next `5 n` numerals are the records, and the numerals that are left are counted,
one for each free circle.  A word with too few numerals is not read. -/
def sanityDecode (w : List Γ') : Option Khovanov.PDCode :=
  match sanityReadNats w with
  | [] => none
  | n :: l => (sanityReadRecords n l).map fun x => ⟨x.1, x.2.length⟩

/-- The word can be decoded: the reader gives back the code `(X, f)` that the word of an oriented
diagram writes. -/
theorem sanityDecode_recordCode : sanityDecode (D.recordCode o) = some (D.sanityPDCode o) := by
  have h := sanityReadRecords_flatMap (fun c : D.Crossing =>
    ((D.edgeLabel o (D.underIn o c), D.edgeLabel o (D.rot (D.underIn o c)),
      D.edgeLabel o (D.opp (D.underIn o c)), D.edgeLabel o (D.rot (D.opp (D.underIn o c)))),
      decide (D.sign o c = 1))) (List.replicate D.loops 0) (List.finRange D.numCrossings)
  simp only [List.length_finRange, decide_eq_true_eq] at h
  unfold sanityDecode recordCode
  rw [sanityReadNats_natListCode]
  show Option.map _ (sanityReadRecords D.numCrossings
    ((List.finRange D.numCrossings).flatMap (D.recordList o) ++ List.replicate D.loops 0)) = _
  unfold recordList
  rw [h]
  simp [sanityPDCode]

/-- Words that the reader does not read: the empty word, and a word that announces one crossing
and holds no record. -/
theorem sanityDecode_eq_none :
    (sanityDecode []).isNone = true ∧ (sanityDecode (natListCode [1])).isNone = true := by
  decide

/-- The codes that the record words of the Hopf link, the trefoil and the figure-eight knot write
are valid planar-diagram codes (`Khovanov.PDCode.IsValid`): every label at exactly two places,
directions and signs that agree, and Euler's formula. -/
theorem isValid_sanityPDCode :
    (hopf.sanityPDCode hopfOrientation).IsValid ∧
      (trefoilLeft.sanityPDCode trefoilLeftOrientation).IsValid ∧
      (figureEight.sanityPDCode figureEightOrientation).IsValid := by decide

/-- The code of the left-handed trefoil: three records with the sign `-1`, no free circle. -/
theorem sanityPDCode_trefoilLeft :
    trefoilLeft.sanityPDCode trefoilLeftOrientation =
      ⟨[((4, 3, 1, 2), -1), ((6, 5, 3, 4), -1), ((2, 1, 5, 6), -1)], 0⟩ := by rfl

/-! ### Length -/

/-- The word has one numeral for the number of crossings, five for each crossing and one for
each component without crossings. -/
theorem count_comma_recordCode :
    (D.recordCode o).count Γ'.comma = 5 * D.numCrossings + D.loops + 1 := by
  rw [recordCode, count_comma_natListCode]
  simp [List.length_flatMap, recordList]
  omega

/-- Every numeral takes at least two symbols, its comma included. -/
theorem le_length_recordCode :
    2 * (5 * D.numCrossings + D.loops + 1) ≤ (D.recordCode o).length := by
  have h : ∀ l : List ℕ, 2 * l.length ≤ (l.map fun n => Nat.log 2 n + 2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h1 := h (D.numCrossings :: ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
    List.replicate D.loops 0))
  rw [recordCode, length_natListCode]
  refine le_trans (le_of_eq ?_) h1
  simp [List.length_flatMap, recordList]
  omega

/-- Every number in a record of a diagram with `n` crossings is at most `2 n`. -/
theorem recordList_le (c : D.Crossing) : ∀ x ∈ D.recordList o c, x ≤ 2 * D.numCrossings := by
  intro x hx
  have hc : 0 < D.numCrossings := c.pos
  simp only [recordList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (Finset.mem_Icc.1 (edgeLabel_mem_Icc D o _)).2
  · exact (Finset.mem_Icc.1 (edgeLabel_mem_Icc D o _)).2
  · exact (Finset.mem_Icc.1 (edgeLabel_mem_Icc D o _)).2
  · exact (Finset.mem_Icc.1 (edgeLabel_mem_Icc D o _)).2
  · split_ifs <;> omega

/-- The word of an oriented diagram with `n` crossings and `f` components without crossings has
at most `(5 n + 1) (log₂ (2 n) + 2) + 2 f` symbols: `O(n log n)` when `f = 0`. -/
theorem length_recordCode_le :
    (D.recordCode o).length ≤
      (5 * D.numCrossings + 1) * (Nat.log 2 (2 * D.numCrossings) + 2) + 2 * D.loops := by
  have h : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) →
      (l.map fun n => Nat.log 2 n + 2).sum ≤ l.length * (Nat.log 2 B + 2) := by
    intro l B hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : Nat.log 2 a ≤ Nat.log 2 B := Nat.log_mono_right (hl a List.mem_cons_self)
      have := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      nlinarith
  have h0 : ((List.replicate D.loops 0).map fun n => Nat.log 2 n + 2).sum = 2 * D.loops := by
    simp [mul_comm]
  have hA : ∀ x ∈ D.numCrossings :: (List.finRange D.numCrossings).flatMap (D.recordList o),
      x ≤ 2 * D.numCrossings := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hx
      exact recordList_le D o c x hc
  have hlen : (D.numCrossings :: (List.finRange D.numCrossings).flatMap (D.recordList o)).length =
      5 * D.numCrossings + 1 := by
    simp [List.length_flatMap, recordList]
    omega
  have h1 := h _ _ hA
  rw [hlen] at h1
  rw [recordCode, length_natListCode, ← List.cons_append, List.map_append, List.sum_append, h0]
  omega

/-- The length of the word and the number of crossings plus the number of components bound each
other by polynomials: a machine is polynomial in one exactly when it is polynomial in the
other. -/
theorem exists_polynomial_length_recordCode_le :
    ∃ q : Polynomial ℕ, ∀ (D : PD) (o : D.Orientation),
      D.numCrossings + D.numComponentsB ≤ (D.recordCode o).length ∧
        (D.recordCode o).length ≤ q.eval (D.numCrossings + D.numComponentsB) := by
  refine ⟨10 * (Polynomial.X + 1) ^ 2, fun D o => ⟨?_, ?_⟩⟩
  · have h1 := le_length_recordCode D o
    have h2 := numComponents_le D
    omega
  · have h := length_recordCode_le D o
    have hlog : Nat.log 2 (2 * D.numCrossings) ≤ D.numCrossings := by
      rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
      · simp [h0]
      · have : Nat.log 2 (2 * D.numCrossings) = Nat.log 2 D.numCrossings + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
        have h2 : Nat.log 2 D.numCrossings < D.numCrossings := Nat.log_lt_self 2 (by omega)
        omega
    have h3 := loops_le_numComponents D
    have h4 : (D.recordCode o).length ≤ 10 * (D.numCrossings + D.loops + 1) ^ 2 := by nlinarith
    have h5 : 10 * (D.numCrossings + D.loops + 1) ^ 2 ≤
        10 * (D.numCrossings + D.numComponentsB + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    simpa using h4.trans h5

/-- The same for the injective code, the word followed by the three rows of bits: the bits add
one symbol each, two for each crossing and one for each component without crossings. -/
theorem exists_polynomial_length_recordCode_append_le :
    ∃ q : Polynomial ℕ, ∀ (D : PD) (o : D.Orientation),
      D.numCrossings + D.numComponentsB ≤
          (D.recordCode o ++ ((List.ofFn fun c => D.isOver (c, 0)) ++
            (List.ofFn fun c => o.out (c, 0)) ++ List.ofFn o.loopDir).map Γ'.bit).length ∧
        (D.recordCode o ++ ((List.ofFn fun c => D.isOver (c, 0)) ++
            (List.ofFn fun c => o.out (c, 0)) ++ List.ofFn o.loopDir).map Γ'.bit).length ≤
          q.eval (D.numCrossings + D.numComponentsB) := by
  obtain ⟨q, hq⟩ := exists_polynomial_length_recordCode_le
  refine ⟨q + 2 * Polynomial.X, fun D o => ?_⟩
  have h1 := hq D o
  have h2 := loops_le_numComponents D
  simp only [List.length_append, List.length_map, List.length_ofFn, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

/-! ### Polynomial time -/

section PolynomialTime

attribute [local instance] Complexity.instPCodeMachineLetter
attribute [local fun_prop] PolyTime.listGetD_nat

/-- The member at the place `5 i + k` of a list made of blocks of five, `i` counting the
blocks. -/
private theorem getD_flatMap_five {α : Type*} (f : α → List ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = 5) → ∀ (i k : ℕ) (hi : i < l.length), k < 5 →
      ∀ r : List ℕ, (l.flatMap f ++ r).getD (5 * i + k) 0 = (f l[i]).getD k 0
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | a :: l, hl, 0, k, _, hk, r => by
    rw [List.flatMap_cons, List.append_assoc, List.getD_append _ _ _ _ (by
      rw [hl a List.mem_cons_self]; omega), Nat.mul_zero, Nat.zero_add]
    rfl
  | a :: l, hl, i + 1, k, hi, hk, r => by
    rw [List.flatMap_cons, List.append_assoc, List.getD_append_right _ _ _ _ (by
      rw [hl a List.mem_cons_self]; omega), hl a List.mem_cons_self,
      show 5 * (i + 1) + k - 5 = 5 * i + k by omega]
    exact getD_flatMap_five f l (fun b hb => hl b (List.mem_cons_of_mem _ hb)) i k
      (Nat.lt_of_succ_lt_succ hi) hk r

/-- The word can be decoded in polynomial time: one program, given the word, returns the records,
each with its sign, and the number of free circles of the code `(X, f)` that the word writes. -/
theorem exists_polyTime_decode_recordCode :
    ∃ dec : List Γ' → List ((ℕ × ℕ × ℕ × ℕ) × Bool) × ℕ, PolyTime dec ∧
      ∀ (D : PD) (o : D.Orientation),
        (⟨(dec (D.recordCode o)).1.map fun x => (x.1, if x.2 then 1 else -1),
          (dec (D.recordCode o)).2⟩ : Khovanov.PDCode) = D.sanityPDCode o := by
  let read : List ℕ → List ((ℕ × ℕ × ℕ × ℕ) × Bool) × ℕ := fun l =>
    ((List.range (min (l.getD 0 0) l.length)).map fun c =>
        ((l.getD (1 + 5 * c) 0, l.getD (1 + 5 * c + 1) 0, l.getD (1 + 5 * c + 2) 0,
          l.getD (1 + 5 * c + 3) 0), decide (l.getD (1 + 5 * c + 4) 0 = 1)),
      l.length - 1 - 5 * min (l.getD 0 0) l.length)
  have hread : PolyTime read := by
    have hn : PolyTime fun l : List ℕ => List.replicate (min (l.getD 0 0) l.length) () :=
      PolyTime.unaryMin (n := fun l : List ℕ => l.getD 0 0) (b := fun l => l.length)
        (by fun_prop) (by fun_prop)
    have hr : PolyTime fun l : List ℕ => List.range (min (l.getD 0 0) l.length) :=
      PolyTime.listRange hn
    have hget : ∀ k, PolyTime fun x : List ℕ × ℕ => x.1.getD (1 + 5 * x.2 + k) 0 :=
      fun k => by fun_prop
    have hlab : PolyTime fun x : List ℕ × ℕ =>
        ((x.1.getD (1 + 5 * x.2) 0, x.1.getD (1 + 5 * x.2 + 1) 0, x.1.getD (1 + 5 * x.2 + 2) 0,
          x.1.getD (1 + 5 * x.2 + 3) 0), decide (x.1.getD (1 + 5 * x.2 + 4) 0 = 1)) := by
      refine PolyTime.prodMk (PolyTime.prodMk (hget 0)
        (PolyTime.prodMk (hget 1) (PolyTime.prodMk (hget 2) (hget 3)))) ?_
      fun_prop
    have hrest : PolyTime fun l : List ℕ => l.length - 1 - 5 * min (l.getD 0 0) l.length := by
      fun_prop
    exact (PolyTime.map (g := fun (l : List ℕ) (c : ℕ) =>
      ((l.getD (1 + 5 * c) 0, l.getD (1 + 5 * c + 1) 0, l.getD (1 + 5 * c + 2) 0,
        l.getD (1 + 5 * c + 3) 0), decide (l.getD (1 + 5 * c + 4) 0 = 1))) hlab hr).prodMk hrest
  refine ⟨fun w => read (readNatsBits w).1, hread.comp polyTime_readNatsBits.fst, fun D o => ?_⟩
  show (⟨(read _).1.map _, (read _).2⟩ : Khovanov.PDCode) = _
  rw [recordCode, readNatsBits_natListCode]
  have hlen : ((List.finRange D.numCrossings).flatMap (D.recordList o)).length =
      5 * D.numCrossings := by
    simp [List.length_flatMap, recordList, Nat.mul_comm]
  have hmin : min ((D.numCrossings :: ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
      List.replicate D.loops 0)).getD 0 0) (D.numCrossings ::
        ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
          List.replicate D.loops 0)).length = D.numCrossings :=
    min_eq_left (by simp [hlen]; omega)
  simp only [read, hmin]
  refine congrArg₂ Khovanov.PDCode.mk ?_ (by simp [hlen])
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  have e : ∀ k, k < 5 → (D.numCrossings :: ((List.finRange D.numCrossings).flatMap
      (D.recordList o) ++ List.replicate D.loops 0)).getD (1 + 5 * c.val + k) 0 =
        (D.recordList o c).getD k 0 := fun k hk => by
    rw [show 1 + 5 * c.val + k = (5 * c.val + k) + 1 by omega, List.getD_cons_succ,
      getD_flatMap_five (D.recordList o) (List.finRange D.numCrossings) (fun _ _ => rfl) c k
        (by simp) hk]
    simp
  have e0 := e 0 (by omega)
  rw [Nat.add_zero] at e0
  simp only [Function.comp_apply]
  rw [e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]
  simp only [recordList, List.getD_cons_zero, List.getD_cons_succ]
  by_cases hs : D.sign o c = 1 <;> simp [hs]

/-- The number `f` of free circles, which bounds the size of the values of link polynomials, is
polynomial in the length of the word: one program, given the word, writes `f` symbols in
polynomial time. -/
theorem exists_polyTime_loops :
    ∃ g : List Γ' → List Unit, PolyTime g ∧
      ∀ (D : PD) (o : D.Orientation), (g (D.recordCode o)).length = D.loops := by
  obtain ⟨dec, hdec, h⟩ := exists_polyTime_decode_recordCode
  refine ⟨fun w => List.replicate (min (dec w).2 w.length) (),
    PolyTime.unaryMin (n := fun w => (dec w).2) (b := fun w => w.length) hdec.snd (by fun_prop),
    fun D o => ?_⟩
  have h2 : (dec (D.recordCode o)).2 = D.loops := congrArg Khovanov.PDCode.freeCircles (h D o)
  have h3 := le_length_recordCode D o
  rw [List.length_replicate, h2, min_eq_left]
  omega

/-- A free circle multiplies the bracket by `-A ^ 2 - A⁻²`, which is `-2` at `A = 1`: the factor
`2 ^ f` that `f` free circles put into a value of the polynomial is computed from the word in
polynomial time. -/
theorem exists_polyTime_two_pow_loops :
    ∃ g : List Γ' → ℕ, PolyTime g ∧
      ∀ (D : PD) (o : D.Orientation), g (D.recordCode o) = 2 ^ D.loops := by
  obtain ⟨g, hg, h⟩ := exists_polyTime_loops
  refine ⟨fun w => 2 ^ (g w).length, polyTime_two_pow.comp hg, fun D o => ?_⟩
  show 2 ^ (g (D.recordCode o)).length = _
  rw [h]

end PolynomialTime

/-! ### Words that write no diagram -/

/-- The empty word writes no diagram. -/
theorem recordCode_ne_nil : D.recordCode o ≠ [] := fun h => by
  have := le_length_recordCode D o
  simp [h] at this

/-- The numeral `1` alone writes no diagram: one crossing needs five more numerals. -/
theorem recordCode_ne_one : D.recordCode o ≠ natListCode [1] := fun h => by
  obtain ⟨hn, h2⟩ := List.cons.inj (natListCode_injective h)
  have h3 := congrArg List.length h2
  simp [List.length_flatMap, recordList] at h3
  omega

end PD

end Diagram
