/-
Tests for markings of tangle diagrams.
-/
import Canon.KhovanovRozansky.Marking
import Canon.Lemmas.Tangle.ExampleCodes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Tests for marked tangle diagrams

Markings of the example codes of `Canon.Lemmas.Tangle.ExampleCodes`: the two strands that cross
twice have two segments between crossings, each of which must carry a mark, while the segments of
a single crossing all end at end points of the diagram and may stay without marks.  The last
example, `Marking.linkedCurlMarking`, is a marked diagram with three crossings and nine marks
which has what Khovanov and Rozansky say of their example of a marked diagram.
-/

namespace KhovanovRozansky

open TangleB.PD.Example

namespace Marking

variable {a b : ℕ}

/-- The segment of the two strands that cross twice on which a dart lies: `1` for the right
segment between the two crossings, `2` for the left one, and `0` for the four segments that end
at end points of the diagram. -/
def bigonSegment (d : bigon.Dart) : Fin 3 :=
  if d = Sum.inl (0, 1) ∨ d = Sum.inl (1, 0) then 1
  else if d = Sum.inl (0, 2) ∨ d = Sum.inl (1, 3) then 2 else 0

/-- Example. A marking of the two strands that cross twice: `k₁ + 1` marks on the right segment
between the two crossings, `k₂ + 1` marks on the left one, and none on the four segments that
end at end points of the diagram. -/
def bigonMarking (k₁ k₂ : ℕ) : Marking bigon where
  marks d := ![0, k₁ + 1, k₂ + 1] (bigonSegment d)
  marks_edge d := by
    have h : ∀ d : bigon.Dart, bigonSegment (bigon.edge d) = bigonSegment d := by decide
    rw [h]
  marks_pos x y hxy := by
    have h : ∀ x y : bigon.Crossing × ZMod 4, bigon.edge (Sum.inl x) = Sum.inl y →
        bigonSegment (Sum.inl x) ≠ 0 := by decide
    have hs := h x y hxy
    generalize bigonSegment (Sum.inl x) = s at hs ⊢
    fin_cases s
    · exact absurd rfl hs
    · exact Nat.succ_pos k₁
    · exact Nat.succ_pos k₂
  loopMarks i := i.elim0

/-- Example. The circles without crossings, the `l`-th one with `l` marks. -/
def circlesMarking (k : ℕ) : Marking (circles k) where
  marks _ := 0
  marks_edge _ := rfl
  marks_pos x := x.1.elim0
  loopMarks l := l

/-- The arcs of a diagram with three crossings `p₁`, `p₂`, `p₃`, numbered `0`, `1`, `2` here, and
two end points.  A strand runs from the bottom end point to the lower right end of `p₂`, from the
upper left end of `p₂` to the lower left end of `p₁`, and from the upper right end of `p₁` to the
top end point.  A closed curve runs from the lower left end of `p₂` to the lower right end of
`p₃`, from the upper left end of `p₃` to its lower left end, from the upper right end of `p₃` to
the upper left end of `p₁`, and from the lower right end of `p₁` to the upper right end of
`p₂`. -/
def linkedCurlEdge : (Fin 3 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1) → (Fin 3 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1)
  | Sum.inl (0, 0) => Sum.inl (1, 1)
  | Sum.inl (0, 1) => Sum.inr (Sum.inr 0)
  | Sum.inl (0, 2) => Sum.inl (2, 1)
  | Sum.inl (0, 3) => Sum.inl (1, 2)
  | Sum.inl (1, 0) => Sum.inr (Sum.inl 0)
  | Sum.inl (1, 1) => Sum.inl (0, 0)
  | Sum.inl (1, 2) => Sum.inl (0, 3)
  | Sum.inl (1, 3) => Sum.inl (2, 0)
  | Sum.inl (2, 0) => Sum.inl (1, 3)
  | Sum.inl (2, 1) => Sum.inl (0, 2)
  | Sum.inl (2, 2) => Sum.inl (2, 3)
  | Sum.inl (2, 3) => Sum.inl (2, 2)
  | Sum.inr (Sum.inl 0) => Sum.inl (1, 0)
  | Sum.inr (Sum.inr 0) => Sum.inl (0, 1)

/-- Example. The arcs `linkedCurlEdge` can be drawn in the strip: they are the arcs of a tangle
diagram. -/
theorem isPlanar_linkedCurlEdge : TangleB.PD.IsPlanar linkedCurlEdge := by
  decide +kernel

/-- Example. A diagram with three crossings `p₁`, `p₂`, `p₃` and two end points: a strand from
the bottom end point through `p₂` and `p₁` to the top end point, and a closed curve that crosses
the strand at `p₁` and at `p₂` and crosses itself at `p₃`, where it has a curl.  The function
`ov` tells which strand is in front at each crossing. -/
abbrev linkedCurl (ov : Fin 3 → Bool) : TangleB.PD 1 1 where
  numCrossings := 3
  edge := linkedCurlEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := ov
  loops := 0
  planar := isPlanar_linkedCurlEdge

/-- The directions of the strands of `linkedCurl` at its darts: the strand is directed from the
bottom end point to the top end point, and the closed curve from `p₂` to `p₃`, around its curl,
on to `p₁` and back to `p₂`. -/
def linkedCurlOut : (Fin 3 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1) → Bool
  | Sum.inl (0, 0) => true
  | Sum.inl (0, 1) => true
  | Sum.inl (0, 2) => false
  | Sum.inl (0, 3) => false
  | Sum.inl (1, 0) => false
  | Sum.inl (1, 1) => false
  | Sum.inl (1, 2) => true
  | Sum.inl (1, 3) => true
  | Sum.inl (2, 0) => false
  | Sum.inl (2, 1) => true
  | Sum.inl (2, 2) => true
  | Sum.inl (2, 3) => false
  | Sum.inr (Sum.inl 0) => true
  | Sum.inr (Sum.inr 0) => false

/-- Example. The diagram `linkedCurl` with its strand directed upwards and its closed curve
directed from `p₂` to `p₃`, around its curl, on to `p₁` and back to `p₂`. -/
def linkedCurlUp (ov : Fin 3 → Bool) : (linkedCurl ov).Orientation where
  out := linkedCurlOut
  out_edge := (by decide : ∀ d, linkedCurlOut (linkedCurlEdge d) = !linkedCurlOut d)
  out_opp := (by decide : ∀ x : Fin 3 × ZMod 4,
    linkedCurlOut (Sum.inl (x.1, x.2 + 2)) = !linkedCurlOut (Sum.inl x))
  loopDir := fun i => i.elim0

/-- The numbers of marks on the segments of `linkedCurl`: two on the segment from `p₂` to `p₃`,
none on the segment from `p₁` to the top end point, and one on each of the other five
segments. -/
def linkedCurlMarks : (Fin 3 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1) → ℕ
  | Sum.inl (0, 0) => 1
  | Sum.inl (0, 1) => 0
  | Sum.inl (0, 2) => 1
  | Sum.inl (0, 3) => 1
  | Sum.inl (1, 0) => 1
  | Sum.inl (1, 1) => 1
  | Sum.inl (1, 2) => 1
  | Sum.inl (1, 3) => 2
  | Sum.inl (2, 0) => 2
  | Sum.inl (2, 1) => 1
  | Sum.inl (2, 2) => 1
  | Sum.inl (2, 3) => 1
  | Sum.inr (Sum.inl 0) => 1
  | Sum.inr (Sum.inr 0) => 0

/-- Example. A marking of the diagram `linkedCurl` with seven marks besides the two end points:
two marks on the segment from `p₂` to `p₃`, none on the segment from `p₁` to the top end point,
and one on each of the other five segments. -/
def linkedCurlMarking (ov : Fin 3 → Bool) : Marking (linkedCurl ov) where
  marks := linkedCurlMarks
  marks_edge := (by decide : ∀ d, linkedCurlMarks (linkedCurlEdge d) = linkedCurlMarks d)
  marks_pos := (by decide : ∀ x y : Fin 3 × ZMod 4,
    linkedCurlEdge (Sum.inl x) = Sum.inl y → 0 < linkedCurlMarks (Sum.inl x))
  loopMarks i := i.elim0

/-- Example. The nine marks `x₁, …, x₉` of the marked diagram `linkedCurlMarking`, the mark
`x₁` at the index `0` and so on: `x₁` is the top end point and `x₂` the bottom end point; `x₃`
lies on the curl at `p₃`; `x₅` and `x₄` lie, in this order, on the segment from `p₂` to `p₃`;
`x₆` lies on the segment from `p₂` to `p₁`, `x₇` on the segment from `p₃` to `p₁`, `x₈` on the
segment from `p₁` to `p₂`, and `x₉` on the segment from the bottom end point to `p₂`. -/
def linkedCurlMark (ov : Fin 3 → Bool) :
    Fin 9 → (linkedCurlMarking ov).Mark (linkedCurlUp ov) :=
  ![(linkedCurlMarking ov).boundaryMark _ (Sum.inr 0),
    (linkedCurlMarking ov).boundaryMark _ (Sum.inl 0),
    (linkedCurlMarking ov).arcMark (linkedCurlUp ov) ⟨Sum.inl (2, 2), rfl⟩ ⟨0, Nat.one_pos⟩,
    (linkedCurlMarking ov).arcMark (linkedCurlUp ov) ⟨Sum.inl (1, 3), rfl⟩ ⟨1, Nat.one_lt_two⟩,
    (linkedCurlMarking ov).arcMark (linkedCurlUp ov) ⟨Sum.inl (1, 3), rfl⟩ ⟨0, Nat.two_pos⟩,
    (linkedCurlMarking ov).arcMark (linkedCurlUp ov) ⟨Sum.inl (1, 2), rfl⟩ ⟨0, Nat.one_pos⟩,
    (linkedCurlMarking ov).arcMark (linkedCurlUp ov) ⟨Sum.inl (2, 1), rfl⟩ ⟨0, Nat.one_pos⟩,
    (linkedCurlMarking ov).arcMark (linkedCurlUp ov) ⟨Sum.inl (0, 0), rfl⟩ ⟨0, Nat.one_pos⟩,
    (linkedCurlMarking ov).arcMark (linkedCurlUp ov) ⟨Sum.inr (Sum.inl 0), rfl⟩
      ⟨0, Nat.one_pos⟩]

/-- Value. The marks of `bigonMarking`: on the two segments between the crossings, seen from
either end, and on a segment that ends at an end point. -/
theorem bigonMarking_marks (k₁ k₂ : ℕ) :
    (bigonMarking k₁ k₂).marks (Sum.inl (0, 1)) = k₁ + 1 ∧
      (bigonMarking k₁ k₂).marks (Sum.inl (1, 0)) = k₁ + 1 ∧
      (bigonMarking k₁ k₂).marks (Sum.inl (1, 3)) = k₂ + 1 ∧
      (bigonMarking k₁ k₂).marks (Sum.inr (Sum.inl 0)) = 0 := by
  have e1 : bigonSegment (Sum.inl (0, 1)) = 1 := by decide
  have e2 : bigonSegment (Sum.inl (1, 0)) = 1 := by decide
  have e3 : bigonSegment (Sum.inl (1, 3)) = 2 := by decide
  have e4 : bigonSegment (Sum.inr (Sum.inl 0)) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ![0, k₁ + 1, k₂ + 1] (bigonSegment (Sum.inl (0, 1))) = k₁ + 1
    rw [e1]
    rfl
  · show ![0, k₁ + 1, k₂ + 1] (bigonSegment (Sum.inl (1, 0))) = k₁ + 1
    rw [e2]
    rfl
  · show ![0, k₁ + 1, k₂ + 1] (bigonSegment (Sum.inl (1, 3))) = k₂ + 1
    rw [e3]
    rfl
  · show ![0, k₁ + 1, k₂ + 1] (bigonSegment (Sum.inr (Sum.inl 0))) = 0
    rw [e4]
    rfl

/-- Property. Every segment between two crossings carries a mark, whichever end it is seen
from. -/
theorem one_le_marks_edge (D : TangleB.PD a b) (m : Marking D) (x y : D.Crossing × ZMod 4)
    (h : D.edge (Sum.inl x) = Sum.inl y) : 1 ≤ m.marks (Sum.inl y) := by
  have h1 := m.marks_pos x y h
  have h2 := m.marks_edge (Sum.inl x)
  rw [h] at h2
  omega

/-- Non-example. The two strands that cross twice have no marking without a mark on the right
segment between the two crossings. -/
theorem not_exists_marks_bigon_eq_zero :
    ¬ ∃ m : Marking bigon, m.marks (Sum.inl (0, 1)) = 0 := by
  rintro ⟨m, h⟩
  have h1 := m.marks_pos (0, 1) (1, 0) (by decide)
  omega

/-- Non-example. Nor is there one without a mark on the left segment between the crossings. -/
theorem not_exists_marks_bigon_left_eq_zero :
    ¬ ∃ m : Marking bigon, m.marks (Sum.inl (1, 3)) = 0 := by
  rintro ⟨m, h⟩
  have h1 := m.marks_pos (1, 3) (0, 2) (by decide)
  omega

/-- Property. The segments of a diagram with one crossing and four end points all end at end
points, so any numbers of marks, equal at the two ends of each segment, form a marking. -/
theorem exists_marking_crossing (ov : Bool) (f : (crossing ov).Dart → ℕ)
    (hf : ∀ d, f ((crossing ov).edge d) = f d) : ∃ m : Marking (crossing ov), m.marks = f :=
  ⟨⟨f, hf, fun x y h => by
    have hne : ∀ (ov : Bool) (x y : (crossing ov).Crossing × ZMod 4),
        (crossing ov).edge (Sum.inl x) ≠ Sum.inl y := by decide
    exact absurd h (hne ov x y), fun i => i.elim0⟩, rfl⟩

/-- Property. One more mark can be placed on any segment of a marked diagram, also on a segment
between two crossings, which carries a mark already. -/
theorem exists_marking_succ (D : TangleB.PD a b) (m : Marking D) (d : D.Dart) :
    ∃ m' : Marking D, m'.loopMarks = m.loopMarks ∧
      ∀ e, m'.marks e = if e = d ∨ e = D.edge d then m.marks e + 1 else m.marks e := by
  have hedge : ∀ e, (D.edge e = d ∨ D.edge e = D.edge d) ↔ (e = d ∨ e = D.edge d) := fun e => by
    have hinv : Function.Involutive D.edge := D.edge_edge
    rw [or_comm, hinv.injective.eq_iff, hinv.eq_iff, eq_comm (a := e) (b := D.edge d)]
  refine ⟨⟨fun e => if e = d ∨ e = D.edge d then m.marks e + 1 else m.marks e, fun e => ?_,
    fun x y h => ?_, m.loopMarks⟩, rfl, fun _ => rfl⟩
  · simp only [hedge, m.marks_edge]
  · split_ifs
    · exact Nat.succ_pos _
    · exact m.marks_pos x y h

/-- Value. The marking with the fewest marks puts one mark on each of the two segments between
the crossings of the two strands that cross twice, and none elsewhere. -/
theorem minimal_bigon_marks :
    (minimal bigon).marks (Sum.inl (0, 1)) = 1 ∧ (minimal bigon).marks (Sum.inl (0, 2)) = 1 ∧
      (minimal bigon).marks (Sum.inl (1, 0)) = 1 ∧ (minimal bigon).marks (Sum.inl (1, 3)) = 1 ∧
      (minimal bigon).marks (Sum.inl (0, 0)) = 0 ∧ (minimal bigon).marks (Sum.inl (1, 1)) = 0 ∧
      ∀ p, (minimal bigon).marks (Sum.inr p) = 0 := by
  decide

/-- Property. The marking with the fewest marks is below every marking. -/
theorem minimal_marks_le (D : TangleB.PD a b) (m : Marking D) (d : D.Dart) :
    (minimal D).marks d ≤ m.marks d := by
  show (if d.isLeft = true ∧ (D.edge d).isLeft = true then 1 else 0) ≤ m.marks d
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    cases d with
    | inr p => cases h1
    | inl x =>
      cases hy : D.edge (Sum.inl x) with
      | inr p => rw [hy] at h2; cases h2
      | inl y => exact m.marks_pos x y hy
  · exact Nat.zero_le _

/-- Property. The marks do not depend on the direction of the strands: for every orientation,
the segments counted from the end at which they start carry as many marks as the segments
counted from the end at which they end. -/
theorem sum_marks_out (D : TangleB.PD a b) (m : Marking D) (o : D.Orientation) :
    ∑ d : D.Dart, (if o.out d = true then m.marks d else 0)
      = ∑ d : D.Dart, (if o.out d = true then 0 else m.marks d) := by
  have hinv : Function.Involutive D.edge := D.edge_edge
  rw [← Equiv.sum_comp (Function.Involutive.toPerm D.edge hinv)
    fun d => if o.out d = true then 0 else m.marks d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Function.Involutive.coe_toPerm, o.out_edge, m.marks_edge]
  cases o.out d <;> simp

/-- Value. The marked diagram of the two strands that cross twice, both directed upwards, with
the fewest marks, has six marks: the four end points and one mark on each of the two segments
between the crossings. -/
theorem card_mark_minimal_bigon : Fintype.card ((minimal bigon).Mark bigonUp) = 6 := by
  decide

/-- Property. The end points of the diagram count as marks: the marks of a marked oriented
diagram are its end points, the marks on its segments, each counted from the end at which the
segment starts, and the marks on its closed components without crossings. -/
theorem card_mark (D : TangleB.PD a b) (m : Marking D) (o : D.Orientation) :
    Fintype.card (m.Mark o)
      = (a + b) + ((∑ d : D.Dart, if o.out d = true then m.marks d else 0)
        + ∑ l : Fin D.loops, m.loopMarks l) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  congr 2
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter fun d => o.out d = true) (by simp)
    fun d => m.marks d).symm

/-- Each dart of a diagram is listed once. -/
theorem sum_allDarts (D : TangleB.PD a b) (f : D.Dart → ℕ) :
    ((allDarts D).map f).sum = ∑ d : D.Dart, f d := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [allDarts, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_def, add_assoc]
  congr 1

/-- Property. The marks cut a segment with `r` marks into `r - 1` arcs and a circle with `r` marks
into `r` arcs: a marked diagram has as many marks as it has arcs and segments, each segment
counted at the end at which it starts. -/
theorem length_arcs (D : TangleB.PD a b) (m : Marking D) (o : D.Orientation) :
    (m.arcs o).length + ∑ d : D.Dart, (if o.out d = true then 1 else 0) =
      Fintype.card (m.Mark o) := by
  have hseg : ∀ d, (m.arcsAt o d).length + (if o.out d = true then 1 else 0) =
      (if o.out d = true then m.marks d else 0) +
        ((if o.out d = true then if d.isRight then 1 else 0 else 0) +
          if o.out d = true then if (D.edge d).isRight then 1 else 0 else 0) := fun d => by
    by_cases h : o.out d = true
    · have hpos := List.length_pos_of_ne_nil (m.arcMarks_ne_nil o ⟨d, h⟩)
      have hlen : (m.arcMarks o ⟨d, h⟩).length = (if d.isRight then 1 else 0) + m.marks d +
          if (D.edge d).isRight then 1 else 0 := by
        rw [arcMarks]
        cases d <;> cases D.edge _ <;> simp [add_comm]
      simp only [arcsAt, h, dif_pos, if_pos, List.length_zip, List.length_tail]
      omega
    · simp [arcsAt, h]
  have hinv : Function.Involutive D.edge := D.edge_edge
  have hends : (∑ d : D.Dart, if o.out d = true then if (D.edge d).isRight then 1 else 0 else 0) =
      ∑ d : D.Dart, if o.out d = true then 0 else if d.isRight then 1 else 0 := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm D.edge hinv)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Function.Involutive.coe_toPerm, o.out_edge, D.edge_edge]
    cases o.out d <;> simp
  have hsplit : ∀ d : D.Dart, ((if o.out d = true then if d.isRight then 1 else 0 else 0) +
      if o.out d = true then 0 else if d.isRight then 1 else 0) = if d.isRight then 1 else 0 :=
    fun d => by split_ifs <;> rfl
  have hcard : ∑ d : D.Dart, (if d.isRight then 1 else 0) = a + b := by
    rw [Fintype.sum_sum_type]
    simp
  rw [card_mark, arcs, List.length_append, List.length_flatMap, sum_allDarts, add_right_comm,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun d _ => hseg d, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hends, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun d _ => hsplit d, hcard]
  simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def, loopArcs,
    List.length_ofFn]
  ring

set_option synthInstance.maxSize 2048 in
/-- Value. In the marked diagram of the two strands that cross twice, both directed upwards, with
the fewest marks: the mark next to the lower left end of the lower crossing is the left bottom
end point, and the mark next to the upper right end of the upper crossing is the right top end
point. -/
theorem nearMark_minimal_bigon_boundary :
    (minimal bigon).nearMark bigonUp (Sum.inl (0, 3))
        = (minimal bigon).boundaryMark bigonUp (Sum.inl 0)
      ∧ (minimal bigon).nearMark bigonUp (Sum.inl (1, 1))
        = (minimal bigon).boundaryMark bigonUp (Sum.inr 1) := by
  decide

set_option synthInstance.maxSize 2048 in
/-- Value. In the same marked diagram the two ends of the right segment between the crossings
see the same mark, the one in the interior of that segment, and it differs from the mark on the
left segment. -/
theorem nearMark_minimal_bigon_interior :
    (minimal bigon).nearMark bigonUp (Sum.inl (0, 1))
        = (minimal bigon).nearMark bigonUp (Sum.inl (1, 0))
      ∧ (minimal bigon).nearMark bigonUp (Sum.inl (0, 1))
        = (minimal bigon).arcMark bigonUp ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩
      ∧ (minimal bigon).nearMark bigonUp (Sum.inl (0, 1))
        ≠ (minimal bigon).nearMark bigonUp (Sum.inl (0, 2)) := by
  decide

set_option synthInstance.maxSize 2048 in
/-- Value. With the fewest marks, the two strands that cross twice have no arcs: every segment
carries a single mark, its end point or its interior mark. -/
theorem arcs_minimal_bigon : (minimal bigon).arcs bigonUp = [] := by
  decide

set_option synthInstance.maxSize 2048 in
/-- Value. With two marks on the right segment between the crossings and one on the left, the
two strands that cross twice have one arc, from the first to the second mark on the right
segment. -/
theorem arcs_bigonMarking :
    (bigonMarking 1 0).arcs bigonUp
      = [((bigonMarking 1 0).arcMark bigonUp ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.succ_pos 1⟩,
          (bigonMarking 1 0).arcMark bigonUp ⟨Sum.inl (0, 1), rfl⟩ ⟨1, Nat.lt_succ_self 1⟩)] := by
  decide

/-- Value. The circles without crossings marked by `circlesMarking`: the circle `0` is the only
one without marks. -/
theorem marklessLoops_circlesMarking :
    (circlesMarking 3).marklessLoops = [0] := by
  decide

/-- Example. A diagram of circles without crossings may be left without any mark: with the fewest
marks all its circles are markless, it has no marks and no arcs. -/
theorem minimal_circles (k : ℕ) (o : (circles k).Orientation) :
    (minimal (circles k)).marklessLoops = List.finRange k ∧
      (minimal (circles k)).arcs o = [] ∧ IsEmpty ((minimal (circles k)).Mark o) := by
  refine ⟨by simp [marklessLoops, minimal], ?_, ?_⟩
  · simp only [arcs, allDarts, List.flatten_eq_nil_iff, List.append_eq_nil_iff]
    refine ⟨by simp, ?_⟩
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact List.ofFn_eq_nil_iff.mpr rfl
  · rw [← Fintype.card_eq_zero_iff]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp [minimal]

/-- Property. The circles without crossings of a diagram may carry any numbers of marks, zero
included, whatever the marks on its segments. -/
theorem exists_marking_loopMarks (D : TangleB.PD a b) (m : Marking D) (f : Fin D.loops → ℕ) :
    ∃ m' : Marking D, m'.marks = m.marks ∧ m'.loopMarks = f :=
  ⟨{ m with loopMarks := f }, rfl, rfl⟩

/-- Value. The arcs of the circles without crossings marked by `circlesMarking`: the circle with
one mark is one arc from this mark to itself, and the circle with two marks is cut into two
arcs, from the first mark to the second and from the second back to the first. -/
theorem arcs_circlesMarking (o : (circles 3).Orientation) :
    (circlesMarking 3).arcs o
      = [((circlesMarking 3).loopMark o 1 ⟨0, Nat.one_pos⟩,
          (circlesMarking 3).loopMark o 1 ⟨0, Nat.one_pos⟩),
        ((circlesMarking 3).loopMark o 2 ⟨0, Nat.two_pos⟩,
          (circlesMarking 3).loopMark o 2 ⟨1, Nat.one_lt_two⟩),
        ((circlesMarking 3).loopMark o 2 ⟨1, Nat.one_lt_two⟩,
          (circlesMarking 3).loopMark o 2 ⟨0, Nat.two_pos⟩)] :=
  rfl

/-- Value. The marked diagram `linkedCurlMarking` has nine marks, its two end points
included. -/
theorem card_mark_linkedCurlMarking (ov : Fin 3 → Bool) :
    Fintype.card ((linkedCurlMarking ov).Mark (linkedCurlUp ov)) = 9 :=
  rfl

set_option synthInstance.maxSize 2048 in
/-- Value. The marks `x₁, …, x₉` of `linkedCurlMark` are all the marks of the marked diagram
`linkedCurlMarking`, each listed once. -/
theorem linkedCurlMark_bijective (ov : Fin 3 → Bool) : Function.Bijective (linkedCurlMark ov) :=
  (by decide : Function.Bijective (linkedCurlMark fun _ => true))

set_option synthInstance.maxSize 2048 in
/-- Value. The marked diagram `linkedCurlMarking` has two arcs: one from the mark `x₅` to the
mark `x₄`, on the segment with two marks, and one from the bottom end point `x₂` to the mark
`x₉`.  The segment from `p₁` to the top end point `x₁` has no other mark and gives no arc. -/
theorem arcs_linkedCurlMarking (ov : Fin 3 → Bool) :
    (linkedCurlMarking ov).arcs (linkedCurlUp ov)
      = [(linkedCurlMark ov 4, linkedCurlMark ov 3),
        (linkedCurlMark ov 1, linkedCurlMark ov 8)] :=
  rfl

/-- The pairing of the four ends at the crossing of a closed curve with one kink: the ends `0`
and `1` are joined, and so are the ends `2` and `3`. -/
def kinkEdge : (Fin 1 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) → (Fin 1 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0)
  | Sum.inl (c, 0) => Sum.inl (c, 1)
  | Sum.inl (c, 1) => Sum.inl (c, 0)
  | Sum.inl (c, 2) => Sum.inl (c, 3)
  | Sum.inl (c, 3) => Sum.inl (c, 2)
  | Sum.inr p => Sum.inr p

/-- Example. The diagram of an unknot with one kink, without end points. -/
abbrev kink : TangleB.PD 0 0 where
  numCrossings := 1
  edge := kinkEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0
  planar := by decide +kernel

/-- Example. An orientation of the kinked circle: away from the crossing at the ends `0` and
`3`. -/
def kinkUp : kink.Orientation where
  out := fun d => match d with
    | Sum.inl (_, j) => decide (j = 0 ∨ j = 3)
    | Sum.inr _ => false
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

/-- Example. Two marks on each of the two segments of the kinked circle, both of which have the
crossing at both ends. -/
def kinkMarking : Marking kink where
  marks _ := 2
  marks_edge _ := rfl
  marks_pos _ _ _ := Nat.two_pos
  loopMarks i := i.elim0

/-- Value. The kinked circle so marked has four marks, none of them an end point, and two arcs:
one on each segment, from its first mark to its second. -/
theorem kinkMarking_values :
    Fintype.card (kinkMarking.Mark kinkUp) = 4 ∧
      kinkMarking.arcs kinkUp =
        [(kinkMarking.arcMark kinkUp ⟨Sum.inl (0, 0), rfl⟩ ⟨0, Nat.two_pos⟩,
            kinkMarking.arcMark kinkUp ⟨Sum.inl (0, 0), rfl⟩ ⟨1, Nat.one_lt_two⟩),
          (kinkMarking.arcMark kinkUp ⟨Sum.inl (0, 3), rfl⟩ ⟨0, Nat.two_pos⟩,
            kinkMarking.arcMark kinkUp ⟨Sum.inl (0, 3), rfl⟩ ⟨1, Nat.one_lt_two⟩)] :=
  ⟨rfl, rfl⟩

/-- Value. On a segment between two crossings with two marks, the end at which the segment
starts sees the first mark and the end at which it ends sees the second. -/
theorem nearMark_of_marks_eq_two (D : TangleB.PD a b) (m : Marking D) (o : D.Orientation)
    (x y : D.Crossing × ZMod 4) (h : D.edge (Sum.inl x) = Sum.inl y)
    (ho : o.out (Sum.inl x) = true) (hm : m.marks (Sum.inl x) = 2) :
    m.nearMark o (Sum.inl x) = m.arcMark o ⟨Sum.inl x, ho⟩ ⟨0, hm.symm ▸ Nat.two_pos⟩ ∧
      m.nearMark o (Sum.inl y) = m.arcMark o ⟨Sum.inl x, ho⟩ ⟨1, hm.symm ▸ Nat.one_lt_two⟩ := by
  have key : m.arcMarks o ⟨Sum.inl x, ho⟩ =
      List.ofFn (m.arcMark o ⟨Sum.inl x, ho⟩) := by
    simp [arcMarks, h]
  have hy : ¬ o.out (Sum.inl y) = true := by
    rw [← h, o.out_edge, ho]
    simp
  constructor
  · unfold nearMark firstMark
    rw [dif_pos ho]
    simp only [key, List.head_eq_getElem, List.getElem_ofFn]
  · unfold nearMark lastMark
    rw [dif_neg hy]
    have e : D.edge (Sum.inl y) = Sum.inl x := by rw [← h, D.edge_edge]
    simp only [e, key, List.getLast_eq_getElem, List.getElem_ofFn, List.length_ofFn, hm]
    exact congrArg _ (Fin.ext rfl)

/-- Property. From the position `outIndex` and from the one after it the strands lead away from
the crossing, in all four cases. -/
theorem out_outIndex (D : TangleB.PD a b) (o : D.Orientation) (c : D.Crossing) :
    o.out (Sum.inl (c, outIndex o c)) = true ∧
      o.out (Sum.inl (c, outIndex o c + 1)) = true := by
  have h := fun i => o.out_opp (c, i)
  have h0 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := h 0
  have h1 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := h 1
  have e1 : (1 : ZMod 4) + 1 = 2 := rfl
  have e2 : (2 : ZMod 4) + 1 = 3 := rfl
  have e3 : (3 : ZMod 4) + 1 = 0 := rfl
  unfold outIndex
  split_ifs with u v v <;> simp_all

/-- Non-example. Neither segment of the kinked circle can be left without a mark. -/
theorem kink_marks_ne_zero (m : Marking kink) (j : ZMod 4) : m.marks (Sum.inl (0, j)) ≠ 0 := by
  have h : ∀ j : ZMod 4, ∃ y, kink.edge (Sum.inl (0, j)) = Sum.inl y := by decide
  obtain ⟨y, hy⟩ := h j
  exact (m.marks_pos (0, j) y hy).ne'

end Marking

end KhovanovRozansky
