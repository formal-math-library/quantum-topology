/-
Potentials of a flow along the strands of a sliced link diagram.
-/
import Canon.Lemmas.Diagram.SlicedEnds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Potentials of a flow on a sliced link diagram

A flow along the strands of a sliced link diagram `w` is a function `φ` on the ends of the
pieces, `φ h` being the amount carried into a piece through its end `h`, that changes sign with
the direction, is carried through the pieces without crossing, and adds up to zero at every
crossing (`Diagram.Sliced.IsFlux`).  The picture lies in the plane, so such a flow has a
potential on the regions of the picture: the total amount that crosses, upwards, the horizontal
segment from the far left to a point of the region.  This file defines the potential on the two
sides of a strand at a point (`Diagram.Sliced.potRight`, `Diagram.Sliced.potLeft`) and proves
that it is well defined:

* `Diagram.Sliced.IsFlux.endSum_row`: the potential of the gap on the left of a piece is the
  same on the line above and on the line below its row;
* `Diagram.Sliced.IsFlux.pot_cross`, `Diagram.Sliced.IsFlux.pot_exit`,
  `Diagram.Sliced.IsFlux.pot_firstCross`: the potentials on the two sides of a strand do not
  change along the strand up to its next crossing;
* `Diagram.Sliced.IsFlux.pot_corner`: around a crossing, the region on the left of a strand
  that leaves the crossing is the region on the right of the next one counterclockwise;
* `Diagram.Sliced.potRight_sub_potLeft`: the potential jumps across a strand by the amount
  that the strand carries.
-/

namespace Diagram

namespace Sliced

variable {w : List (List Elementary)} {φ : ℕ × Bool × ℕ → ℤ}

/-- A flow along the strands of a word: `φ h` is the amount that is carried into a piece
through its end `h`.  Through one point opposite amounts are carried into the pieces on its two
sides, what enters a piece without crossing at one end of a strand leaves it at the other end,
and the amounts that enter a crossing at its four ends add up to zero. -/
structure IsFlux (w : List (List Elementary)) (φ : ℕ × Bool × ℕ → ℤ) : Prop where
  /-- Through one point opposite amounts are carried into the pieces on its two sides. -/
  map_cross : ∀ h, IsEnd w h → φ (cross h) = -φ h
  /-- What enters a piece that is not a crossing at one end of a strand leaves it at the
  other end. -/
  map_exit : ∀ h, IsEnd w h → isCrossEnd w h = false → φ (exit w h) = -φ h
  /-- The amounts that enter a crossing at its four ends add up to zero. -/
  sum_crossing : ∀ (j : ℕ) (s₁ : List Elementary) (e : Elementary) (s₂ : List Elementary),
    w[j]? = some (s₁ ++ e :: s₂) → e.isCross = true →
    φ (j, false, simpleEnds s₁ false) + φ (j, false, simpleEnds s₁ false + 1) +
      φ (j, true, simpleEnds s₁ true + 1) + φ (j, true, simpleEnds s₁ true) = 0

/-- The total amount that `φ` carries into the row `j` through the first `a` points of its side
`side`. -/
def endSum (φ : ℕ × Bool × ℕ → ℤ) (j : ℕ) (side : Bool) (a : ℕ) : ℤ :=
  ∑ x ∈ Finset.range a, φ (j, side, x)

/-- The potential of the flow `φ` in the region on the right of the strand that leaves a piece
through its end `z`, as seen by someone who leaves the piece along the strand: the total amount
that crosses, upwards, the line through `z` on the left of that region.  Below a piece this is
the region on the left of `z` in the picture, above a piece the region on the right of `z`. -/
def potRight (φ : ℕ × Bool × ℕ → ℤ) (z : ℕ × Bool × ℕ) : ℤ :=
  if z.2.1 then -endSum φ z.1 true (z.2.2 + 1) else endSum φ z.1 false z.2.2

/-- The potential of the flow `φ` in the region on the left of the strand that leaves a piece
through its end `z`, as seen by someone who leaves the piece along the strand.  Below a piece
this is the region on the right of `z` in the picture, above a piece the region on the left of
`z`. -/
def potLeft (φ : ℕ × Bool × ℕ → ℤ) (z : ℕ × Bool × ℕ) : ℤ :=
  if z.2.1 then -endSum φ z.1 true z.2.2 else endSum φ z.1 false (z.2.2 + 1)

/-- Across a strand the potential jumps by the amount that the strand carries: on the right of
a strand that leaves a piece it exceeds the potential on the left by what the strand carries
out of the piece. -/
theorem potRight_sub_potLeft (φ : ℕ × Bool × ℕ → ℤ) (z : ℕ × Bool × ℕ) :
    potRight φ z - potLeft φ z = -φ z := by
  obtain ⟨j, side, a⟩ := z
  cases side <;> simp [potRight, potLeft, endSum, Finset.sum_range_succ]

/-- The amounts that a flow carries into a piece at its ends add up to zero. -/
theorem IsFlux.sum_piece (hφ : IsFlux w φ) {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : w[j]? = some (s₁ ++ e :: s₂)) :
    (∑ x ∈ Finset.range (e.ends false), φ (j, false, simpleEnds s₁ false + x)) +
      ∑ x ∈ Finset.range (e.ends true), φ (j, true, simpleEnds s₁ true + x) = 0 := by
  have hex := fun (side : Bool) (loc : ℕ) (hloc : loc < e.ends side)
      (hc : e.isCross = false) => by
    have h := hφ.map_exit (j, side, simpleEnds s₁ side + loc) (isEnd_of_piece hrow side hloc)
      (by rw [isCrossEnd_of_piece hrow side hloc, hc])
    rwa [exit_eq w j s₁ s₂ e hrow side loc hloc] at h
  cases e with
  | id =>
    have h := hex false 0 (by simp [Elementary.ends]) rfl
    simp only [Elementary.through, Bool.not_false, Nat.add_zero] at h
    simp only [Elementary.ends, Finset.sum_range_one, Nat.add_zero]
    linarith
  | max =>
    have h := hex false 0 (by simp [Elementary.ends]) rfl
    simp only [Elementary.through, Nat.add_zero, Nat.sub_zero] at h
    simp only [Elementary.ends, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    linarith
  | min =>
    have h := hex true 0 (by simp [Elementary.ends]) rfl
    simp only [Elementary.through, Nat.add_zero, Nat.sub_zero] at h
    simp only [Elementary.ends, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    linarith
  | crossPos =>
    have h := hφ.sum_crossing j s₁ _ s₂ hrow rfl
    simp only [Elementary.ends, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero,
      zero_add]
    linarith
  | crossNeg =>
    have h := hφ.sum_crossing j s₁ _ s₂ hrow rfl
    simp only [Elementary.ends, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero,
      zero_add]
    linarith

/-- **The potential of a gap of a row.**  The total amount that a flow carries upwards across
the bottom line of a row on the left of one of its pieces is the amount that it carries upwards
across the top line of the row on the left of that piece: what enters the pieces on the left
from below and from above adds up to zero. -/
theorem IsFlux.endSum_row (hφ : IsFlux w φ) {j : ℕ} (s₁ : List Elementary) :
    ∀ {s₂ : List Elementary}, w[j]? = some (s₁ ++ s₂) →
      endSum φ j false (simpleEnds s₁ false) + endSum φ j true (simpleEnds s₁ true) = 0 := by
  induction s₁ using List.reverseRecOn with
  | nil =>
    intro s₂ _
    simp [endSum, simpleEnds]
  | append_singleton s e ih =>
    intro s₂ hrow
    rw [List.append_assoc, List.singleton_append] at hrow
    have h1 := ih hrow
    have h2 := hφ.sum_piece hrow
    have h3 : ∀ side, simpleEnds (s ++ [e]) side = simpleEnds s side + e.ends side :=
      fun side => by simp [simpleEnds]
    rw [h3, h3, endSum, endSum, Finset.sum_range_add, Finset.sum_range_add]
    rw [endSum, endSum] at h1
    linarith

/-- The potentials of the gaps on the two sides of a piece of a row, on the line below and on
the line above the row. -/
theorem IsFlux.endSum_piece (hφ : IsFlux w φ) {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : w[j]? = some (s₁ ++ e :: s₂)) :
    endSum φ j false (simpleEnds s₁ false) + endSum φ j true (simpleEnds s₁ true) = 0 ∧
      endSum φ j false (simpleEnds s₁ false + e.ends false) +
        endSum φ j true (simpleEnds s₁ true + e.ends true) = 0 := by
  refine ⟨hφ.endSum_row s₁ hrow, ?_⟩
  have h := hφ.endSum_row (s₁ ++ [e]) (s₂ := s₂)
    (by rwa [List.append_assoc, List.singleton_append])
  have h3 : ∀ side, simpleEnds (s₁ ++ [e]) side = simpleEnds s₁ side + e.ends side :=
    fun side => by simp [simpleEnds]
  rwa [h3, h3] at h

/-- On the top side of a row a flow carries into the row the opposite of what it carries into
the row above through the same points. -/
theorem IsFlux.endSum_succ_true (hφ : IsFlux w φ) {j n : ℕ}
    (hn : n ≤ simpleEnds (layer w j) false) :
    endSum φ (j + 1) true n = -endSum φ j false n := by
  rw [endSum, endSum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x hx =>
    hφ.map_cross (j, false, x) (lt_of_lt_of_le (Finset.mem_range.mp hx) hn)

/-- **The potentials at a point seen from the two rows.**  In a sliced link diagram the region
on the right of a strand that leaves a piece is the region on the left of the same strand
followed in the opposite direction, and conversely. -/
theorem IsFlux.pot_cross (hw : IsSliced w 0 0) (hφ : IsFlux w φ) {h : ℕ × Bool × ℕ}
    (hh : IsEnd w h) :
    potRight φ (cross h) = potLeft φ h ∧ potLeft φ (cross h) = potRight φ h := by
  have hlen := lt_length_of_lt_simpleEnds hh
  obtain ⟨j, side, a⟩ := h
  cases side with
  | false =>
    have ha : a < simpleEnds (layer w j) false := hh
    have h1 := hφ.endSum_succ_true (j := j) (n := a + 1) ha
    have h2 := hφ.endSum_succ_true (j := j) (n := a) ha.le
    simp only [cross, potRight, potLeft, Bool.false_eq_true, if_false, if_true, h1, h2, neg_neg,
      and_self]
  | true =>
    have ha : a < simpleEnds (layer w j) true := hh
    have hj : j ≠ 0 := by
      rintro rfl
      rw [simpleEnds_layer_zero hw] at ha
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [← simpleEnds_layer_succ hw hlen] at ha
    have h1 := hφ.endSum_succ_true (j := i) (n := a + 1) ha
    have h2 := hφ.endSum_succ_true (j := i) (n := a) ha.le
    simp only [cross, potRight, potLeft, Bool.false_eq_true, if_false, if_true, h1, h2,
      Nat.add_sub_cancel, Nat.succ_eq_add_one, neg_neg, and_self]

/-- **The potentials along a strand of a piece.**  The region on the right of a strand that
leaves a piece without crossing is the region on the left of the same strand where it entered
the piece, followed backwards, and conversely. -/
theorem IsFlux.pot_exit (hφ : IsFlux w φ) {h : ℕ × Bool × ℕ} (hh : IsEnd w h)
    (hc : isCrossEnd w h = false) :
    potRight φ (exit w h) = potLeft φ h ∧ potLeft φ (exit w h) = potRight φ h := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hh.exists_piece
  obtain ⟨j, side, a⟩ := h
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  rw [isCrossEnd_of_piece hrow side hloc] at hc
  have hex := exit_eq w j s₁ s₂ e hrow side loc hloc
  obtain ⟨k1, k2⟩ := hφ.endSum_piece hrow
  rw [hex]
  cases e <;> cases side <;>
    simp only [Elementary.ends, Elementary.isCross, Nat.lt_one_iff, Nat.not_lt_zero,
      Bool.true_eq_false] at hloc hc
  case id.false =>
    subst hloc
    simp only [Elementary.through, Elementary.ends, potRight, potLeft, Bool.not_false, if_true,
      Bool.false_eq_true, if_false, Nat.add_zero] at k1 k2 ⊢
    constructor <;> linarith
  case id.true =>
    subst hloc
    simp only [Elementary.through, Elementary.ends, potRight, potLeft, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, Nat.add_zero] at k1 k2 ⊢
    constructor <;> linarith
  case max.false =>
    obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega
    all_goals
      simp only [Elementary.through, Elementary.ends, potRight, potLeft, Bool.false_eq_true,
        if_false, Nat.add_zero, Nat.sub_zero, Nat.sub_self, Nat.add_assoc, Nat.reduceAdd]
        at k1 k2 ⊢
      constructor <;> first | trivial | linarith
  case min.true =>
    obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega
    all_goals
      simp only [Elementary.through, Elementary.ends, potRight, potLeft, if_true, Nat.add_zero,
        Nat.sub_zero, Nat.sub_self, Nat.add_assoc, Nat.reduceAdd] at k1 k2 ⊢
      constructor <;> first | trivial | linarith

/-- **The potentials along a strand.**  In a sliced link diagram the regions on the right and
on the left of a strand are the same before and after a piece without crossing. -/
theorem IsFlux.pot_next (hw : IsSliced w 0 0) (hφ : IsFlux w φ) {h : ℕ × Bool × ℕ}
    (hh : IsEnd w h) (hc : isCrossEnd w h = false) :
    potRight φ (next w h) = potRight φ h ∧ potLeft φ (next w h) = potLeft φ h := by
  obtain ⟨h1, h2⟩ := hφ.pot_exit hh hc
  obtain ⟨h3, h4⟩ := hφ.pot_cross hw hh.exit
  exact ⟨h3.trans h2, h4.trans h1⟩

/-- **The potentials along a strand up to its first crossing.**  In a sliced link diagram the
regions on the right and on the left of a strand are the same where the strand enters a piece
and where it enters its first crossing. -/
theorem IsFlux.pot_firstCross (hw : IsSliced w 0 0) (hφ : IsFlux w φ) {h D : ℕ × Bool × ℕ}
    (hh : IsEnd w h) (hD : FirstCross w h D) :
    potRight φ D = potRight φ h ∧ potLeft φ D = potLeft φ h := by
  obtain ⟨k, hlt, -, rfl⟩ := hD
  induction k generalizing h with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h0 : isCrossEnd w h = false := hlt 0 (Nat.succ_pos k)
    have h1 := ih (hh.next hw) fun i hi => by
      have := hlt (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    obtain ⟨h2, h3⟩ := hφ.pot_next hw hh h0
    rw [Function.iterate_succ_apply]
    exact ⟨h1.1.trans h2, h1.2.trans h3⟩

/-- **The regions around a crossing.**  At a crossing, whose ends are taken counterclockwise
from the bottom left, the region on the left of the strand that leaves through an end is the
region on the right of the strand that leaves through the next end. -/
theorem IsFlux.pot_corner (hφ : IsFlux w φ) {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : w[j]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) :
    potRight φ (j, false, simpleEnds s₁ false + 1) = potLeft φ (j, false, simpleEnds s₁ false) ∧
      potRight φ (j, true, simpleEnds s₁ true + 1) =
        potLeft φ (j, false, simpleEnds s₁ false + 1) ∧
      potRight φ (j, true, simpleEnds s₁ true) = potLeft φ (j, true, simpleEnds s₁ true + 1) ∧
      potRight φ (j, false, simpleEnds s₁ false) = potLeft φ (j, true, simpleEnds s₁ true) := by
  obtain ⟨k1, k2⟩ := hφ.endSum_piece hrow
  have h2 : e.ends false = 2 ∧ e.ends true = 2 := by
    cases e <;> simp_all [Elementary.ends, Elementary.isCross]
  rw [h2.1, h2.2] at k2
  simp only [potRight, potLeft, if_true, Bool.false_eq_true, if_false, Nat.add_assoc,
    Nat.reduceAdd]
  refine ⟨trivial, ?_, trivial, ?_⟩ <;> linarith

end Sliced

end Diagram
