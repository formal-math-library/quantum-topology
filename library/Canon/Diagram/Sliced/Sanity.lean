/-
Tests for sliced diagrams: pieces, rows, words, strands, rotation numbers, orientations, the
crossings met along a strand, and the combinatorial link diagram of a sliced link diagram.
-/
import Canon.Diagram.Sliced
import Canon.Diagram.Code.Sanity
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.Diagram.SlicedPlanar
import Mathlib.Tactic

/-!
# Tests for sliced diagrams

* The five pieces: their ends, the strands through them, and the strand of a crossing that
  passes over; the passages along a strand and the diagram drawn by a word read it off there.
* Rows: the ends add up, following a strand through a row is an involution without fixed points,
  and the row of a braid generator exchanges two neighbouring strands.
* Words: the circle, the curve with one crossing, the closures of the braids `σ₁`, `σ₁²` and
  `σ₁³`, the two sides of the Turaev moves; products and tensor products; words that do not fit.
* Components, followed from their first maximum.
* Rotation numbers: `∓ 1` for a circle, `0` for the figure-eight curve, `∓ 2` for the curve with
  an inner loop and for the standard trefoil diagram.
* Orientations: the oriented pieces, the two orientations of the circle, the oriented Turaev
  moves, reversal, writhe; the words that can be oriented are the sliced tangle diagrams.
* The crossings met along a component, with over and under passages and half turns.
* The closures of `σ₁³ σ₂³`, `σ₁³ σ₂⁻³`, `σ₁ σ₂⁻¹ σ₁ σ₂⁻²` and `(σ₁ σ₂⁻¹)³`: diagrams of the granny
  knot, the square knot, the Whitehead link and the Borromean rings, with their writhes, linking
  numbers and over and under passages.

The code of a sliced link diagram:

* The closures of the braids `σ₁³` and `σ₁⁻³` draw the standard diagrams of the right-handed and
  of the left-handed trefoil, literally; the closure of `σ₁²` draws the standard diagram of the
  Hopf link, the figure-eight curve and the curve with an inner loop draw the unknot diagram with
  one positive crossing, and the closure of `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` draws the standard diagram of the
  figure-eight knot, each up to a relabelling.
* The closure of `σ₁ σ₂⁻¹ σ₁ σ₂⁻²` draws the standard diagram of the Whitehead link; the diagrams
  of the figure-eight knot, the square knot and the Borromean rings are carried to their mirror
  images by a half turn, and the trefoil diagram is not isomorphic to its mirror image.
* Circles draw the diagrams of unlinks, and the heights of the extrema do not matter, nor does
  it matter whether a circle stands beside a curve or above it; the two sides of the fifth Turaev
  moves draw the same diagram, and so does the figure-eight curve after a quarter turn, where
  `crossPos` and `crossNeg` are exchanged.
* The diagrams obtained are planar and have as many components as the word.
* Words that are not link diagrams give the empty diagram, also when the strands that leave
  their crossings pair the darts.
* In every sliced link diagram each strand that leaves a crossing reaches a crossing, and the
  arcs obtained in this way pair the darts of the crossings and are planar: the diagram of a
  sliced link diagram has the crossings and the arcs of the word.
-/

namespace Diagram

/-! ### The pieces -/

/-- There are exactly five elementary pieces. -/
theorem Elementary.eq_cases (e : Elementary) :
    e = .id ∨ e = .crossPos ∨ e = .crossNeg ∨ e = .max ∨ e = .min := by
  cases e <;> simp

/-- The five elementary pieces are pairwise different. -/
theorem Elementary.pairwise_ne :
    [Elementary.id, .crossPos, .crossNeg, .max, .min].Pairwise (· ≠ ·) := by decide

/-- There are no more than five elementary pieces. -/
theorem Elementary.length_le_of_nodup (l : List Elementary) (h : l.Nodup) : l.length ≤ 5 :=
  h.length_le_of_subset (l₂ := [Elementary.id, .crossPos, .crossNeg, .max, .min]) fun e _ => by
    cases e <;> simp

/-- The crossings are the pieces with two ends at the top and two ends at the bottom. -/
theorem Elementary.isCross_iff (e : Elementary) :
    e.isCross = true ↔ e.ends true = 2 ∧ e.ends false = 2 := by
  cases e <;> decide

/-- A crossing has four ends, every other piece has two: a piece of a crossing is two strands,
every other piece is one strand. -/
theorem Elementary.ends_add_ends (e : Elementary) :
    e.ends true + e.ends false = if e.isCross then 4 else 2 := by
  cases e <;> rfl

/-- A maximum has its two ends at the bottom and a minimum has them at the top. -/
theorem Elementary.ends_max_min :
    Elementary.max.ends false = 2 ∧ Elementary.max.ends true = 0 ∧
      Elementary.min.ends false = 0 ∧ Elementary.min.ends true = 2 := by decide

/-- The strands of a crossing join opposite corners: bottom left to top right and bottom right to
top left. -/
theorem Elementary.through_cross :
    Elementary.crossPos.through (false, 0) = (true, 1) ∧
      Elementary.crossPos.through (false, 1) = (true, 0) ∧
      Elementary.crossNeg.through (false, 0) = (true, 1) ∧
      Elementary.crossNeg.through (false, 1) = (true, 0) := by decide

/-- A maximum joins its two bottom ends, a minimum its two top ends, and a vertical strand its
bottom end to its top end. -/
theorem Elementary.through_max_min_id :
    Elementary.max.through (false, 0) = (false, 1) ∧
      Elementary.min.through (true, 0) = (true, 1) ∧
      Elementary.id.through (false, 0) = (true, 0) := by decide

/-- The strand that starts at an end of a piece arrives at an end of that piece. -/
theorem Elementary.through_lt {e : Elementary} {x : Bool × ℕ} (h : x.2 < e.ends x.1) :
    (e.through x).2 < e.ends (e.through x).1 := by
  obtain ⟨b, a⟩ := x
  cases e <;> cases b <;> simp_all [Elementary.ends, Elementary.through]

/-- Following a strand of a piece back from its second end returns to its first end. -/
theorem Elementary.through_through {e : Elementary} {x : Bool × ℕ} (h : x.2 < e.ends x.1) :
    e.through (e.through x) = x := by
  obtain ⟨b, a⟩ := x
  cases e <;> cases b <;> simp_all [Elementary.ends, Elementary.through] <;> omega

/-- The two ends of a strand of a piece are different. -/
theorem Elementary.through_ne {e : Elementary} {x : Bool × ℕ} (h : x.2 < e.ends x.1) :
    e.through x ≠ x := by
  obtain ⟨b, a⟩ := x
  cases e <;> cases b <;> simp_all [Elementary.ends, Elementary.through] <;> omega

/-- A strand of a piece comes back to the side on which it started exactly in a maximum and in a
minimum. -/
theorem Elementary.through_fst {e : Elementary} {x : Bool × ℕ} (h : x.2 < e.ends x.1) :
    (e.through x).1 = x.1 ↔ e = .max ∨ e = .min := by
  obtain ⟨b, a⟩ := x
  cases e <;> cases b <;> simp_all [Elementary.ends, Elementary.through]

/-- In `crossPos` the strand through the bottom left and the top right end points passes over
and the other strand passes under; in `crossNeg` it is the other way round. -/
theorem Elementary.over_cross :
    Elementary.crossPos.over (false, 0) = true ∧ Elementary.crossPos.over (true, 1) = true ∧
      Elementary.crossPos.over (false, 1) = false ∧ Elementary.crossPos.over (true, 0) = false ∧
      Elementary.crossNeg.over (false, 1) = true ∧ Elementary.crossNeg.over (true, 0) = true ∧
      Elementary.crossNeg.over (false, 0) = false ∧ Elementary.crossNeg.over (true, 1) = false := by
  decide

/-- Passing over is a property of a strand: it holds at one end point of a strand of a piece
exactly when it holds at the other one. -/
theorem Elementary.over_through {e : Elementary} {x : Bool × ℕ} (h : x.2 < e.ends x.1) :
    e.over (e.through x) = e.over x := by
  obtain ⟨b, a⟩ := x
  have ha : a = 0 ∨ a = 1 := by
    cases e <;> cases b <;> simp [Elementary.ends] at h <;> omega
  rcases ha with rfl | rfl <;> cases e <;> cases b <;> simp_all [Elementary.ends] <;> decide

/-- Of the two strands of a crossing exactly one passes over, and no other piece has two strands of
which one does. -/
theorem Elementary.over_ne_iff (e : Elementary) (b : Bool) :
    e.over (b, 0) ≠ e.over (b, 1) ↔ e.isCross = true := by
  cases e <;> cases b <;> decide

/-- A vertical strand, a maximum and a minimum have no strand that passes over another one. -/
theorem Elementary.over_of_not_isCross {e : Elementary} (h : e.isCross = false) (x : Bool × ℕ) :
    e.over x = false := by
  cases e <;> first | rfl | exact absurd h (by decide)

/-- The two crossings differ exactly by the strand that passes over. -/
theorem Elementary.over_crossNeg (b : Bool) (a : ℕ) :
    Elementary.crossNeg.over (b, a) = !Elementary.crossPos.over (b, a) ∧
      Elementary.crossNeg.through (b, a) = Elementary.crossPos.through (b, a) ∧
      Elementary.crossNeg.ends b = Elementary.crossPos.ends b := by
  refine ⟨?_, rfl, rfl⟩
  cases b <;> by_cases h : a = 1 <;> simp [Elementary.over, h]

/-! ### Rows -/

/-- The empty row has no ends. -/
theorem simpleEnds_nil (b : Bool) : simpleEnds [] b = 0 := rfl

/-- A row has the ends of its first piece and those of the rest of the row. -/
theorem simpleEnds_cons_eq (e : Elementary) (s : List Elementary) (b : Bool) :
    simpleEnds (e :: s) b = e.ends b + simpleEnds s b := by
  simp [simpleEnds]

/-- Placing two rows side by side adds their numbers of ends. -/
theorem simpleEnds_append (s s' : List Elementary) (b : Bool) :
    simpleEnds (s ++ s') b = simpleEnds s b + simpleEnds s' b := by
  simp [simpleEnds]

/-- A row of `n` vertical strands has `n` ends on each side. -/
theorem simpleEnds_replicate_id (n : ℕ) (b : Bool) :
    simpleEnds (List.replicate n Elementary.id) b = n := by
  simp [simpleEnds, Elementary.ends]

/-- The numbers of ends at the top and at the bottom of a row have the same parity. -/
theorem simpleEnds_parity (s : List Elementary) :
    simpleEnds s true % 2 = simpleEnds s false % 2 := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [simpleEnds_cons_eq, simpleEnds_cons_eq]
    cases e <;> simp only [Elementary.ends] <;> omega

/-- A strand that starts at an end of the first piece of a row is a strand of that piece. -/
theorem simpleThrough_cons_of_lt {e : Elementary} (s : List Elementary) {x : Bool × ℕ}
    (h : x.2 < e.ends x.1) : simpleThrough (e :: s) x = e.through x := by
  simp only [simpleThrough, h, if_true]

/-- A strand that starts at an end of a later piece of a row is a strand of the rest of the row,
moved to the right by the ends of the first piece. -/
theorem simpleThrough_cons_of_not_lt {e : Elementary} (s : List Elementary) {x : Bool × ℕ}
    (h : ¬ x.2 < e.ends x.1) : simpleThrough (e :: s) x =
      ((simpleThrough s (x.1, x.2 - e.ends x.1)).1,
        (simpleThrough s (x.1, x.2 - e.ends x.1)).2 +
          e.ends (simpleThrough s (x.1, x.2 - e.ends x.1)).1) := by
  simp only [simpleThrough, h, if_false]

/-- The strand that starts at an end of a row arrives at an end of that row. -/
theorem simpleThrough_lt : ∀ (s : List Elementary) {x : Bool × ℕ}, x.2 < simpleEnds s x.1 →
    (simpleThrough s x).2 < simpleEnds s (simpleThrough s x).1
  | [], x, h => by simp [simpleEnds] at h
  | e :: s, x, h => by
    rw [simpleEnds_cons_eq] at h
    by_cases hx : x.2 < e.ends x.1
    · have := Elementary.through_lt hx
      rw [simpleThrough_cons_of_lt s hx, simpleEnds_cons_eq]
      omega
    · have h' : (x.1, x.2 - e.ends x.1).2 < simpleEnds s (x.1, x.2 - e.ends x.1).1 := by
        simp only; omega
      have := simpleThrough_lt s h'
      rw [simpleThrough_cons_of_not_lt s hx, simpleEnds_cons_eq]
      simp only
      omega

/-- Following a strand of a row back from its second end returns to its first end. -/
theorem simpleThrough_simpleThrough : ∀ (s : List Elementary) {x : Bool × ℕ},
    x.2 < simpleEnds s x.1 → simpleThrough s (simpleThrough s x) = x
  | [], x, h => by simp [simpleEnds] at h
  | e :: s, x, h => by
    rw [simpleEnds_cons_eq] at h
    by_cases hx : x.2 < e.ends x.1
    · rw [simpleThrough_cons_of_lt s hx, simpleThrough_cons_of_lt s (Elementary.through_lt hx),
        Elementary.through_through hx]
    · have h' : (x.1, x.2 - e.ends x.1).2 < simpleEnds s (x.1, x.2 - e.ends x.1).1 := by
        simp only; omega
      have h1 := simpleThrough_lt s h'
      have h2 := simpleThrough_simpleThrough s h'
      rw [simpleThrough_cons_of_not_lt s hx, simpleThrough_cons_of_not_lt s (by simp only; omega)]
      simp only [Nat.add_sub_cancel, Prod.mk.eta, h2]
      ext
      · rfl
      · simp only; omega

/-- The two ends of a strand of a row are different. -/
theorem simpleThrough_ne : ∀ (s : List Elementary) {x : Bool × ℕ},
    x.2 < simpleEnds s x.1 → simpleThrough s x ≠ x
  | [], x, h => by simp [simpleEnds] at h
  | e :: s, x, h => by
    rw [simpleEnds_cons_eq] at h
    by_cases hx : x.2 < e.ends x.1
    · rw [simpleThrough_cons_of_lt s hx]
      exact Elementary.through_ne hx
    · have h' : (x.1, x.2 - e.ends x.1).2 < simpleEnds s (x.1, x.2 - e.ends x.1).1 := by
        simp only; omega
      have h2 := simpleThrough_ne s h'
      rw [simpleThrough_cons_of_not_lt s hx]
      intro h3
      apply h2
      have h4 := congrArg Prod.fst h3
      have h5 := congrArg Prod.snd h3
      simp only at h4 h5
      ext
      · exact h4
      · simp only; rw [h4] at h5; omega

/-- In a row of vertical strands every strand joins the bottom end to the top end with the same
number. -/
theorem simpleThrough_replicate_id (n : ℕ) {x : Bool × ℕ} (h : x.2 < n) :
    simpleThrough (List.replicate n Elementary.id) x = (!x.1, x.2) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨b, a⟩ := x
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [List.replicate_succ, simpleThrough_cons_of_lt _ (by simp [Elementary.ends])]
      simp [Elementary.through]
    · have h' : ((b, a - 1) : Bool × ℕ).2 < n := by simp only at h ⊢; omega
      have := ih h'
      rw [List.replicate_succ, simpleThrough_cons_of_not_lt _ (by simp [Elementary.ends]; omega)]
      simp only [Elementary.ends, this, Prod.mk.injEq, true_and]
      omega

/-- The row `id ⊗ ⋯ ⊗ id ⊗ X₊ ⊗ id ⊗ ⋯ ⊗ id` of a braid generator, with `i` vertical strands to
the left of the crossing and `k` to its right: the strand from the bottom end `a` arrives at the
top end obtained from `a` by exchanging `i` and `i + 1`. -/
theorem simpleThrough_generator (i k a : ℕ) (h : a < i + 2 + k) :
    simpleThrough (List.replicate i Elementary.id ++ Elementary.crossPos ::
      List.replicate k Elementary.id) (false, a) = (true, Equiv.swap i (i + 1) a) := by
  induction i generalizing a with
  | zero =>
    rcases Nat.lt_or_ge a 2 with h2 | h2
    · rw [List.replicate_zero, List.nil_append,
        simpleThrough_cons_of_lt _ (by simpa [Elementary.ends] using h2)]
      interval_cases a
      · simp [Elementary.through]
      · simp [Elementary.through]
    · have h' : ((false, a - 2) : Bool × ℕ).2 < k := by simp only; omega
      have := simpleThrough_replicate_id k h'
      rw [List.replicate_zero, List.nil_append,
        simpleThrough_cons_of_not_lt _ (by simp [Elementary.ends]; omega)]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp only [Elementary.ends, this, Bool.not_false, Prod.mk.injEq, true_and]
      omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), List.replicate_succ,
        List.cons_append, simpleThrough_cons_of_lt _ (by simp [Elementary.ends])]
      simp [Elementary.through]
    · have := ih (a - 1) (by omega)
      rw [List.replicate_succ, List.cons_append,
        simpleThrough_cons_of_not_lt _ (by simp [Elementary.ends]; omega)]
      simp only [Elementary.ends, this, Prod.mk.injEq, true_and]
      by_cases h1 : a = i + 1
      · subst h1
        simp [Equiv.swap_apply_left]
      · by_cases h2 : a = i + 2
        · subst h2
          simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
            Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
          omega

/-- In the row `id ⊗ X₊ ⊗ id` the bottom ends `0, 1, 2, 3` are joined to the top ends
`0, 2, 1, 3`, and in the row `max ⊗ id ⊗ min` the two bottom ends of the maximum are joined, the
vertical strand joins the bottom end `2` to the top end `0`, and the two top ends of the minimum
are joined. -/
theorem simpleThrough_examples :
    (List.range 4).map (fun a => simpleThrough [.id, .crossPos, .id] (false, a)) =
        [(true, 0), (true, 2), (true, 1), (true, 3)] ∧
      (List.range 3).map (fun a => simpleThrough [.max, .id, .min] (false, a)) =
        [(false, 1), (false, 0), (true, 0)] ∧
      (List.range 3).map (fun a => simpleThrough [.max, .id, .min] (true, a)) =
        [(false, 2), (true, 2), (true, 1)] := by decide

/-- The piece of a row to which an end belongs: in `max ⊗ id ⊗ X₋` the bottom end `3` is the
left bottom end of the crossing, which is the piece number `2`, and the top end `0` is the top
end of the vertical strand. -/
theorem simplePiece_examples :
    simplePiece [.max, .id, .crossNeg] (false, 3) = some (2, .crossNeg, 0) ∧
      simplePiece [.max, .id, .crossNeg] (true, 0) = some (1, .id, 0) ∧
      simplePiece [.max, .id, .crossNeg] (true, 3) = none := by decide

/-! ### Words -/

namespace Sliced

namespace Example

/-- The round circle: a maximum above a minimum. -/
def circle : List (List Elementary) := [[.max], [.min]]

/-- The figure-eight curve: a closed curve with one crossing and a loop on either side of it. -/
def kink : List (List Elementary) := [[.max, .max], [.id, .crossPos, .id], [.min, .min]]

/-- The closure of the braid `σ₁` on two strands: a closed curve with one crossing and an inner
loop. -/
def curl : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]]

/-- The closure of the braid `σ₁²` on two strands: a diagram of the Hopf link. -/
def hopf : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id], [.id, .min, .id],
    [.min]]

/-- The closure of the braid `σ₁³` on two strands: a diagram of the trefoil. -/
def trefoil : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
    [.id, .min, .id], [.min]]

/-- The diagram `trefoil` with its three crossings changed. -/
def trefoilNeg : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.crossNeg, .id, .id], [.crossNeg, .id, .id],
    [.id, .min, .id], [.min]]

/-- Two circles, one inside the other. -/
def nested : List (List Elementary) := [[.max], [.id, .max, .id], [.id, .min, .id], [.min]]

/-- A closed curve with two crossings and three loops in a row. -/
def chain : List (List Elementary) :=
  [[.max, .max, .max], [.id, .crossPos, .crossPos, .id], [.min, .min, .min]]

/-- The circle with a zigzag, a maximum followed by a minimum, on its right side. -/
def zigzag : List (List Elementary) := [[.max], [.id, .max, .id], [.id, .id, .min], [.min]]

/-- A tangle diagram with one strand, which makes a loop with one crossing: the left side
`(id ⊗ max) · (X₊ ⊗ id) · (id ⊗ min)` of the first Turaev move. -/
def loop : List (List Elementary) := [[.id, .max], [.crossPos, .id], [.id, .min]]

/-- The braid orientation of `hopf`: the two strands of the braid are directed upwards and the
two strands that close it are directed downwards. -/
def hopfUp : List (List Bool) :=
  [[], [true, false], [true, true, false, false], [true, true, false, false],
    [true, true, false, false], [true, false], []]

/-- The orientation of `hopf` obtained from `hopfUp` by reversing the inner component. -/
def hopfMixed : List (List Bool) :=
  [[], [true, false], [true, false, true, false], [false, true, true, false],
    [true, false, true, false], [true, false], []]

/-- The braid orientation of `trefoil` and of `trefoilNeg`. -/
def trefoilUp : List (List Bool) :=
  [[], [true, false], [true, true, false, false], [true, true, false, false],
    [true, true, false, false], [true, true, false, false], [true, false], []]

/-- An orientation of `kink`. -/
def kinkDown : List (List Bool) :=
  [[], [true, false, false, true], [true, false, false, true], []]

/-- The closure of the braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` on three strands: a diagram of the figure-eight
knot. -/
def figureEight : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.id, .id, .max, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.id, .id, .min, .id, .id], [.id, .min, .id], [.min]]

/-- The braid orientation of `figureEight`. -/
def figureEightUp : List (List Bool) :=
  [[], [true, false], [true, true, false, false], [true, true, true, false, false, false],
    [true, true, true, false, false, false], [true, true, true, false, false, false],
    [true, true, true, false, false, false], [true, true, true, false, false, false],
    [true, true, false, false], [true, false], []]

end Example

end Sliced

open Sliced.Example

/-- The empty word is the diagram of `b = t` vertical strands. -/
theorem isSliced_nil (b t : ℕ) : IsSliced [] b t ↔ b = t := Iff.rfl

/-- A row on top of a word: the row has `t` ends at the top, and the word below it has as many
ends at the top as the row has at the bottom. -/
theorem isSliced_cons (s : List Elementary) (w : List (List Elementary)) (b t : ℕ) :
    IsSliced (s :: w) b t ↔ simpleEnds s true = t ∧ IsSliced w b (simpleEnds s false) := Iff.rfl

/-- A single row is a tangle diagram from its bottom ends to its top ends. -/
theorem isSliced_singleton (s : List Elementary) (b t : ℕ) :
    IsSliced [s] b t ↔ simpleEnds s false = b ∧ simpleEnds s true = t := by
  simp only [IsSliced]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩

/-- The circle, the figure-eight curve, the closures of `σ₁`, `σ₁²` and `σ₁³`, two nested circles
and the curve with three loops are sliced link diagrams. -/
theorem isSliced_examples :
    IsSliced circle 0 0 ∧ IsSliced kink 0 0 ∧ IsSliced curl 0 0 ∧ IsSliced hopf 0 0 ∧
      IsSliced trefoil 0 0 ∧ IsSliced nested 0 0 ∧ IsSliced chain 0 0 ∧ IsSliced zigzag 0 0 := by
  decide

/-- The row of a braid generator on `i + 2 + k` strands is a tangle diagram with `i + 2 + k`
end points at the bottom and at the top. -/
theorem isSliced_generator (i k : ℕ) :
    IsSliced [List.replicate i Elementary.id ++ Elementary.crossPos ::
      List.replicate k Elementary.id] (i + 2 + k) (i + 2 + k) := by
  rw [isSliced_singleton]
  simp [simpleEnds_append, simpleEnds_cons_eq, simpleEnds_replicate_id, Elementary.ends]
  omega

/-- Braid diagrams are sliced diagrams: a word whose rows are generators of the braid group on
`n` strands, the rows `id^{⊗ i} ⊗ X₊ ⊗ id^{⊗ k}` with `i + 2 + k = n`, is a sliced diagram with
`n` end points at the bottom and `n` end points at the top. -/
theorem isSliced_braid (n : ℕ) (w : List (List Elementary))
    (h : ∀ s ∈ w, ∃ i k, i + 2 + k = n ∧
      s = List.replicate i Elementary.id ++ Elementary.crossPos :: List.replicate k Elementary.id) :
    IsSliced w n n := by
  induction w with
  | nil => exact rfl
  | cons s w ih =>
    obtain ⟨i, k, hn, rfl⟩ := h s (List.mem_cons_self ..)
    have hs : ∀ b, simpleEnds (List.replicate i Elementary.id ++
        Elementary.crossPos :: List.replicate k Elementary.id) b = n := fun b => by
      rw [simpleEnds_append, simpleEnds_cons_eq, simpleEnds_replicate_id, simpleEnds_replicate_id]
      cases b <;> simp [Elementary.ends] <;> omega
    refine ⟨hs true, ?_⟩
    rw [hs false]
    exact ih fun s hs => h s (List.mem_cons_of_mem _ hs)

/-- A single crossing is a tangle diagram with two end points at the bottom and two at the top,
and nothing else; it is not a link diagram. -/
theorem isSliced_cross_iff (b t : ℕ) : IsSliced [[Elementary.crossPos]] b t ↔ b = 2 ∧ t = 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : 2 = t := h₁
    have h₂' : b = 2 := h₂
    omega
  · rintro ⟨rfl, rfl⟩
    decide

/-- The two sides of the first Turaev move are tangle diagrams with one end point at the bottom
and one at the top, as is the single vertical strand. -/
theorem isSliced_move_one :
    IsSliced [[.id, .max], [.crossPos, .id], [.id, .min]] 1 1 ∧
      IsSliced [[.id, .max], [.crossNeg, .id], [.id, .min]] 1 1 ∧ IsSliced [[.id]] 1 1 := by
  decide

/-- The sides of the second and of the third Turaev move: `X₊ · X₋`, `X₋ · X₊` and two vertical
strands have two end points at the bottom and at the top, the two sides of the braid relation
have three. -/
theorem isSliced_move_two_three :
    IsSliced [[.crossPos], [.crossNeg]] 2 2 ∧ IsSliced [[.crossNeg], [.crossPos]] 2 2 ∧
      IsSliced [[.id, .id]] 2 2 ∧
      IsSliced [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] 3 3 ∧
      IsSliced [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] 3 3 := by
  decide

/-- The sides of the fourth and of the fifth Turaev move: the two zigzags have one end point at
the bottom and one at the top, and `(id ⊗ max) · (X₊ ⊗ id)` and `(max ⊗ id) · (id ⊗ X₋)` have
three end points at the bottom and one at the top. -/
theorem isSliced_move_four_five :
    IsSliced [[.max, .id], [.id, .min]] 1 1 ∧ IsSliced [[.id, .max], [.min, .id]] 1 1 ∧
      IsSliced [[.id, .max], [.crossPos, .id]] 3 1 ∧
      IsSliced [[.max, .id], [.id, .crossNeg]] 3 1 := by
  decide

/-- The sides of the Turaev move `(T5′)`: `(id ⊗ max) · (X₋ ⊗ id)` and `(max ⊗ id) · (id ⊗ X₊)`
have three end points at the bottom and one at the top. -/
theorem isSliced_move_five :
    IsSliced [[.id, .max], [.crossNeg, .id]] 3 1 ∧
      IsSliced [[.max, .id], [.id, .crossPos]] 3 1 := by
  decide

/-- The two sides of the Turaev move `(T0)`, which exchanges the heights of two tangles placed
side by side: for rows `s₁` and `s₂`, the words `(s₁ ⊗ id) · (id ⊗ s₂)` and
`(id ⊗ s₂) · (s₁ ⊗ id)`, with as many vertical strands as needed, are tangle diagrams with the
same numbers of end points. -/
theorem isSliced_move_zero (s₁ s₂ : List Elementary) :
    IsSliced [s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id,
        List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂]
        (simpleEnds s₁ false + simpleEnds s₂ false) (simpleEnds s₁ true + simpleEnds s₂ true) ∧
      IsSliced [List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂,
        s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id]
        (simpleEnds s₁ false + simpleEnds s₂ false) (simpleEnds s₁ true + simpleEnds s₂ true) := by
  simp [IsSliced, simpleEnds_append, simpleEnds_replicate_id]

/-- Two maxima one above the other do not fit together, whatever the numbers of end points. -/
theorem not_isSliced_max_max (b t : ℕ) : ¬ IsSliced [[Elementary.max], [Elementary.max]] b t := by
  simp [IsSliced, simpleEnds, Elementary.ends]

/-- A word is read from the top down: a minimum above a maximum is a tangle diagram with two end
points at the bottom and two at the top and not a link diagram, a maximum above a minimum is a
link diagram, and a maximum alone has two end points at the bottom and none at the top. -/
theorem isSliced_min_max :
    IsSliced [[.min], [.max]] 2 2 ∧ ¬ IsSliced [[.min], [.max]] 0 0 ∧
      ¬ IsSliced [[.max], [.min]] 2 2 ∧ IsSliced [[.max]] 2 0 ∧ ¬ IsSliced [[.max]] 0 2 ∧
      ¬ IsSliced [[.max]] 0 0 := by
  decide

/-- A row under which the next row has too few ends: the closure of a braid with a closing
strand left out. -/
theorem not_isSliced_missing_strand :
    ¬ IsSliced [[.max], [.id, .max, .id], [.crossPos, .id], [.id, .min, .id], [.min]] 0 0 := by
  decide

/-- The product: a word is the product of an upper and a lower word exactly when the bottom of
the upper one has as many end points as the top of the lower one. -/
theorem isSliced_append (w₁ w₂ : List (List Elementary)) (b t : ℕ) :
    IsSliced (w₁ ++ w₂) b t ↔ ∃ m, IsSliced w₁ m t ∧ IsSliced w₂ b m := by
  induction w₁ generalizing t with
  | nil => simp [IsSliced]
  | cons s w ih =>
    simp only [List.cons_append, IsSliced, ih]
    constructor
    · rintro ⟨h1, m, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨h1, m, h2, h3⟩

/-- The numbers of end points at the bottom and at the top of a tangle diagram have the same
parity. -/
theorem IsSliced.parity {w : List (List Elementary)} {b t : ℕ} (h : IsSliced w b t) :
    b % 2 = t % 2 := by
  induction w generalizing t with
  | nil => rw [isSliced_nil] at h; rw [h]
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := h
    rw [ih h2, ← h1, simpleEnds_parity]

/-- A word with at least one row has only one number of end points at the bottom and only one at
the top. -/
theorem IsSliced.unique {w : List (List Elementary)} {b t b' t' : ℕ} (hw : w ≠ [])
    (h : IsSliced w b t) (h' : IsSliced w b' t') : b = b' ∧ t = t' := by
  induction w generalizing t t' with
  | nil => exact absurd rfl hw
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h1', h2'⟩ := h'
    refine ⟨?_, h1.symm.trans h1'⟩
    rcases w with _ | ⟨s', w⟩
    · rw [isSliced_nil] at h2 h2'; rw [h2, h2']
    · exact (ih (List.cons_ne_nil _ _) h2 h2').1

/-- The tensor product: two words with the same number of rows, placed side by side row by row,
form a tangle diagram whose numbers of end points are the sums. -/
theorem IsSliced.zipWith_append {w w' : List (List Elementary)} {b t b' t' : ℕ}
    (hl : w.length = w'.length) (h : IsSliced w b t) (h' : IsSliced w' b' t') :
    IsSliced (List.zipWith (· ++ ·) w w') (b + b') (t + t') := by
  induction w generalizing w' t t' with
  | nil =>
    cases w' with
    | nil => rw [isSliced_nil] at h h'; simp [IsSliced, h, h']
    | cons _ _ => simp at hl
  | cons s w ih =>
    cases w' with
    | nil => simp at hl
    | cons s' w' =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h1', h2'⟩ := h'
      simp only [List.zipWith_cons_cons, IsSliced, simpleEnds_append]
      exact ⟨by rw [h1, h1'], ih (by simpa using hl) h2 h2'⟩

namespace Sliced

/-! ### Following strands -/

/-- The bottom end number `3` of the first row is the top end number `3` of the second row, and
the strand that enters the maximum of the circle at its left end goes on into the minimum, which
it enters at its right end. -/
theorem cross_examples :
    cross (0, false, 3) = (1, true, 3) ∧ cross (1, true, 3) = (0, false, 3) ∧
      next [[.max], [.min]] (0, false, 0) = (1, true, 1) := by decide

/-- The same point seen from the two rows that meet there. -/
theorem cross_cross (j a : ℕ) (b : Bool) : cross (cross (j + 1, b, a)) = (j + 1, b, a) := by
  cases b <;> rfl

/-- The ends of a single crossing lie on the boundary of the picture, and those of a maximum
above a minimum do not. -/
theorem isOuter_examples :
    isOuter [[.crossPos]] (0, false, 0) = true ∧ isOuter [[.crossPos]] (0, true, 1) = true ∧
      isOuter [[.max], [.min]] (0, false, 0) = false ∧
      isOuter [[.max], [.min]] (1, true, 0) = false := by decide

/-- The circle is followed from the left end of its maximum over the maximum and then through
the minimum from right to left, and from the right end of its maximum the other way around.  The
figure-eight curve enters eight pieces, its crossing twice.  The strand of the one-strand tangle
diagram `loop` runs from its bottom end point to its top end point, and each strand of a crossing
from a bottom corner to the opposite top corner. -/
theorem orbit_examples :
    orbit circle (0, false, 0) = [(0, false, 0), (1, true, 1)] ∧
      orbit circle (0, false, 1) = [(0, false, 1), (1, true, 0)] ∧
      orbit kink (0, false, 0) =
        [(0, false, 0), (1, true, 1), (2, true, 2), (1, false, 3), (0, false, 3), (1, true, 2),
          (2, true, 1), (1, false, 0)] ∧
      orbit loop (2, false, 0) =
        [(2, false, 0), (1, false, 0), (0, false, 1), (1, true, 2), (2, true, 2), (1, false, 1),
          (0, false, 0)] ∧
      orbit loop (0, true, 0) =
        [(0, true, 0), (1, true, 0), (2, true, 1), (1, false, 2), (0, false, 2), (1, true, 1),
          (2, true, 0)] ∧
      orbit [[.crossPos]] (0, false, 0) = [(0, false, 0)] ∧
      exit [[.crossPos]] (0, false, 0) = (0, true, 1) ∧
      exit [[.crossPos]] (0, false, 1) = (0, true, 0) := by decide

/-- A component enters every piece on it once and every crossing twice: the trefoil diagram has
`17` pieces, three of them crossings, and its component has `20` entries, all different; the two
components of the Hopf link diagram, with `14` pieces and two crossings, have `10` and `6`
entries, all different. -/
theorem orbit_count :
    (orbit trefoil (0, false, 0)).length = 20 ∧ (orbit trefoil (0, false, 0)).Nodup ∧
      (trefoil.map List.length).sum = 17 ∧
      (orbit hopf (0, false, 0)).length = 10 ∧ (orbit hopf (1, false, 1)).length = 6 ∧
      (orbit hopf (0, false, 0) ++ orbit hopf (1, false, 1)).Nodup ∧
      (hopf.map List.length).sum = 14 := by decide

/-- The ends of the pieces of the circle in reading order; a word has as many ends as `numEnds`
counts, all different; the four ends of the crossing of the figure-eight curve, counterclockwise
from the bottom left, and the eight ends of the two crossings of the Hopf link diagram. -/
theorem allEnds_examples :
    allEnds circle = [(0, false, 0), (0, false, 1), (1, true, 1), (1, true, 0)] ∧
      (allEnds trefoil).length = numEnds trefoil ∧ numEnds trefoil = 40 ∧
      (allEnds trefoil).Nodup ∧
      dartEnds kink = [(1, false, 1), (1, false, 2), (1, true, 2), (1, true, 1)] ∧
      dartEnds hopf = [(2, false, 0), (2, false, 1), (2, true, 1), (2, true, 0), (3, false, 0),
        (3, false, 1), (3, true, 1), (3, true, 0)] ∧
      dartEnds circle = [] := by decide

/-- The circle, the figure-eight curve, the curve with an inner loop, the trefoil diagram and
the curve with three loops have one component; the Hopf link diagram, the two nested circles
and two circles one above the other have two.  The closure of `σ₁ⁿ` has two components for even
`n` and one for odd `n`. -/
theorem leaders_examples :
    leaders circle = [(0, false, 0)] ∧ leaders kink = [(0, false, 0)] ∧
      leaders curl = [(0, false, 0)] ∧ leaders trefoil = [(0, false, 0)] ∧
      leaders chain = [(0, false, 0)] ∧ leaders hopf = [(0, false, 0), (1, false, 1)] ∧
      leaders nested = [(0, false, 0), (1, false, 1)] ∧
      leaders (circle ++ circle) = [(0, false, 0), (2, false, 0)] ∧
      (List.range 5).map (fun n => (leaders ([[.max], [.id, .max, .id]] ++
        List.replicate n [.crossPos, .id, .id] ++ [[.id, .min, .id], [.min]])).length) =
          [2, 1, 2, 1, 2] := by decide

/-! ### Rotation numbers -/

/-- The circle, a maximum above a minimum, run through over its maximum from left to right, that
is clockwise, has rotation number `-1`; run through the other way around, counterclockwise, it
has rotation number `1`. -/
theorem whitneyDegree_round :
    whitneyDegree [[.max], [.min]] (0, false, 0) = -1 ∧
      whitneyDegree [[.max], [.min]] (0, false, 1) = 1 := by
  decide

/-- A zigzag on the circle does not change the rotation number, and each of two nested circles,
run through clockwise, has rotation number `-1`. -/
theorem whitneyDegree_circle :
    whitneyDegree zigzag (0, false, 0) = -1 ∧ whitneyDegree zigzag (0, false, 1) = 1 ∧
      (leaders nested).map (whitneyDegree nested) = [-1, -1] := by
  decide

/-- The two closed curves with one crossing: the figure-eight curve has rotation number `0` in
both directions, and the curve with an inner loop has rotation number `∓ 2`.  The closed curve
with three loops in a row has rotation number `∓ 1`: the two outer loops turn one way and the
middle loop the other way. -/
theorem whitneyDegree_curves :
    whitneyDegree kink (0, false, 0) = 0 ∧ whitneyDegree kink (0, false, 1) = 0 ∧
      whitneyDegree curl (0, false, 0) = -2 ∧ whitneyDegree curl (0, false, 1) = 2 ∧
      whitneyDegree chain (0, false, 0) = -1 ∧ whitneyDegree chain (0, false, 1) = 1 := by
  decide

/-- Along an arc of a tangle diagram the count gives the passages of the tangent through the
direction pointing to the right: one, counterclockwise, along the strand with a loop run through
downwards, and one, clockwise, along the same strand run through upwards. -/
theorem whitneyDegree_loop :
    whitneyDegree loop (0, true, 0) = 1 ∧ whitneyDegree loop (2, false, 0) = -1 := by
  decide

/-- The standard diagram of the trefoil, the closure of a braid on two strands, has rotation
number `∓ 2`, whichever strands pass over; each component of the Hopf link diagram has rotation
number `-1` when run through over its first maximum from left to right.  In general the closure
of the braid `σ₁ⁿ` on two strands is one curve with rotation number `-2` for odd `n` and two
curves with rotation number `-1` each for even `n`. -/
theorem whitneyDegree_closure :
    whitneyDegree trefoil (0, false, 0) = -2 ∧ whitneyDegree trefoil (0, false, 1) = 2 ∧
      whitneyDegree trefoilNeg (0, false, 0) = -2 ∧ whitneyDegree trefoilNeg (0, false, 1) = 2 ∧
      (leaders hopf).map (whitneyDegree hopf) = [-1, -1] ∧
      (List.range 5).map (fun n => (leaders ([[.max], [.id, .max, .id]] ++
        List.replicate n [.crossPos, .id, .id] ++ [[.id, .min, .id], [.min]])).map
          (whitneyDegree ([[.max], [.id, .max, .id]] ++
            List.replicate n [.crossPos, .id, .id] ++ [[.id, .min, .id], [.min]]))) =
        [[-1, -1], [-2], [-1, -1], [-2], [-1, -1]] := by decide

/-- On a closed component the tangent makes twice as many half turns as full turns: the number
of extrema run through counterclockwise minus the number of those run through clockwise is twice
the rotation number.  The strand of the tangle diagram `loop` makes two clockwise half turns on
its way up and two counterclockwise half turns on its way down. -/
theorem rotation_examples :
    (∀ w ∈ [circle, kink, curl, hopf, trefoil, chain, zigzag],
      ∀ g ∈ leaders w, rotation w g = 2 * whitneyDegree w g ∧
        rotation w (g.1, false, g.2.2 + 1) = 2 * whitneyDegree w (g.1, false, g.2.2 + 1)) ∧
      rotation loop (2, false, 0) = -2 ∧ rotation loop (0, true, 0) = 2 := by
  decide

/-! ### Orientations -/

/-- The oriented vertical strands: directed upwards or downwards. -/
theorem isOrientation_id (a b : Bool) : IsOrientation [[Elementary.id]] [[a], [b]] ↔ a = b := by
  revert a b; decide

/-- The oriented crossings: each strand keeps its direction, the one from the bottom left to
the top right and the one from the bottom right to the top left. -/
theorem isOrientation_cross (a b c d : Bool) :
    (IsOrientation [[Elementary.crossPos]] [[a, b], [c, d]] ↔ a = d ∧ b = c) ∧
      (IsOrientation [[Elementary.crossNeg]] [[a, b], [c, d]] ↔ a = d ∧ b = c) := by
  revert a b c d; decide

/-- The crossings with both strands directed upwards are oriented crossings. -/
theorem isOrientation_cross_up :
    IsOrientation [[Elementary.crossPos]] [[true, true], [true, true]] ∧
      IsOrientation [[Elementary.crossNeg]] [[true, true], [true, true]] := by decide

/-- The oriented maxima and minima: run through from left to right or from right to left. -/
theorem isOrientation_max_min (a b : Bool) :
    (IsOrientation [[Elementary.max]] [[], [a, b]] ↔ a ≠ b) ∧
      (IsOrientation [[Elementary.min]] [[a, b], []] ↔ a ≠ b) := by
  revert a b; decide

/-- The empty word is oriented by the directions along one line. -/
theorem isOrientation_nil (o : List (List Bool)) : IsOrientation [] o ↔ ∃ t, o = [t] := by
  rcases o with _ | ⟨t, _ | ⟨b, o⟩⟩ <;> simp [IsOrientation]

/-- A row on top of a word is oriented by the directions along the line above the row, which fit
the row together with those along the line below it, and an orientation of the word below. -/
theorem isOrientation_cons (s : List Elementary) (w : List (List Elementary))
    (o : List (List Bool)) :
    IsOrientation (s :: w) o ↔
      ∃ t b o', o = t :: b :: o' ∧ orientedRow s t b = true ∧ IsOrientation w (b :: o') := by
  rcases o with _ | ⟨t, _ | ⟨b, o⟩⟩ <;> simp [IsOrientation]

/-- The directions that fit a maximum: none at the top, and two opposite ones at the bottom. -/
theorem orientedRow_max (t b : List Bool) :
    orientedRow [Elementary.max] t b = true ↔
      t = [] ∧ (b = [true, false] ∨ b = [false, true]) := by
  rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, b⟩⟩⟩ <;>
    simp [orientedRow]
  revert y₀ y₁
  decide

/-- The directions that fit a minimum: two opposite ones at the top, and none at the bottom. -/
theorem orientedRow_min (t b : List Bool) :
    orientedRow [Elementary.min] t b = true ↔
      b = [] ∧ (t = [true, false] ∨ t = [false, true]) := by
  rcases b with _ | ⟨x, b⟩ <;> rcases t with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, t⟩⟩⟩ <;>
    simp [orientedRow]
  revert y₀ y₁
  decide

/-- The circle has exactly two orientations. -/
theorem isOrientation_circle (o : List (List Bool)) :
    IsOrientation circle o ↔ o = [[], [true, false], []] ∨ o = [[], [false, true], []] := by
  simp only [circle, isOrientation_cons, isOrientation_nil, orientedRow_max, orientedRow_min]
  constructor
  · rintro ⟨t, b, o', rfl, ⟨rfl, hb⟩, t', b', o'', h1, ⟨rfl, -⟩, t'', h2⟩
    simp only [List.cons.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨-, rfl⟩ := h2
    rcases hb with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨[], [true, false], [[]], rfl, ⟨rfl, Or.inl rfl⟩, [true, false], [], [], rfl,
        ⟨rfl, Or.inl rfl⟩, [], rfl⟩
    · exact ⟨[], [false, true], [[]], rfl, ⟨rfl, Or.inr rfl⟩, [false, true], [], [], rfl,
        ⟨rfl, Or.inr rfl⟩, [], rfl⟩

/-- Orientations of the Hopf link diagram, of the trefoil diagram and of the figure-eight
curve. -/
theorem isOrientation_examples :
    IsOrientation hopf hopfUp ∧ IsOrientation hopf hopfMixed ∧
      IsOrientation trefoil trefoilUp ∧ IsOrientation trefoilNeg trefoilUp ∧
      IsOrientation kink kinkDown := by decide

/-- The figure-eight curve has one component and two orientations: the direction `a` at the left
end of its first maximum determines all the others. -/
theorem isOrientation_kink (a b c d e f g h : Bool) :
    IsOrientation kink [[], [a, b, c, d], [e, f, g, h], []] ↔
      b = !a ∧ c = !a ∧ d = a ∧ e = a ∧ f = !a ∧ g = !a ∧ h = a := by
  revert e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The Hopf link diagram has two components and four orientations: the directions `a` and `c`
at the left ends of its two maxima determine all the others. -/
theorem isOrientation_hopf (a b c d p q r s e f g h : Bool) :
    IsOrientation [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [[], [a, b, c, d], [p, q, r, s], [e, f, g, h], []] ↔
      b = !a ∧ d = !c ∧ p = a ∧ q = c ∧ r = !a ∧ s = !c ∧ e = a ∧ f = !a ∧ g = c ∧ h = !c := by
  constructor
  · intro ho
    simp only [IsOrientation, orientedRow, Bool.and_eq_true, Bool.and_true, beq_iff_eq,
      bne_iff_ne, ne_eq, and_true] at ho
    obtain ⟨⟨h₁, h₂⟩, ⟨rfl, ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, ⟨rfl, rfl⟩, rfl⟩, -, -⟩ := ho
    revert h₁ h₂
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rintro ⟨hb, hd, hp, hq, hr, hs, he, hf, hg, hh⟩
    rw [hb, hd, hp, hq, hr, hs, he, hf, hg, hh]
    cases a <;> cases c <;> decide

/-- The oriented Turaev moves `(T4)` and `(T4′)`: each of the two zigzags has exactly two
orientations, that of the strand `id` directed upwards, with the maximum and the minimum run
through from left to right in `(max ⊗ id) · (id ⊗ min)` and from right to left in
`(id ⊗ max) · (min ⊗ id)`, and that of the strand `id*` directed downwards. -/
theorem isOrientation_move_four (a b c d e : Bool) :
    (IsOrientation [[.max, .id], [.id, .min]] [[a], [b, c, d], [e]] ↔
        a = e ∧ b = e ∧ c = !e ∧ d = e) ∧
      (IsOrientation [[.id, .max], [.min, .id]] [[a], [b, c, d], [e]] ↔
        a = e ∧ b = e ∧ c = !e ∧ d = e) := by
  revert a b c d e
  decide

/-- The oriented Turaev moves `(T1)`, `(T2)` and `(T3)`, with all strings directed from the bottom
to the top: the strand with a loop has exactly two orientations, determined by the direction `h`
at its bottom end point, and the sides of `(T2)` and `(T3)` are oriented with all directions
upwards. -/
theorem isOrientation_moves (a b c d e f g h : Bool) :
    (IsOrientation [[.id, .max], [.crossPos, .id], [.id, .min]]
        [[a], [b, c, d], [e, f, g], [h]] ↔
        a = h ∧ b = h ∧ c = h ∧ d = !h ∧ e = h ∧ f = h ∧ g = !h) ∧
      IsOrientation [[.crossPos], [.crossNeg]] [[true, true], [true, true], [true, true]] ∧
      IsOrientation [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]]
        [[true, true, true], [true, true, true], [true, true, true], [true, true, true]] ∧
      IsOrientation [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]]
        [[true, true, true], [true, true, true], [true, true, true], [true, true, true]] := by
  revert e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The oriented Turaev moves `(T5)`, `(T5′)`, `(T6)` and `(T6′)`, with the directions of the
source: the six rows whose product is `id ⊗ id*`, the six rows whose product is `id* ⊗ id`, and
the two ways of turning a crossing of strands directed upwards, `crossPos` or `crossNeg`, into a
crossing of strands directed downwards.  In the first word the directions no longer fit when the
first maximum is run through from left to right. -/
theorem isOrientation_move_five_six :
    IsOrientation [[.max, .id, .id], [.id, .crossNeg, .id], [.id, .id, .min], [.id, .id, .max],
        [.id, .crossPos, .id], [.min, .id, .id]]
        [[true, false], [false, true, true, false], [false, true, true, false], [false, true],
          [false, true, true, false], [false, true, true, false], [true, false]] ∧
      IsOrientation [[.id, .id, .max], [.id, .crossPos, .id], [.min, .id, .id], [.max, .id, .id],
        [.id, .crossNeg, .id], [.id, .id, .min]]
        [[false, true], [false, true, true, false], [false, true, true, false], [true, false],
          [false, true, true, false], [false, true, true, false], [false, true]] ∧
      (∀ x ∈ [Elementary.crossPos, Elementary.crossNeg],
        IsOrientation [[.max, .id, .id], [.id, .max, .id, .id, .id], [.id, .id, x, .id, .id],
            [.id, .id, .id, .min, .id], [.id, .id, .min]]
          [[false, false], [false, true, false, false], [false, false, true, true, false, false],
            [false, false, true, true, false, false], [false, false, true, false],
            [false, false]] ∧
        IsOrientation [[.id, .id, .max], [.id, .id, .id, .max, .id], [.id, .id, x, .id, .id],
            [.id, .min, .id, .id, .id], [.min, .id, .id]]
          [[false, false], [false, false, true, false], [false, false, true, true, false, false],
            [false, false, true, true, false, false], [false, true, false, false],
            [false, false]]) ∧
      ¬ IsOrientation [[.max, .id, .id], [.id, .crossNeg, .id], [.id, .id, .min],
        [.id, .id, .max], [.id, .crossPos, .id], [.min, .id, .id]]
        [[true, false], [true, false, true, false], [false, true, true, false], [false, true],
          [false, true, true, false], [false, true, true, false], [true, false]] := by
  decide

/-- Directions that do not fit: both ends of a maximum directed upwards; a strand that changes
its direction in a vertical piece; a strand that changes its direction in a crossing; one line of
directions too few, and one too many. -/
theorem not_isOrientation_examples :
    ¬ IsOrientation circle [[], [true, true], []] ∧
      ¬ IsOrientation [[.max], [.id, .id], [.min]] [[], [true, false], [false, true], []] ∧
      ¬ IsOrientation kink [[], [true, false, true, false], [true, false, false, true], []] ∧
      ¬ IsOrientation circle [[], [true, false]] ∧
      ¬ IsOrientation circle [[], [true, false], [], []] := by decide

/-- In the Hopf link diagram the two strands of the braid may be directed against each other; in
the trefoil diagram, which has one component, they may not. -/
theorem not_isOrientation_trefoil :
    IsOrientation hopf [[], [true, false], [true, false, true, false], [false, true, true, false],
        [true, false, true, false], [true, false], []] ∧
      ¬ IsOrientation trefoil [[], [true, false], [true, false, true, false],
        [false, true, true, false], [true, false, true, false], [false, true, true, false],
        [false, false], []] ∧
      ¬ IsOrientation trefoil [[], [true, false], [true, false, true, false],
        [false, true, true, false], [true, false, true, false], [false, true, true, false],
        [true, false], []] := by decide

/-- Directions that fit a row give one direction to each end of the row. -/
theorem orientedRow_length : ∀ (s : List Elementary) (t b : List Bool),
    orientedRow s t b = true → t.length = simpleEnds s true ∧ b.length = simpleEnds s false
  | [], [], [], _ => by simp [simpleEnds]
  | [], _ :: _, _, h => by simp [orientedRow] at h
  | [], [], _ :: _, h => by simp [orientedRow] at h
  | e :: s, t, b, h => by
    rw [simpleEnds_cons_eq, simpleEnds_cons_eq]
    cases e with
    | id =>
      rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp [orientedRow] at h
      have := orientedRow_length s t b h.2
      simp [Elementary.ends]; omega
    | crossPos =>
      rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;>
        simp [orientedRow] at h
      have := orientedRow_length s t b h.2
      simp [Elementary.ends]; omega
    | crossNeg =>
      rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;>
        simp [orientedRow] at h
      have := orientedRow_length s t b h.2
      simp [Elementary.ends]; omega
    | max =>
      rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;> simp [orientedRow] at h
      have := orientedRow_length s t b h.2
      simp [Elementary.ends]; omega
    | min =>
      rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> simp [orientedRow] at h
      have := orientedRow_length s t b h.2
      simp [Elementary.ends]; omega

/-- An oriented word has one line of directions more than rows. -/
theorem IsOrientation.length : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    IsOrientation w o → o.length = w.length + 1
  | [], o, h => by
    obtain ⟨t, rfl⟩ := (isOrientation_nil o).1 h
    rfl
  | s :: w, o, h => by
    obtain ⟨t, b, o', rfl, h1, h2⟩ := (isOrientation_cons s w o).1 h
    have := IsOrientation.length h2
    simp only [List.length_cons] at this ⊢
    omega

/-- An oriented word is a sliced tangle diagram, with one end point at the bottom for each
direction on the last line and one at the top for each direction on the first line. -/
theorem IsOrientation.isSliced : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    IsOrientation w o → IsSliced w (o.getLastD []).length (o.headD []).length
  | [], o, h => by
    obtain ⟨t, rfl⟩ := (isOrientation_nil o).1 h
    simp [IsSliced]
  | s :: w, o, h => by
    obtain ⟨t, b, o', rfl, h1, h2⟩ := (isOrientation_cons s w o).1 h
    have h3 := IsOrientation.isSliced h2
    have h4 := orientedRow_length s t b h1
    simp only [List.headD_cons] at h3 ⊢
    refine ⟨h4.1.symm, ?_⟩
    rw [← h4.2]
    simpa [List.getLastD] using h3

/-- The oriented case adds directions to the unoriented one and nothing else: the strands of a
word can be directed exactly when the word is a sliced tangle diagram.  The word of an oriented
diagram is sliced, with the end points that the directions count, and every sliced word has an
orientation. -/
theorem exists_isOrientation_iff (w : List (List Elementary)) :
    (∃ o, IsOrientation w o) ↔ ∃ b t, IsSliced w b t :=
  ⟨fun ⟨_, h⟩ => ⟨_, _, h.isSliced⟩, fun ⟨_, _, h⟩ => exists_isOrientation h⟩

/-- Reversing all directions along both lines does not change whether they fit a row. -/
theorem orientedRow_not : ∀ (s : List Elementary) (t b : List Bool),
    orientedRow s t b = true → orientedRow s (t.map not) (b.map not) = true
  | [], [], [], _ => by simp [orientedRow]
  | [], _ :: _, _, h => by simp [orientedRow] at h
  | [], [], _ :: _, h => by simp [orientedRow] at h
  | e :: s, t, b, h => by
    cases e with
    | id =>
      rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp [orientedRow] at h
      have := orientedRow_not s t b h.2
      simp [orientedRow, h.1, this]
    | crossPos =>
      rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;>
        simp [orientedRow] at h
      have := orientedRow_not s t b h.2
      simp [orientedRow, h.1, this]
    | crossNeg =>
      rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;>
        simp [orientedRow] at h
      have := orientedRow_not s t b h.2
      simp [orientedRow, h.1, this]
    | max =>
      rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;> simp [orientedRow] at h
      have := orientedRow_not s t b h.2
      simp [orientedRow, h.1, this]
    | min =>
      rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> simp [orientedRow] at h
      have := orientedRow_not s t b h.2
      simp [orientedRow, h.1, this]

/-- Reversing the direction of every strand of an oriented word gives an orientation again. -/
theorem IsOrientation.reverse : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    IsOrientation w o → IsOrientation w (o.map (List.map not))
  | [], o, h => by
    obtain ⟨t, rfl⟩ := (isOrientation_nil o).1 h
    exact trivial
  | s :: w, o, h => by
    obtain ⟨t, b, o', rfl, h1, h2⟩ := (isOrientation_cons s w o).1 h
    exact ⟨orientedRow_not s t b h1, IsOrientation.reverse h2⟩

/-- Whether a strand runs in the direction of an orientation: the strand that enters the
maximum of the circle at its left end runs along the orientation in which the left side of the
circle is directed upwards, and against the other one.  The components of an oriented diagram are
followed in the direction of the orientation: for the braid orientation of the Hopf link diagram
both are followed over their first maximum from left to right, and after reversing the inner
component that one is followed from right to left. -/
theorem strands_examples :
    along [[], [true, false], []] (0, false, 0) = true ∧
      along [[], [false, true], []] (0, false, 0) = false ∧
      along [[], [true, false], []] (1, true, 0) = false ∧
      along [[], [true, false], []] (1, true, 1) = true ∧
      (strands hopf hopfUp).map List.head? = [some (0, false, 0), some (1, false, 1)] ∧
      (strands hopf hopfMixed).map List.head? = [some (0, false, 0), some (1, false, 2)] ∧
      (strands hopf (hopfUp.map (List.map not))).map List.head? =
        [some (0, false, 1), some (1, false, 2)] ∧
      (∀ l ∈ strands hopf hopfMixed, ∀ g ∈ l, along hopfMixed g = true) ∧
      (∀ l ∈ strands trefoil trefoilUp, ∀ g ∈ l, along trefoilUp g = true) ∧
      (∀ l ∈ strands kink kinkDown, ∀ g ∈ l, along kinkDown g = true) := by decide

/-- The rotation numbers of the components of the oriented Hopf link diagram: both `-1` for the
braid orientation, `-1` and `1` after reversing the inner component, both `1` after reversing
both. -/
theorem whitneyDegree_strands :
    (strands hopf hopfUp).map (fun l => whitneyDegree hopf (l.headD (0, false, 0))) = [-1, -1] ∧
      (strands hopf hopfMixed).map (fun l => whitneyDegree hopf (l.headD (0, false, 0))) =
        [-1, 1] ∧
      (strands hopf (hopfUp.map (List.map not))).map
        (fun l => whitneyDegree hopf (l.headD (0, false, 0))) = [1, 1] := by decide

/-- A crossing `crossPos` with both strands directed upwards, or both downwards, is positive,
with the strands directed against each other it is negative, and for `crossNeg` it is the other
way around.  The closure of `σ₁³` with the crossings `crossPos` is a diagram of the right-handed
trefoil: its three crossings are positive, for both orientations; with the crossings `crossNeg`
all three are negative. -/
theorem signs_examples :
    signs [[.crossPos]] [[true, true], [true, true]] = [1] ∧
      signs [[.crossPos]] [[false, false], [false, false]] = [1] ∧
      signs [[.crossPos]] [[true, false], [false, true]] = [-1] ∧
      signs [[.crossNeg]] [[true, true], [true, true]] = [-1] ∧
      signs [[.crossNeg]] [[false, true], [true, false]] = [1] ∧
      signs trefoil trefoilUp = [1, 1, 1] ∧
      signs trefoil (trefoilUp.map (List.map not)) = [1, 1, 1] ∧
      signs trefoilNeg trefoilUp = [-1, -1, -1] := by decide

/-- The crossings of the Hopf link diagram are positive when the two strands of the braid are
directed alike and negative when they are directed against each other, so that the linking number
of the two components, half the writhe, is `1` or `-1`.  The trefoil diagrams have writhe `3`
and `-3`, the figure-eight curve with its crossing `crossPos` has writhe `1` for both
orientations, and the circle has writhe `0`. -/
theorem writhe_examples :
    writhe hopf hopfUp = 2 ∧ writhe hopf hopfMixed = -2 ∧
      writhe hopf (hopfUp.map (List.map not)) = 2 ∧
      writhe hopf (hopfMixed.map (List.map not)) = -2 ∧
      writhe trefoil trefoilUp = 3 ∧ writhe trefoilNeg trefoilUp = -3 ∧ writhe kink kinkDown = 1 ∧
      writhe kink (kinkDown.map (List.map not)) = 1 ∧
      writhe circle [[], [true, false], []] = 0 := by decide

/-! ### The crossings met along a strand -/

/-- The strand of the one-strand tangle diagram `(id ⊗ max) · (X₊ ⊗ id) · (id ⊗ min)`, followed
upwards from its bottom end point, passes over at the crossing and, after two clockwise half
turns, under; with the crossing `X₋` it passes under and then over. -/
theorem passages_loop :
    passages [[.id, .max], [.crossPos, .id], [.id, .min]] (2, false, 0) =
        [(0, true, 0), (0, false, -2)] ∧
      passages [[.id, .max], [.crossNeg, .id], [.id, .min]] (2, false, 0) =
        [(0, false, 0), (0, true, -2)] := by decide

/-- At `crossPos` the strand from the bottom left to the top right passes over, in whichever
direction it is run through, and the other strand passes under; at `crossNeg` the strand from
the bottom right to the top left passes over. -/
theorem passages_cross :
    passages [[.crossPos]] (0, false, 0) = [(0, true, 0)] ∧
      passages [[.crossPos]] (0, true, 1) = [(0, true, 0)] ∧
      passages [[.crossPos]] (0, false, 1) = [(0, false, 0)] ∧
      passages [[.crossPos]] (0, true, 0) = [(0, false, 0)] ∧
      passages [[.crossNeg]] (0, false, 1) = [(0, true, 0)] ∧
      passages [[.crossNeg]] (0, true, 0) = [(0, true, 0)] ∧
      passages [[.crossNeg]] (0, false, 0) = [(0, false, 0)] ∧
      passages [[.crossNeg]] (0, true, 1) = [(0, false, 0)] := by
  decide

/-- The strand of a crossing that is entered at an end point passes over there exactly when
`Elementary.over` says so at that end point. -/
theorem passages_eq_over (e : Elementary) (he : e.isCross = true) (b : Bool) (a : ℕ)
    (ha : a < 2) : passages [[e]] (0, b, a) = [(0, e.over (b, a), 0)] := by
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl <;> cases e <;> cases b <;> simp_all [Elementary.isCross] <;> decide

/-- In `X₊ · X₋`, one side of the second Turaev move, one strand passes under at both crossings
and the other one over at both, so that they can be pulled apart. -/
theorem passages_move_two :
    passages [[.crossPos], [.crossNeg]] (1, false, 0) = [(1, false, 0), (0, false, 0)] ∧
      passages [[.crossPos], [.crossNeg]] (1, false, 1) = [(1, true, 0), (0, true, 0)] := by
  decide

/-- On both sides of the third Turaev move the strand from the bottom left passes over twice and
the strand from the bottom right under twice; the middle one passes under one of them and over
the other, and meets them in one order on one side and in the other order on the other side. -/
theorem passages_move_three :
    ((passages [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] (2, false, 0)).map
        (fun p => p.2.1) = [true, true]) ∧
      ((passages [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] (2, false, 0)).map
        (fun p => p.2.1) = [true, true]) ∧
      ((passages [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] (2, false, 1)).map
        (fun p => p.2.1) = [false, true]) ∧
      ((passages [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] (2, false, 1)).map
        (fun p => p.2.1) = [true, false]) ∧
      ((passages [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] (2, false, 2)).map
        (fun p => p.2.1) = [false, false]) ∧
      ((passages [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] (2, false, 2)).map
        (fun p => p.2.1) = [false, false]) := by
  decide

/-- The figure-eight curve, followed over its left maximum from left to right, meets its crossing
first on the strand that passes under, after one clockwise half turn, and then on the strand that
passes over, after a clockwise and two counterclockwise half turns.  The strand of the tangle
diagram `loop`, followed downwards, passes under and, after two counterclockwise half turns,
over.  A diagram without crossings has no passages. -/
theorem passages_one_crossing :
    passages kink (0, false, 0) = [(0, false, -1), (0, true, 1)] ∧
      passages kink (0, false, 1) = [(0, true, 2), (0, false, 0)] ∧
      passages loop (0, true, 0) = [(0, false, 0), (0, true, 2)] ∧
      passages circle (0, false, 0) = [] ∧
      (leaders nested).map (passages nested) = [[], []] := by decide

/-- Along the trefoil diagram the three crossings are met in the order `2, 1, 0, 2, 1, 0`, and
the strand passes over and under in turn: the diagram is alternating.  Changing the crossings
exchanges over and under and nothing else.  Of the two components of the Hopf link diagram the
first meets the crossings `1` and `0`, passing over and then under, and the second meets them
passing under and then over. -/
theorem passages_closure :
    passages trefoil (0, false, 0) =
        [(2, true, -2), (1, false, -2), (0, true, -2), (2, false, -4), (1, true, -4),
          (0, false, -4)] ∧
      passages trefoil (0, false, 1) =
        [(0, false, 1), (1, true, 1), (2, false, 1), (0, true, 3), (1, false, 3),
          (2, true, 3)] ∧
      passages trefoilNeg (0, false, 0) =
        (passages trefoil (0, false, 0)).map (fun p => (p.1, !p.2.1, p.2.2)) ∧
      (leaders hopf).map (passages hopf) =
        [[(1, true, -2), (0, false, -2)], [(1, false, -2), (0, true, -2)]] := by decide

/-- Every crossing is met twice along the components of a link diagram, once on the strand that
passes over and once on the strand that passes under. -/
theorem passages_perm :
    ∀ w ∈ [kink, curl, hopf, trefoil, trefoilNeg, chain],
      (((leaders w).flatMap (passages w)).map fun p => (p.1, p.2.1)).Perm
        ((List.range ((dartEnds w).length / 4)).flatMap fun c => [(c, true), (c, false)]) := by
  decide

/-- The half turns counted at a passage tell the direction of the strand there: the count is
even exactly when the strand runs through the crossing upwards, as it does where it starts, in
front of its first maximum. -/
theorem passages_parity :
    ∀ w ∈ [kink, curl, hopf, trefoil, chain], ∀ g ∈ leaders w,
      (passages w g).map (fun p => decide (p.2.2 % 2 = 0)) =
        ((orbit w g).filter (isCrossEnd w)).map fun x => !x.2.1 := by
  decide

/-- The figure-eight knot diagram has writhe `0` as a sliced diagram, and rotation number
`-3`. -/
theorem figureEight_values :
    IsSliced figureEight 0 0 ∧ IsOrientation figureEight figureEightUp ∧
      signs figureEight figureEightUp = [1, -1, 1, -1] ∧
      whitneyDegree figureEight (0, false, 0) = -3 ∧
      (passages figureEight (0, false, 0)).map (fun p => p.2.1) =
        [true, false, true, false, true, false, true, false] := by decide

/-! ### The granny knot, the square knot, the Whitehead link and the Borromean rings -/

namespace Example

/-- The closure of the braid `σ₁³ σ₂³` on three strands: a diagram of the granny knot. -/
def granny : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.id, .id, .max, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.crossPos, .id, .id, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossPos, .id, .id, .id],
    [.id, .crossPos, .id, .id, .id], [.id, .crossPos, .id, .id, .id],
    [.id, .id, .min, .id, .id], [.id, .min, .id], [.min]]

/-- The closure of the braid `σ₁³ σ₂⁻³` on three strands: a diagram of the square knot. -/
def square : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.id, .id, .max, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.crossPos, .id, .id, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.id, .crossNeg, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.id, .id, .min, .id, .id], [.id, .min, .id], [.min]]

/-- The closure of the braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻²` on three strands: a diagram of the Whitehead
link. -/
def whitehead : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.id, .id, .max, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.id, .crossNeg, .id, .id, .id],
    [.id, .id, .min, .id, .id], [.id, .min, .id], [.min]]

/-- The closure of the braid `(σ₁ σ₂⁻¹)³` on three strands: a diagram of the Borromean rings. -/
def borromean : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.id, .id, .max, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.crossPos, .id, .id, .id, .id], [.id, .crossNeg, .id, .id, .id],
    [.id, .id, .min, .id, .id], [.id, .min, .id], [.min]]

/-- The braid orientation of the closure of a braid with `n` crossings on three strands: the
three strands of the braid are directed upwards and the three strands that close it downwards. -/
def braidUp (n : ℕ) : List (List Bool) :=
  [[], [true, false], [true, true, false, false]] ++
    List.replicate (n + 1) [true, true, true, false, false, false] ++
    [[true, true, false, false], [true, false], []]

/-- The sum of the local writhes of the crossings of the oriented sliced link diagram `w` at
which both the component followed from `g` and the component followed from `g'` pass: for two
different components, twice their linking number. -/
def crossingSum (w : List (List Elementary)) (o : List (List Bool)) (g g' : ℕ × Bool × ℕ) : ℤ :=
  ((((passages w g).map fun p => p.1).filter fun c =>
    decide (c ∈ (passages w g').map fun p => p.1)).map fun c => (signs w o).getD c 0).sum

end Example

/-- The closures of the braids `σ₁³ σ₂³`, `σ₁³ σ₂⁻³`, `σ₁ σ₂⁻¹ σ₁ σ₂⁻²` and `(σ₁ σ₂⁻¹)³` on three
strands are sliced link diagrams: of the granny knot and of the square knot, with one component,
of the Whitehead link, with two, and of the Borromean rings, with three. -/
theorem isSliced_standard_links :
    (∀ w ∈ [granny, square, whitehead, borromean], IsSliced w 0 0) ∧
      [granny, square, whitehead, borromean].map (fun w => (leaders w).length) =
        [1, 1, 2, 3] := by decide +kernel

/-- The braid orientation is an orientation of each of the four diagrams.  The granny knot
diagram, made of two right-handed trefoils, has writhe `6`; the square knot diagram, made of a
right-handed and a left-handed trefoil, has writhe `0`; the Whitehead link diagram has writhe `-1`
and the Borromean rings diagram has writhe `0`. -/
theorem isOrientation_standard_links :
    IsOrientation granny (braidUp 6) ∧ IsOrientation square (braidUp 6) ∧
      IsOrientation whitehead (braidUp 5) ∧ IsOrientation borromean (braidUp 6) ∧
      writhe granny (braidUp 6) = 6 ∧ writhe square (braidUp 6) = 0 ∧
      writhe whitehead (braidUp 5) = -1 ∧ writhe borromean (braidUp 6) = 0 := by decide +kernel

/-- The local writhes of the crossings of the four diagrams, in reading order: the crossings
`crossPos` of a braid directed upwards are positive and the crossings `crossNeg` are negative. -/
theorem signs_standard_links :
    signs granny (braidUp 6) = [1, 1, 1, 1, 1, 1] ∧
      signs square (braidUp 6) = [1, 1, 1, -1, -1, -1] ∧
      signs whitehead (braidUp 5) = [1, -1, 1, -1, -1] ∧
      signs borromean (braidUp 6) = [1, -1, 1, -1, 1, -1] := by decide +kernel

/-- Linking numbers.  The two components of the Whitehead link diagram, and any two of the three
components of the Borromean rings diagram, have linking number `0`: the local writhes of the
crossings at which both pass cancel.  The two components of the Hopf link diagram have linking
number `1` for the braid orientation and `-1` after reversing one of them. -/
theorem crossingSum_standard_links :
    (∀ g ∈ leaders whitehead, ∀ g' ∈ leaders whitehead, g ≠ g' →
        crossingSum whitehead (braidUp 5) g g' = 0) ∧
      (∀ g ∈ leaders borromean, ∀ g' ∈ leaders borromean, g ≠ g' →
        crossingSum borromean (braidUp 6) g g' = 0) ∧
      (∀ g ∈ leaders hopf, ∀ g' ∈ leaders hopf, g ≠ g' → crossingSum hopf hopfUp g g' = 2) ∧
      (∀ g ∈ leaders hopf, ∀ g' ∈ leaders hopf, g ≠ g' →
        crossingSum hopf hopfMixed g g' = -2) := by decide +kernel

/-- Along the square knot diagram over- and undercrossings alternate; along this diagram of the
granny knot, the closure of `σ₁³ σ₂³`, they do not. -/
theorem passages_granny_square :
    (passages square (0, false, 0)).map (fun p => p.2.1) =
        [true, false, true, false, true, false, true, false, true, false, true, false] ∧
      (passages granny (0, false, 0)).map (fun p => p.2.1) =
        [true, false, true, true, false, true, false, true, false, false, true, false] := by
  decide +kernel

/-- The crossings met along the components of the Whitehead link diagram and of the Borromean
rings diagram, by their numbers in reading order, and whether the component passes over: the
diagrams are alternating; in the Whitehead link diagram the first component crosses itself once,
at the crossing `1`, and meets the second component at the four other crossings; in the Borromean
rings diagram no component crosses itself and any two components meet at two crossings. -/
theorem passages_whitehead_borromean :
    (leaders whitehead).map (fun g => (passages whitehead g).map fun p => p.1) =
        [[2, 1, 4, 3, 1, 0], [4, 3, 2, 0]] ∧
      (leaders whitehead).map (fun g => (passages whitehead g).map fun p => p.2.1) =
        [[true, false, true, false, true, false], [false, true, false, true]] ∧
      (leaders borromean).map (fun g => (passages borromean g).map fun p => p.1) =
        [[4, 3, 1, 0], [5, 3, 2, 0], [5, 4, 2, 1]] ∧
      (leaders borromean).map (fun g => (passages borromean g).map fun p => p.2.1) =
        [[true, false, true, false], [false, true, false, true], [true, false, true, false]] := by
  decide +kernel

end Sliced

end Diagram

/-! ## The code of a sliced link diagram -/

namespace Diagram

namespace Sliced

open Diagram.Sliced.Example PD

namespace Example

/-- The closure of the braid `σ₁⁻²` on two strands: `hopf` with both crossings changed. -/
def hopfNeg : List (List Elementary) :=
  [[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.crossNeg, .id, .id], [.id, .min, .id],
    [.min]]

end Example

/-! ### Standard diagrams -/

/-- The figure-eight curve has one crossing.  With the crossing `crossPos` the strand from the
bottom left to the top right, through the darts `0` and `2`, passes over, and with the crossing
`crossNeg` it passes under. -/
theorem toPD_isOver :
    (toPD [[.max, .max], [.id, .crossPos, .id], [.min, .min]]).numCrossings = 1 ∧
      (∀ c, (toPD [[.max, .max], [.id, .crossPos, .id], [.min, .min]]).isOver (c, 0) = true) ∧
      (toPD [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]).numCrossings = 1 ∧
      ∀ c, (toPD [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]).isOver (c, 0) = false := by
  rw [toPD_eq]
  decide

/-- In the diagram drawn by the figure-eight curve with either crossing, the strand through the
darts `0` and `2` of the crossing, its bottom left and top right end points, is the overcrossing
exactly when `Elementary.over` says so at the bottom left end point of the piece, and the strand
through the darts `1` and `3` exactly when it says so at the bottom right end point. -/
theorem toPD_isOver_eq_over (e : Elementary) (he : e.isCross = true) :
    ∀ c, (toPD [[.max, .max], [.id, e, .id], [.min, .min]]).isOver (c, 0) = e.over (false, 0) ∧
      (toPD [[.max, .max], [.id, e, .id], [.min, .min]]).isOver (c, 1) = e.over (false, 1) := by
  rw [toPD_eq]
  cases e <;> simp_all [Elementary.isCross] <;> decide

/-- The closure of `σ₁³`, with the crossings `crossPos`, draws the standard diagram of the
right-handed trefoil: the same crossings, arcs and overcrossing strands. -/
theorem toPD_trefoil : toPD trefoil = Diagram.Example.trefoilRight := by
  rw [toPD_eq]
  exact codeList_injective (by decide)

/-- With the crossings `crossNeg` it draws the standard diagram of the left-handed trefoil, which
is the mirror image of the former. -/
theorem toPD_trefoilNeg :
    toPD trefoilNeg = Diagram.Example.trefoilLeft ∧ toPD trefoilNeg = (toPD trefoil).mirror := by
  rw [toPD_eq]
  exact ⟨codeList_injective (by decide), codeList_injective (by decide)⟩

/-- The closure of `σ₁⁻²` draws the standard diagram of the Hopf link. -/
theorem toPD_hopfNeg : toPD hopfNeg = Diagram.Example.hopf := by
  rw [toPD_eq]
  exact codeList_injective (by decide)

/-- The closure of `σ₁²` draws the standard diagram of the Hopf link with its dart labels turned
by a quarter turn at one crossing and by three quarter turns at the other. -/
theorem toPD_hopf_iso : (toPD hopf).Iso Diagram.Example.hopf := by
  rw [toPD_eq]
  exact ⟨by decide, finCongr (by decide), fun c => if c.val = 0 then 1 else 3, by decide,
    by decide⟩

/-- The figure-eight curve with its crossing `crossPos` draws the diagram of the unknot with one
positive crossing, with the dart labels turned by a quarter turn. -/
theorem toPD_kink_iso : (toPD kink).Iso Diagram.Example.kink := by
  rw [toPD_eq]
  exact ⟨by decide, finCongr (by decide), fun _ => 1, by decide, by decide⟩

/-- On the sphere the curve with an inner loop is the figure-eight curve: the two words draw the
same diagram, with the arcs `0 — 3` and `1 — 2` at its crossing. -/
theorem toPD_curl :
    toPD curl = toPD kink ∧ (toPD kink).codeList = [1, 3, 2, 1, 0, 0] := by
  rw [toPD_eq]
  exact ⟨codeList_injective (by decide), by decide⟩

/-- The closure of `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` draws the standard diagram of the figure-eight knot, up to
exchanging two crossings and turning the dart labels at two crossings. -/
theorem toPD_figureEight_iso : (toPD figureEight).Iso Diagram.Example.figureEight := by
  rw [toPD_eq]
  exact ⟨by decide,
    (finCongr (by decide : _ = 4)).trans (Equiv.swap (1 : Fin 4) (2 : Fin 4)),
    fun c => if c.val % 2 = 0 then 3 else 0, by decide, by decide⟩

/-- The crossings of the figure-eight knot diagram in reading order are `crossPos`, `crossNeg`,
`crossPos`, `crossNeg`, and the overcrossing strand at each of them is recorded accordingly. -/
theorem toPD_figureEight_oddOver :
    (List.finRange (toPD figureEight).numCrossings).map (toPD figureEight).oddOver =
      [false, true, false, true] := by
  rw [toPD_eq]
  decide

/-- The closure of `σ₁ σ₂⁻¹ σ₁ σ₂⁻²` draws the standard diagram of the Whitehead link, up to
exchanging two crossings and turning the dart labels. -/
theorem toPD_whitehead_iso : (toPD whitehead).Iso Diagram.Example.whitehead := by
  rw [toPD_eq]
  exact ⟨by decide,
    (finCongr (by decide : _ = 5)).trans (Equiv.swap (3 : Fin 5) (4 : Fin 5)),
    fun c => if c.val = 0 then 1 else if c.val = 1 then 2 else if c.val = 2 then 3
      else if c.val = 3 then 2 else 0, by decide, by decide⟩

/-- Mirror images.  The trefoil diagram is not its own mirror image, even after a relabelling.
The diagrams of the figure-eight knot and of the square knot are: a half turn of the picture,
which reverses the reading order of the crossings and turns the dart labels by a half turn,
carries each to its mirror image. -/
theorem toPD_mirror_iso :
    ¬ (toPD trefoil).Iso (toPD trefoil).mirror ∧
      (toPD figureEight).Iso (toPD figureEight).mirror ∧
      (toPD square).Iso (toPD square).mirror := by
  rw [toPD_eq]
  exact ⟨by decide +kernel,
    ⟨rfl, (Fin.revPerm : Equiv.Perm (PD.Crossing _)), fun _ => 2, by decide +kernel,
      by decide +kernel⟩,
    ⟨rfl, (Fin.revPerm : Equiv.Perm (PD.Crossing _)), fun _ => 2, by decide +kernel,
      by decide +kernel⟩⟩

/-- The diagram of the Borromean rings is carried to its mirror image by a half turn of the
picture as well. -/
theorem toPD_borromean_mirror_iso : (toPD borromean).Iso (toPD borromean).mirror := by
  rw [toPD_eq]
  exact ⟨rfl, (Fin.revPerm : Equiv.Perm (PD.Crossing _)), fun _ => 2, by decide +kernel,
    by decide +kernel⟩

/-- The diagrams drawn for the granny knot, the square knot, the Whitehead link and the Borromean
rings have six, six, five and six crossings and no components free of crossings.  The diagram of
the Borromean rings is planar, with three components. -/
theorem toPD_standard_links :
    (∀ w ∈ [granny, square, whitehead, borromean], (toPD w).loops = 0) ∧
      [granny, square, whitehead, borromean].map (fun w => (toPD w).numCrossings) =
        [6, 6, 5, 6] ∧
      (toPD borromean).numComponentsB = 3 ∧ (toPD borromean).IsPlanar := by
  rw [toPD_eq]
  decide +kernel

/-- The overcrossing strands of the granny knot, square knot and Borromean rings diagrams are
recorded crossing by crossing, `crossNeg` as `true`: the two diagrams of connected sums of
trefoils differ in the second trefoil only. -/
theorem toPD_standard_links_oddOver :
    (List.finRange (toPD granny).numCrossings).map (toPD granny).oddOver =
        [false, false, false, false, false, false] ∧
      (List.finRange (toPD square).numCrossings).map (toPD square).oddOver =
        [false, false, false, true, true, true] ∧
      (List.finRange (toPD borromean).numCrossings).map (toPD borromean).oddOver =
        [false, true, false, true, false, true] := by
  rw [toPD_eq]
  decide +kernel

/-! ### Diagrams without crossings, and heights -/

/-- The circle draws the diagram of the unknot without crossings, two nested circles and two
circles one above the other draw the diagram of the unlink with two components, and a zigzag does
not change the diagram. -/
theorem toPD_circle :
    toPD circle = Diagram.Example.unknot ∧ toPD nested = Diagram.Example.unlink 2 ∧
      toPD (circle ++ circle) = Diagram.Example.unlink 2 ∧ toPD zigzag = toPD circle := by
  rw [toPD_eq]
  exact ⟨codeList_injective (by decide), codeList_injective (by decide),
    codeList_injective (by decide), codeList_injective (by decide)⟩

/-- The heights of the extrema do not matter: the figure-eight curve with its two maxima in one
row and with its two maxima in two rows draw the same diagram. -/
theorem toPD_kink_heights :
    toPD [[.max], [.max, .id, .id], [.id, .crossPos, .id], [.min, .min]] = toPD kink := by
  rw [toPD_eq]
  exact codeList_injective (by decide)

/-- Pieces side by side: two circles side by side draw the same diagram as two circles one above
the other, and a circle on the left of the curve `max · X₊ · min`, with its maximum in the row of
the crossing, draws the same diagram as the circle above that curve, with one crossing and one
component without crossings. -/
theorem toPD_beside :
    toPD [[.max, .max], [.min, .min]] = toPD (circle ++ circle) ∧
      toPD [[.max], [.max, .crossPos], [.min, .min]] =
        toPD (circle ++ [[.max], [.crossPos], [.min]]) ∧
      (toPD [[.max], [.max, .crossPos], [.min, .min]]).numCrossings = 1 ∧
      (toPD [[.max], [.max, .crossPos], [.min, .min]]).loops = 1 := by
  rw [toPD_eq]
  exact ⟨codeList_injective (by decide), codeList_injective (by decide), by decide, by decide⟩

/-- The fifth Turaev moves on closed diagrams: a crossing pushed over a maximum is turned by a
quarter turn, which exchanges `crossPos` and `crossNeg`.  The two sides of each move draw the same
diagram up to the labels of the darts, and the words with the crossing not exchanged draw a
different diagram. -/
theorem toPD_move_five :
    (toPD [[.max], [.id, .id, .max], [.id, .crossPos, .id], [.id, .min, .id], [.min]]).Iso
        (toPD [[.max], [.id, .max, .id], [.id, .id, .crossNeg], [.id, .min, .id], [.min]]) ∧
      ¬ (toPD [[.max], [.id, .id, .max], [.id, .crossPos, .id], [.id, .min, .id], [.min]]).Iso
        (toPD [[.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id], [.min]]) ∧
      (toPD [[.max], [.id, .id, .max], [.id, .crossNeg, .id], [.id, .min, .id], [.min]]).Iso
        (toPD [[.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id], [.min]]) ∧
      ¬ (toPD [[.max], [.id, .id, .max], [.id, .crossNeg, .id], [.id, .min, .id], [.min]]).Iso
        (toPD [[.max], [.id, .max, .id], [.id, .id, .crossNeg], [.id, .min, .id], [.min]]) := by
  rw [toPD_eq]
  decide +kernel

/-- The figure-eight curve turned by a quarter turn, with its loops above and below the crossing,
draws the same diagram when its crossing is written `crossNeg` and a different one when it is
written `crossPos`: which strand passes over is read from the picture, not from the letter. -/
theorem toPD_quarter_turn :
    (toPD kink).Iso (toPD [[.max], [.crossNeg], [.min]]) ∧
      ¬ (toPD kink).Iso (toPD [[.max], [.crossPos], [.min]]) := by
  rw [toPD_eq]
  decide +kernel

/-! ### Planarity and components -/

/-- The diagrams drawn by sliced link diagrams are planar. -/
theorem isPlanar_toPD :
    ∀ w ∈ [circle, kink, curl, hopf, trefoil, trefoilNeg, nested, chain, figureEight],
      (toPD w).IsPlanar := by
  rw [toPD_eq]
  decide +kernel

/-- The diagram drawn by a word has as many components as the word, and the components without
crossings are those of the word. -/
theorem numComponents_toPD :
    (∀ w ∈ [circle, kink, curl, hopf, trefoil, nested, chain, figureEight, circle ++ hopf],
      (toPD w).numComponentsB = (leaders w).length) ∧
      (toPD (circle ++ hopf)).loops = 1 ∧ (toPD (circle ++ hopf)).numCrossings = 2 ∧
      (toPD (circle ++ hopf)).numComponentsB = 3 := by
  rw [toPD_eq]
  decide +kernel

/-- The number of crossings of the diagram is the number of crossings of the word. -/
theorem numCrossings_toPD :
    ∀ w ∈ [circle, kink, curl, hopf, trefoil, nested, chain, figureEight, circle ++ hopf],
      (toPD w).numCrossings = (w.map fun s => (s.filter Elementary.isCross).length).sum := by
  rw [toPD_eq]
  decide +kernel

/-! ### Words that are not link diagrams -/

/-- A tangle diagram with end points, in which some strand does not come back to a crossing,
gives the empty diagram. -/
theorem toPD_tangle :
    toPD [[.crossPos]] = Diagram.Example.empty ∧ toPD loop = Diagram.Example.empty ∧
      toPD [[.max, .max], [.id, .crossPos, .id]] = Diagram.Example.empty :=
  ⟨codeList_injective (by decide), codeList_injective (by decide),
    codeList_injective (by decide)⟩

/-- A word that is not a sliced link diagram gives the empty diagram. -/
theorem toPD_of_not_isSliced {w : List (List Elementary)} (hw : ¬ IsSliced w 0 0) :
    toPD w = Diagram.Example.empty := by
  rw [toPD, dif_neg fun h => hw h.1]
  exact codeList_injective (by decide)

/-- This is so even if the strands that leave the crossings of the word come back to crossings
and pair the darts in a planar way: a closed curve with one crossing beside a vertical strand,
and the figure-eight curve above a row that does not fit it, give the empty diagram. -/
theorem toPD_not_closed :
    IsPlanarPairing (edgeFun [[.max, .id], [.crossPos, .id], [.min, .id]]) ∧
      (toPD [[.max, .id], [.crossPos, .id], [.min, .id]]).numCrossings = 0 ∧
      IsPlanarPairing (edgeFun [[.max, .max], [.id, .crossPos, .id], [.min, .min], [.id]]) ∧
      (toPD [[.max, .max], [.id, .crossPos, .id], [.min, .min], [.id]]).numCrossings = 0 := by
  decide

end Sliced

/-! ### The arcs of a sliced link diagram pair the darts of its crossings -/


/-- An end of a row belongs to one of its pieces. -/
theorem exists_split_of_lt_simpleEnds : ∀ (s : List Elementary) (side : Bool) (a : ℕ),
    a < simpleEnds s side → ∃ s₁ e s₂ loc, s = s₁ ++ e :: s₂ ∧ loc < e.ends side ∧
      a = simpleEnds s₁ side + loc
  | [], side, a, h => by simp [simpleEnds] at h
  | e :: s, side, a, h => by
    rw [simpleEnds_cons] at h
    by_cases ha : a < e.ends side
    · exact ⟨[], e, s, a, rfl, ha, by simp [simpleEnds]⟩
    · obtain ⟨s₁, e', s₂, loc, rfl, hloc, hloc'⟩ :=
        exists_split_of_lt_simpleEnds s side (a - e.ends side) (by omega)
      exact ⟨e :: s₁, e', s₂, loc, rfl, hloc, by rw [simpleEnds_cons]; omega⟩

/-- An end of a piece of a row is an end of the row. -/
theorem lt_simpleEnds_of_split (s₁ s₂ : List Elementary) (e : Elementary) (side : Bool) (loc : ℕ)
    (hloc : loc < e.ends side) : simpleEnds s₁ side + loc < simpleEnds (s₁ ++ e :: s₂) side := by
  rw [simpleEnds_append, simpleEnds_cons]
  omega

namespace Sliced

/-- The ends listed in `allEnds w` are the ends of the rows of the word. -/
theorem mem_allEnds {w : List (List Elementary)} {g : ℕ × Bool × ℕ} :
    g ∈ allEnds w ↔ g.1 < w.length ∧ g.2.2 < simpleEnds (layer w g.1) g.2.1 := by
  obtain ⟨j, side, a⟩ := g
  simp only [allEnds, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j', hj', k, hk, hg⟩
    obtain ⟨side', loc, hloc, hg⟩ := mem_pieceEnds.mp hg
    simp only [Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    refine ⟨hj', ?_⟩
    have h := eq_take_append_getD_cons_drop hk
    show simpleEnds ((layer w j).take k) side + loc < simpleEnds (layer w j) side
    conv_rhs => rw [h]
    exact lt_simpleEnds_of_split _ _ _ _ _ hloc
  · rintro ⟨hj, ha⟩
    obtain ⟨s₁, e, s₂, loc, hs, hloc, rfl⟩ := exists_split_of_lt_simpleEnds _ _ _ ha
    refine ⟨j, hj, s₁.length, by simp [hs], ?_⟩
    have h1 : (layer w j).getD s₁.length Elementary.id = e := by simp [hs]
    have h2 : (layer w j).take s₁.length = s₁ := by simp [hs]
    rw [h1, h2]
    exact mem_pieceEnds.mpr ⟨side, loc, hloc, rfl⟩

/-- The ends of a piece are different from each other. -/
theorem nodup_pieceEnds (j : ℕ) (e : Elementary) (t b : ℕ) : (pieceEnds j e t b).Nodup := by
  cases e <;> simp [pieceEnds, Elementary.ends, List.range_succ]

/-- No end is listed twice in `allEnds w`. -/
theorem nodup_allEnds (w : List (List Elementary)) : (allEnds w).Nodup := by
  rw [allEnds, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, List.nodup_range.pairwise_of_forall_ne fun j _ j' _ hne => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => nodup_pieceEnds _ _ _ _,
      List.nodup_range.pairwise_of_forall_ne fun k hk k' hk' hne => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    intro g hg hg'
    obtain ⟨-, a, ha⟩ := pieceAt_of_mem_pieceEnds
      (eq_take_append_getD_cons_drop (List.mem_range.mp hk)) hg
    obtain ⟨-, a', ha'⟩ := pieceAt_of_mem_pieceEnds
      (eq_take_append_getD_cons_drop (List.mem_range.mp hk')) hg'
    rw [ha] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq, List.length_take] at ha'
    have h1 := List.mem_range.mp hk
    have h2 := List.mem_range.mp hk'
    omega
  · rw [Function.onFun, List.disjoint_left]
    intro g hg hg'
    obtain ⟨k, hk, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨k', hk', hg'⟩ := List.mem_flatMap.mp hg'
    have h := (pieceAt_of_mem_pieceEnds
      (eq_take_append_getD_cons_drop (List.mem_range.mp hk)) hg).1
    have h' := (pieceAt_of_mem_pieceEnds
      (eq_take_append_getD_cons_drop (List.mem_range.mp hk')) hg').1
    exact hne (h.symm.trans h')

/-- The strand that enters a piece at an end of the word leaves it at an end of the word. -/
theorem exit_mem_allEnds {w : List (List Elementary)} {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) :
    exit w g ∈ allEnds w := by
  rw [mem_allEnds] at hg ⊢
  exact ⟨hg.1, simpleThrough_lt _ hg.2⟩

/-- Following a strand of a piece back from its second end returns to its first end. -/
theorem exit_exit {w : List (List Elementary)} {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) :
    exit w (exit w g) = g := by
  rw [mem_allEnds] at hg
  obtain ⟨j, x⟩ := g
  show (j, simpleThrough (layer w j) (simpleThrough (layer w j) x)) = (j, x)
  rw [simpleThrough_simpleThrough _ hg.2]

/-- The two ends of a strand of a piece are different. -/
theorem exit_ne {w : List (List Elementary)} {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) :
    exit w g ≠ g := by
  rw [mem_allEnds] at hg
  obtain ⟨j, x⟩ := g
  intro h
  exact simpleThrough_ne _ hg.2 (Prod.mk.inj h).2

/-- The two ends of a strand of a piece belong to the same piece: both are ends of a crossing, or
neither is. -/
theorem isCrossEnd_exit {w : List (List Elementary)} {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) :
    isCrossEnd w (exit w g) = isCrossEnd w g := by
  rw [mem_allEnds] at hg
  obtain ⟨j, side, a⟩ := g
  obtain ⟨hj, ha⟩ := hg
  have hj : j < w.length := hj
  have ha : a < simpleEnds (layer w j) side := ha
  obtain ⟨s₁, e, s₂, loc, hs, hloc, rfl⟩ := exists_split_of_lt_simpleEnds _ _ _ ha
  have hrow : w[j]? = some (s₁ ++ e :: s₂) := by
    rw [List.getElem?_eq_getElem hj, ← hs]
    simp [layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hloc' := Elementary.through_lt (e := e) (x := (side, loc)) hloc
  rw [exit_eq w j s₁ s₂ e hrow side loc hloc, isCrossEnd, isCrossEnd,
    pieceAt_eq w j s₁ s₂ e hrow _ _ hloc', pieceAt_eq w j s₁ s₂ e hrow side loc hloc]

end Sliced

/-- In a sliced diagram the first row has `t` ends at the top. -/
theorem IsSliced.top {w : List (List Elementary)} {b t : ℕ} (h : IsSliced w b t)
    (hw : 0 < w.length) : simpleEnds (Sliced.layer w 0) true = t := by
  cases w with
  | nil => simp at hw
  | cons s w => exact h.1

/-- In a sliced diagram the last row has `b` ends at the bottom. -/
theorem IsSliced.bottom {w : List (List Elementary)} {b t : ℕ} (h : IsSliced w b t)
    (hw : 0 < w.length) : simpleEnds (Sliced.layer w (w.length - 1)) false = b := by
  induction w generalizing t with
  | nil => simp at hw
  | cons s w ih =>
    cases w with
    | nil =>
      have h2 : b = simpleEnds s false := h.2
      simp [Sliced.layer, h2]
    | cons s' w =>
      have := ih h.2 (by simp)
      simpa [Sliced.layer] using this

/-- In a sliced diagram consecutive rows fit: the bottom of a row has as many ends as the top of
the next row. -/
theorem IsSliced.middle {w : List (List Elementary)} {b t : ℕ} (h : IsSliced w b t) {j : ℕ}
    (hj : j + 1 < w.length) :
    simpleEnds (Sliced.layer w j) false = simpleEnds (Sliced.layer w (j + 1)) true := by
  induction w generalizing t j with
  | nil => simp at hj
  | cons s w ih =>
    cases j with
    | zero =>
      have := IsSliced.top h.2 (by simpa using hj)
      simpa [Sliced.layer] using this.symm
    | succ j =>
      have := ih h.2 (j := j) (by simpa using hj)
      simpa [Sliced.layer] using this

namespace Sliced

/-- In a sliced link diagram every end of a piece is also an end of a piece of a neighbouring
row. -/
theorem cross_mem_allEnds {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) : cross g ∈ allEnds w := by
  rw [mem_allEnds] at hg ⊢
  obtain ⟨j, side, a⟩ := g
  obtain ⟨hj, ha⟩ := hg
  have hj : j < w.length := hj
  cases side with
  | true =>
    have ha : a < simpleEnds (layer w j) true := ha
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [hw.top hj] at ha
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hm := hw.middle (j := i) hj
    show i + 1 - 1 < w.length ∧ a < simpleEnds (layer w (i + 1 - 1)) false
    rw [Nat.add_sub_cancel, hm]
    exact ⟨by omega, ha⟩
  | false =>
    have ha : a < simpleEnds (layer w j) false := ha
    have hj1 : j + 1 < w.length := by
      by_contra hlast
      have hjl : j = w.length - 1 := by omega
      rw [hjl, hw.bottom (by omega)] at ha
      omega
    have hm := hw.middle hj1
    show j + 1 < w.length ∧ a < simpleEnds (layer w (j + 1)) true
    rw [← hm]
    exact ⟨hj1, ha⟩

/-- Seen from the neighbouring row and back, an end of a sliced link diagram is the same end. -/
theorem cross_cross_of_mem {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) : cross (cross g) = g := by
  rw [mem_allEnds] at hg
  obtain ⟨j, side, a⟩ := g
  obtain ⟨hj, ha⟩ := hg
  have hj : j < w.length := hj
  cases side with
  | true =>
    have ha : a < simpleEnds (layer w j) true := ha
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [hw.top hj] at ha
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    simp [cross]
  | false => simp [cross]

/-- An end and the same point seen from the neighbouring row are different ends. -/
theorem cross_ne (g : ℕ × Bool × ℕ) : cross g ≠ g := by
  obtain ⟨j, side, a⟩ := g
  cases side <;> simp [cross]

/-- Following a strand of a sliced link diagram never leaves the ends of the word. -/
theorem next_mem_allEnds {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) : next w g ∈ allEnds w :=
  cross_mem_allEnds hw (exit_mem_allEnds hg)

/-- Two strands of a sliced link diagram that enter pieces at different ends go on to different
ends. -/
theorem next_injOn {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g g' : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) (hg' : g' ∈ allEnds w)
    (h : next w g = next w g') : g = g' := by
  have h1 : exit w g = exit w g' := by
    rw [← cross_cross_of_mem hw (exit_mem_allEnds hg),
      ← cross_cross_of_mem hw (exit_mem_allEnds hg')]
    exact congrArg cross h
  rw [← exit_exit hg, ← exit_exit hg', h1]

/-- Following a strand of a sliced link diagram through any number of pieces never leaves the
ends of the word. -/
theorem iterate_next_mem {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) (i : ℕ) : (next w)^[i] g ∈ allEnds w := by
  induction i with
  | zero => exact hg
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact next_mem_allEnds hw ih

/-- Two strands of a sliced link diagram that arrive at the same end after the same number of
pieces started at the same end. -/
theorem iterate_next_cancel {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g g' : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) (hg' : g' ∈ allEnds w) :
    ∀ i, (next w)^[i] g = (next w)^[i] g' → g = g'
  | 0, h => h
  | i + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact iterate_next_cancel hw hg hg' i
      (next_injOn hw (iterate_next_mem hw hg i) (iterate_next_mem hw hg' i) h)

/-- Every strand of a sliced link diagram closes up: followed from an end of a piece it comes
back to that end after at most as many pieces as the word has ends. -/
theorem exists_iterate_next_eq {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) :
    ∃ p, 0 < p ∧ p ≤ (allEnds w).length ∧ (next w)^[p] g = g := by
  classical
  have key : ∀ i j, i < j → j ≤ (allEnds w).length → (next w)^[i] g = (next w)^[j] g →
      ∃ p, 0 < p ∧ p ≤ (allEnds w).length ∧ (next w)^[p] g = g := by
    intro i j hij hj h
    refine ⟨j - i, by omega, by omega, ?_⟩
    have hj' : j = i + (j - i) := by omega
    rw [hj', Function.iterate_add_apply] at h
    exact (iterate_next_cancel hw hg (iterate_next_mem hw hg _) i h).symm
  have hmaps : ∀ i ∈ Finset.range ((allEnds w).length + 1),
      (next w)^[i] g ∈ (allEnds w).toFinset := fun i _ =>
    List.mem_toFinset.mpr (iterate_next_mem hw hg i)
  have hcard : (allEnds w).toFinset.card < (Finset.range ((allEnds w).length + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (List.toFinset_card_le _)
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h (by omega) heq
  · exact key j i h (by omega) heq.symm

/-- The strand followed from `g` enters a crossing for the first time after `k` pieces: then
`walk` stops there, if it may pass more than `k` pieces. -/
theorem walk_eq_iterate (w : List (List Elementary)) :
    ∀ (l : List (ℕ × Bool × ℕ)) (g : ℕ × Bool × ℕ) (k : ℕ), k < l.length →
      (∀ i < k, isCrossEnd w ((next w)^[i] g) = false) →
      isCrossEnd w ((next w)^[k] g) = true → walk w l g = (next w)^[k] g
  | [], _, _, hk, _, _ => by simp at hk
  | _ :: l, g, 0, _, _, h => by
    have h' : isCrossEnd w g = true := h
    simp [walk, h']
  | _ :: l, g, k + 1, hk, hlt, h => by
    have h0 : isCrossEnd w g = false := hlt 0 (Nat.succ_pos k)
    rw [walk, h0, if_neg (by simp), Function.iterate_succ_apply]
    refine walk_eq_iterate w l (next w g) k (by simpa using hk) (fun i hi => ?_) ?_
    · have := hlt (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    · rwa [Function.iterate_succ_apply] at h

/-- A strand of a sliced link diagram that leaves a crossing reaches a crossing: followed from
the neighbour of an end `d` of a crossing, the strand enters a crossing for the first time after
`k` pieces, with `k` smaller than the number of ends of the word, and `walk` stops there. -/
theorem exists_walk_eq {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {d : ℕ × Bool × ℕ} (hd : d ∈ dartEnds w) :
    ∃ k, k < (allEnds w).length ∧ (∀ i < k, isCrossEnd w ((next w)^[i] (cross d)) = false) ∧
      isCrossEnd w ((next w)^[k] (cross d)) = true ∧
      walk w (allEnds w) (cross d) = (next w)^[k] (cross d) := by
  obtain ⟨hd, hdc⟩ := List.mem_filter.mp hd
  have hg := cross_mem_allEnds hw hd
  obtain ⟨p, hp0, hpN, hp⟩ := exists_iterate_next_eq hw hg
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have key : (next w)^[q] (cross d) = exit w d := by
    apply next_injOn hw (iterate_next_mem hw hg q) (exit_mem_allEnds hd)
    rw [← Function.iterate_succ_apply' (next w), hp]
    show cross d = cross (exit w (exit w d))
    rw [exit_exit hd]
  have hex : ∃ k, isCrossEnd w ((next w)^[k] (cross d)) = true :=
    ⟨q, by rw [key, isCrossEnd_exit hd]; exact hdc⟩
  classical
  have hk := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, isCrossEnd w ((next w)^[i] (cross d)) = false := fun i hi => by
    simpa using Nat.find_min hex hi
  have hle : Nat.find hex ≤ q := Nat.find_min' hex (by rw [key, isCrossEnd_exit hd]; exact hdc)
  exact ⟨Nat.find hex, by omega, hmin, hk, walk_eq_iterate w _ _ _ (by omega) hmin hk⟩

/-- A strand followed backwards: the ends passed on the way back from the `k`-th piece are the
other ends of the strands of the pieces passed on the way there. -/
theorem iterate_next_cross_iterate {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) (k : ℕ) :
    ∀ i, i < k → (next w)^[i] (cross ((next w)^[k] g)) = exit w ((next w)^[k - 1 - i] g)
  | 0, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_zero, id, Function.iterate_succ_apply']
    show cross (cross (exit w ((next w)^[m] g))) = exit w ((next w)^[m + 1 - 1 - 0] g)
    rw [cross_cross_of_mem hw (exit_mem_allEnds (iterate_next_mem hw hg m))]
    rfl
  | i + 1, hk => by
    rw [Function.iterate_succ_apply', iterate_next_cross_iterate hw hg k i (by omega)]
    show cross (exit w (exit w ((next w)^[k - 1 - i] g))) = exit w ((next w)^[k - 1 - (i + 1)] g)
    rw [exit_exit (iterate_next_mem hw hg _)]
    obtain ⟨m, hm⟩ : ∃ m, k - 1 - i = m + 1 := ⟨k - 1 - i - 1, by omega⟩
    have hm' : k - 1 - (i + 1) = m := by omega
    rw [hm, hm', Function.iterate_succ_apply']
    show cross (cross (exit w ((next w)^[m] g))) = _
    rw [cross_cross_of_mem hw (exit_mem_allEnds (iterate_next_mem hw hg m))]

/-- A strand followed backwards through `k` pieces arrives where it started. -/
theorem iterate_next_cross_iterate_self {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : g ∈ allEnds w) (k : ℕ) :
    (next w)^[k] (cross ((next w)^[k] g)) = cross g := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Function.iterate_succ_apply', iterate_next_cross_iterate hw hg (k + 1) k (by omega)]
    show cross (exit w (exit w ((next w)^[k + 1 - 1 - k] g))) = cross g
    rw [exit_exit (iterate_next_mem hw hg _)]
    simp

/-- The strand that leaves a crossing of a sliced link diagram arrives at an end of a crossing. -/
theorem walk_cross_mem {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {d : ℕ × Bool × ℕ} (hd : d ∈ dartEnds w) : walk w (allEnds w) (cross d) ∈ dartEnds w := by
  obtain ⟨k, -, -, hk, hwalk⟩ := exists_walk_eq hw hd
  rw [hwalk]
  exact List.mem_filter.mpr
    ⟨iterate_next_mem hw (cross_mem_allEnds hw (List.mem_filter.mp hd).1) k, hk⟩

/-- The arcs of a sliced link diagram pair the ends of its crossings: the strand that leaves a
crossing at the end `d` arrives at an end from which the strand followed back arrives at `d`. -/
theorem walk_cross_walk_cross {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {d : ℕ × Bool × ℕ} (hd : d ∈ dartEnds w) :
    walk w (allEnds w) (cross (walk w (allEnds w) (cross d))) = d := by
  obtain ⟨k, hkN, hmin, hk, hwalk⟩ := exists_walk_eq hw hd
  obtain ⟨hd, hdc⟩ := List.mem_filter.mp hd
  have hg := cross_mem_allEnds hw hd
  have hself := iterate_next_cross_iterate_self hw hg k
  rw [cross_cross_of_mem hw hd] at hself
  rw [hwalk]
  refine (walk_eq_iterate w _ _ k hkN (fun i hi => ?_) (by rw [hself]; exact hdc)).trans hself
  rw [iterate_next_cross_iterate hw hg k i hi, isCrossEnd_exit (iterate_next_mem hw hg _)]
  exact hmin _ (by omega)

/-- An arc of a sliced link diagram has two different ends. -/
theorem walk_cross_ne {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {d : ℕ × Bool × ℕ} (hd : d ∈ dartEnds w) : walk w (allEnds w) (cross d) ≠ d := by
  obtain ⟨k, hkN, hmin, hk, hwalk⟩ := exists_walk_eq hw hd
  obtain ⟨hd, hdc⟩ := List.mem_filter.mp hd
  have hg := cross_mem_allEnds hw hd
  rw [hwalk]
  intro h
  have hrev := iterate_next_cross_iterate hw hg k
  rw [h] at hrev
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · cases m with
    | zero => exact cross_ne d h
    | succ m =>
      have h1 := hrev (m + 1) (by omega)
      have h2 : 2 * (m + 1) - 1 - (m + 1) = m := by omega
      rw [h2, Function.iterate_succ_apply'] at h1
      exact cross_ne (exit w ((next w)^[m] (cross d))) h1
  · have h1 := hrev m (by omega)
    have h2 : 2 * m + 1 - 1 - m = m := by omega
    rw [h2] at h1
    exact exit_ne (iterate_next_mem hw hg m) h1.symm

/-- No end of a crossing is listed twice in `dartEnds w`. -/
theorem nodup_dartEnds (w : List (List Elementary)) : (dartEnds w).Nodup :=
  (nodup_allEnds w).filter _

/-- The entry of `dartEnds w` at a place of the list. -/
theorem getD_dartEnds {w : List (List Elementary)} {D : ℕ} (hD : D < (dartEnds w).length) :
    (dartEnds w).getD D (0, false, 0) = (dartEnds w)[D] := by
  simp [List.getD_eq_getElem?_getD, hD]

/-- The arc that leaves a crossing of a sliced link diagram at a dart arrives at a dart. -/
theorem edgeIdx_lt {w : List (List Elementary)} (hw : IsSliced w 0 0) {D : ℕ}
    (hD : D < (dartEnds w).length) : edgeIdx w D < (dartEnds w).length := by
  rw [edgeIdx, getD_dartEnds hD]
  exact List.idxOf_lt_length_of_mem (walk_cross_mem hw (List.getElem_mem hD))

/-- The dart at which an arc arrives is the end at which the strand followed from its first dart
stops. -/
theorem getElem_edgeIdx {w : List (List Elementary)} (hw : IsSliced w 0 0) {D : ℕ}
    (hD : D < (dartEnds w).length) :
    (dartEnds w)[edgeIdx w D]'(edgeIdx_lt hw hD) =
      walk w (allEnds w) (cross (dartEnds w)[D]) := by
  have h := edgeIdx_lt hw hD
  simp only [edgeIdx, getD_dartEnds hD] at h ⊢
  exact List.getElem_idxOf h

/-- The arc followed back from its second dart arrives at its first dart. -/
theorem edgeIdx_edgeIdx {w : List (List Elementary)} (hw : IsSliced w 0 0) {D : ℕ}
    (hD : D < (dartEnds w).length) : edgeIdx w (edgeIdx w D) = D := by
  have h := edgeIdx_lt hw hD
  conv_lhs => rw [edgeIdx, getD_dartEnds h, getElem_edgeIdx hw hD,
    walk_cross_walk_cross hw (List.getElem_mem hD)]
  exact (nodup_dartEnds w).idxOf_getElem D hD

/-- The two darts of an arc are different. -/
theorem edgeIdx_ne {w : List (List Elementary)} (hw : IsSliced w 0 0) {D : ℕ}
    (hD : D < (dartEnds w).length) : edgeIdx w D ≠ D := by
  intro h
  have h1 := getElem_edgeIdx hw hD
  have h2 : (dartEnds w)[edgeIdx w D]'(edgeIdx_lt hw hD) = (dartEnds w)[D] := by
    congr 1
  exact walk_cross_ne hw (List.getElem_mem hD) (h1.symm.trans h2)

/-- The list `dartEnds w` has four entries for each crossing. -/
theorem four_mul_length_dartEnds_div (w : List (List Elementary)) :
    4 * ((dartEnds w).length / 4) = (dartEnds w).length := by
  rw [length_dartEnds]
  omega

/-- The arc map of a sliced link diagram on the darts of its crossings, read on the numbers of
the darts in the list `dartEnds w`. -/
theorem edgeFun_spec {w : List (List Elementary)} (hw : IsSliced w 0 0)
    (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    4 * (edgeFun w d).1.val + ZMod.val (edgeFun w d).2 =
      edgeIdx w (4 * d.1.val + ZMod.val d.2) := by
  have h4 := four_mul_length_dartEnds_div w
  have hd1 := d.1.isLt
  have hd2 := ZMod.val_lt d.2
  have hE := edgeIdx_lt hw (D := 4 * d.1.val + ZMod.val d.2) (by omega)
  have h1 : (edgeFun w d).1.val = edgeIdx w (4 * d.1.val + ZMod.val d.2) / 4 %
      ((dartEnds w).length / 4) := rfl
  have h2 : ZMod.val (edgeFun w d).2 = edgeIdx w (4 * d.1.val + ZMod.val d.2) % 4 :=
    ZMod.val_natCast 4 _
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A dart is determined by its number in the list `dartEnds w`. -/
theorem edgeFun_ext {w : List (List Elementary)} {d d' : Fin ((dartEnds w).length / 4) × ZMod 4}
    (h : 4 * d.1.val + ZMod.val d.2 = 4 * d'.1.val + ZMod.val d'.2) : d = d' := by
  have hd2 := ZMod.val_lt d.2
  have hd2' := ZMod.val_lt d'.2
  exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 4 (by omega))

/-- The arcs of a sliced link diagram pair the darts of its crossings. -/
theorem edgeFun_edgeFun {w : List (List Elementary)} (hw : IsSliced w 0 0)
    (d : Fin ((dartEnds w).length / 4) × ZMod 4) : edgeFun w (edgeFun w d) = d := by
  have h4 := four_mul_length_dartEnds_div w
  have hd1 := d.1.isLt
  have hd2 := ZMod.val_lt d.2
  apply edgeFun_ext
  rw [edgeFun_spec hw, edgeFun_spec hw, edgeIdx_edgeIdx hw (by omega)]

/-- No arc of a sliced link diagram joins a dart to itself. -/
theorem edgeFun_ne {w : List (List Elementary)} (hw : IsSliced w 0 0)
    (d : Fin ((dartEnds w).length / 4) × ZMod 4) : edgeFun w d ≠ d := by
  have h4 := four_mul_length_dartEnds_div w
  have hd1 := d.1.isLt
  have hd2 := ZMod.val_lt d.2
  intro h
  have h1 := edgeFun_spec hw d
  rw [h] at h1
  exact edgeIdx_ne hw (by omega) h1.symm

/-- The diagram of a sliced link diagram has the crossings of the word: the value of `toPD` is
not the empty diagram of the words that are not sliced link diagrams. -/
theorem numCrossings_toPD_of_isSliced {w : List (List Elementary)} (hw : IsSliced w 0 0) :
    (toPD w).numCrossings = (w.map fun s => s.countP Elementary.isCross).sum := by
  rw [toPD, dif_pos ⟨hw, edgeFun_edgeFun hw, edgeFun_ne hw,
    edgeFun_edgeFun hw, faceCount_edgeFun hw _ (edgeFun_ne hw)⟩]
  show (dartEnds w).length / 4 = _
  rw [length_dartEnds]
  omega

/-- In a sliced link diagram the arcs are a planar pairing of the darts: they pair the darts and
satisfy Euler's formula for the sphere.  With `edgeFun_edgeFun` and `edgeFun_ne`, the conditions
that `toPD` asks of the arcs hold in every sliced link diagram. -/
theorem isPlanarPairing_edgeFun {w : List (List Elementary)} (hw : IsSliced w 0 0) :
    IsPlanarPairing (edgeFun w) :=
  ⟨edgeFun_edgeFun hw, faceCount_edgeFun hw _ (edgeFun_ne hw)⟩

/-- The diagram of a sliced link diagram has the arcs that are read off the word: it is never
the empty diagram that the other words get by default. -/
theorem edge_toPD_of_isSliced {w : List (List Elementary)} (hw : IsSliced w 0 0) :
    (⟨(toPD w).numCrossings, (toPD w).edge⟩ : Σ n : ℕ, (Fin n × ZMod 4 → Fin n × ZMod 4)) =
      ⟨(dartEnds w).length / 4, edgeFun w⟩ := by
  rw [toPD, dif_pos ⟨hw, edgeFun_edgeFun hw, edgeFun_ne hw, isPlanarPairing_edgeFun hw⟩]

end Sliced

end Diagram
