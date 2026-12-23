/-
States on all lines with a corner at every crossing.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Glue
import Canon.Lemmas.BorderedKnot.Regions.Converse
import Canon.Lemmas.BorderedKnot.Regions.Pieces

/-!
# Families of states

A family of states of the lines and a list of corners fit the rows above a line when every piece
there is a partial Kauffman state; equivalently every slab region there receives one, by its load
or by a corner.  In a family the outer intervals are free, and the corners determine the states.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.rowGood_iff`: rows and loads.
* `BorderedKnot.MarkedSlicedDiagram.IsFamily.outer`: the outer intervals are free.
* `BorderedKnot.MarkedSlicedDiagram.IsFullFamily.eq_of_corners`: the corners determine a family.
-/

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions BorderedKnot.StateSum Finset

variable (D : MarkedSlicedDiagram)

/-- The number of crossings above the row `j`. -/
def crossIndex (j : ℕ) : ℕ :=
  ((List.range j).filter fun i => (pieceKind (Sliced.layer D.word i)).isCross).length

/-- The corner that a list of corners chooses at the row `j`. -/
def cornerAt (q : List Corner) (j : ℕ) : Corner := q.getD (D.crossIndex j) .north

/-- Whether the region `n` of the slab `j` holds the chosen corner. -/
def cornerInd (q : List Corner) (j n : ℕ) : ℕ :=
  if (piece D.word j).isCross ∧ n = cornerNode (place D.word j) (D.cornerAt q j) then 1 else 0

/-- The states above and below the row `j` and the chosen corner form a partial Kauffman state. -/
def RowGood (q : List Corner) (x : ℕ → Finset ℕ) (j : ℕ) : Prop :=
  match piece D.word j with
  | .id => False
  | .crossPos | .crossNeg =>
    (D.cornerAt q j).Fits (place D.word j + 1) (x j) ∧
      (D.cornerAt q j).lowerState (place D.word j + 1) (x j) = x (j + 1)
  | .max =>
    IsAllowedBelowMax (lineCount D.word j) (place D.word j + 1) (x (j + 1)) ∧
      ((x (j + 1)).erase (place D.word j + 1)).image (mergeInterval (place D.word j + 1)) = x j
  | .min =>
    IsPreferred (lineCount D.word j) (place D.word j + 1) (x j) ∧
      ((x j).erase (if place D.word j + 1 + 1 ∈ x j then place D.word j + 1 + 1
        else place D.word j + 1 - 1)).image (mergeInterval (place D.word j + 1)) = x (j + 1)

/-- States of the lines down to the line `j` with the corners at the crossings above it. -/
structure IsFamily (j : ℕ) (q : List Corner) (x : ℕ → Finset ℕ) : Prop where
  start : x 0 = ∅
  bound : ∀ i ≤ j, x i ⊆ range (lineCount D.word i + 1)
  length : q.length = D.crossIndex j
  good : ∀ i < j, D.RowGood q x i

/-- States of all lines, with the marked interval alone above the last row. -/
structure IsFullFamily (q : List Corner) (x : ℕ → Finset ℕ) : Prop where
  family : D.IsFamily (D.word.length - 1) q x
  middle : x (D.word.length - 1) = {1}
  finish : x D.word.length = ∅

/-- **A row is a partial Kauffman state when each of its slab regions receives one.** -/
theorem rowGood_iff {q : List Corner} {x : ℕ → Finset ℕ} {j : ℕ} (hj : j < D.word.length)
    (h₀ : x j ⊆ range (lineCount D.word j + 1))
    (h₁ : x (j + 1) ⊆ range (lineCount D.word (j + 1) + 1)) :
    D.RowGood q x j ↔
      ∀ n < slabCount D.word j, rowLoad D.word x j n + D.cornerInd q j n = 1 := by
  obtain ⟨r, h⟩ := D.isRowDiagram.shape hj
  have ht : lineCount D.word j = _ := h.top
  have hb : lineCount D.word (j + 1) = _ := h.bottom
  have hne := h.ne_id
  rw [slabCount_eq h]
  set p := turnAt (Sliced.layer D.word j) with hp
  unfold RowGood rowLoad cornerInd
  rw [show place D.word j = p from rfl, show piece D.word j = turnPiece (Sliced.layer D.word j)
    from rfl, show simpleEnds (Sliced.layer D.word j) true = lineCount D.word j from rfl,
    show simpleEnds (Sliced.layer D.word (j + 1)) true = lineCount D.word (j + 1) from rfl]
  cases he : turnPiece (Sliced.layer D.word j) <;> rw [he] at ht hb hne <;>
    simp only [ne_eq, not_true] at hne <;>
    simp only [Elementary.ends, nodeCount, Elementary.isCross, Bool.false_eq_true, false_and,
      true_and, if_false, Nat.add_zero] at ht hb ⊢
  case crossPos | crossNeg =>
    rw [show lineCount D.word (j + 1) = lineCount D.word j by omega] at h₁ ⊢
    refine (crossing_load_iff rfl (by omega) h₀ h₁ _).symm.trans
      ⟨fun k n hn => k n (by omega), fun k n hn => k n (by omega)⟩
  case max =>
    rw [show lineCount D.word (j + 1) = lineCount D.word j + 2 by omega] at h₁ ⊢
    constructor
    · rintro ⟨ha, hy⟩ n hn
      rw [← hy]
      exact maximum_load (by omega) ha n (by omega)
    · exact fun k => maximum_of_load (by omega) h₀ h₁ fun n hn => k n (by omega)
  case min =>
    rw [show lineCount D.word (j + 1) = lineCount D.word j - 2 by omega] at h₁ ⊢
    constructor
    · rintro ⟨ha, hy⟩ n hn
      rw [← hy]
      exact minimum_load (by omega) ha n (by omega)
    · exact fun k => minimum_of_load (by omega) h₀ h₁ fun n hn => k n (by omega)

variable {D}

/-- Each slab region above the line of a family receives one. -/
theorem IsFamily.load_eq {j : ℕ} {q : List Corner} {x : ℕ → Finset ℕ} (hx : D.IsFamily j q x)
    {i : ℕ} (hi : i < j) (hiw : i < D.word.length) {n : ℕ} (hn : n < slabCount D.word i) :
    rowLoad D.word x i n + D.cornerInd q i n = 1 :=
  (D.rowGood_iff hiw (hx.bound i hi.le) (hx.bound (i + 1) hi)).1 (hx.good i hi) n hn

/-- **The outer intervals of a family are free.** -/
theorem IsFamily.outer {j : ℕ} {q : List Corner} {x : ℕ → Finset ℕ} (hx : D.IsFamily j q x)
    (hj : j ≤ D.word.length) {i : ℕ} (hi : i ≤ j) :
    0 ∉ x i ∧ lineCount D.word i ∉ x i := by
  induction i with
  | zero => simp [hx.start]
  | succ i ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨⟨t₀, b₀⟩, hR⟩ := node_outer D.isRowDiagram (show i < D.word.length by omega)
    have key : ∀ a b, a ≤ lineCount D.word i → b ≤ lineCount D.word (i + 1) →
        topNode (piece D.word i) (place D.word i) a = botNode (piece D.word i) (place D.word i) b →
        a ∉ x i → b ∉ x (i + 1) := by
      intro a b ha hb hab hax hbx
      have hload := hx.load_eq (show i < j by omega) (by omega)
        ((node_lt_slabCount D.isRowDiagram (show i < D.word.length by omega) a).1 ha)
      unfold rowLoad load at hload
      have k₁ : 1 ≤ ((range (lineCount D.word i + 1)).filter fun a' =>
          topNode (piece D.word i) (place D.word i) a' =
            topNode (piece D.word i) (place D.word i) a ∧ a' ∉ x i).card :=
        card_pos.2 ⟨a, mem_filter.2 ⟨mem_range.2 (by omega), rfl, hax⟩⟩
      have k₂ : 1 ≤ ((range (lineCount D.word (i + 1) + 1)).filter fun b' =>
          botNode (piece D.word i) (place D.word i) b' =
            topNode (piece D.word i) (place D.word i) a ∧ b' ∈ x (i + 1)).card :=
        card_pos.2 ⟨b, mem_filter.2 ⟨mem_range.2 (by omega), hab.symm, hbx⟩⟩
      unfold lineCount at k₁ k₂
      omega
    exact ⟨key 0 0 (Nat.zero_le _) (Nat.zero_le _) (t₀.trans b₀.symm) h₁,
      key _ _ le_rfl le_rfl hR h₂⟩

/-- The regions of the last slab. -/
theorem slabCount_last : slabCount D.word (D.word.length - 1) = 2 := by
  have hd := D.isRowDiagram
  have := hd.two_le
  obtain ⟨r, h⟩ := hd.shape (show D.word.length - 1 < D.word.length by omega)
  obtain ⟨h₁, h₂, h₃⟩ := last_row hd
  unfold slabCount
  rw [h₁, h₂, show simpleEnds (Sliced.layer D.word (D.word.length - 1)) true = 2 from h₃]
  rfl

/-- The loads at the last slab of a full family. -/
theorem IsFullFamily.load_last {q : List Corner} {x : ℕ → Finset ℕ} (hx : D.IsFullFamily q x) :
    rowLoad D.word x (D.word.length - 1) 0 = 2 ∧ rowLoad D.word x (D.word.length - 1) 1 = 0 := by
  have := D.isRowDiagram.two_le
  obtain ⟨h₁, h₂, h₃⟩ := last_row D.isRowDiagram
  unfold rowLoad
  rw [h₁, h₂, show simpleEnds (Sliced.layer D.word (D.word.length - 1)) true = 2 from h₃,
    show D.word.length - 1 + 1 = D.word.length by omega,
    show simpleEnds (Sliced.layer D.word D.word.length) true = 0 from lineCount_length _,
    hx.middle, hx.finish]
  decide

/-- **The corners determine a full family.** -/
theorem IsFullFamily.eq_of_corners {q : List Corner} {x x' : ℕ → Finset ℕ}
    (hx : D.IsFullFamily q x) (hx' : D.IsFullFamily q x') {i : ℕ} (hi : i ≤ D.word.length - 1) :
    x i = x' i := by
  have hd := D.isRowDiagram
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [hx.family.start, hx'.family.start]
  have hone := D.isRowDiagram.two_le
  refine ext fun a => ?_
  by_cases ha : a ≤ lineCount D.word i
  · refine eq_of_load_eq hd D.sameCycle_stepPerm (hx.family.start.trans hx'.family.start.symm)
      (hx.finish.trans hx'.finish.symm) ?_ (fun j hj n hn => ?_) hpos (by omega) ha
    · exact iff_of_false (hx.family.outer (by omega) (show 1 ≤ D.word.length - 1 by omega)).1
        (hx'.family.outer (by omega) (show 1 ≤ D.word.length - 1 by omega)).1
    · rcases Nat.lt_or_ge j (D.word.length - 1) with hlt | hge
      · have k₁ := hx.family.load_eq hlt hj hn
        have k₂ := hx'.family.load_eq hlt hj hn
        omega
      · obtain rfl : j = D.word.length - 1 := by omega
        rw [slabCount_last] at hn
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · rw [hx.load_last.1, hx'.load_last.1]
        · rw [hx.load_last.2, hx'.load_last.2]
  · exact iff_of_false (fun h => ha (Nat.lt_succ_iff.1 (mem_range.1 (hx.family.bound i hi h))))
      fun h => ha (Nat.lt_succ_iff.1 (mem_range.1 (hx'.family.bound i hi h)))

end BorderedKnot.MarkedSlicedDiagram
