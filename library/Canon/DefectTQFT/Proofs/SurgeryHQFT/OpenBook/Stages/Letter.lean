/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Moves
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Table

/-!
# The flips of a crossing with their orders and signs

In the window of a crossing the corners increase in the order `bot`, `a`, `c`, `q`, `p`, `b`,
`e`, `top`.  A crossing with the slit from the left below makes the nine flips of the table; with
that slit above it makes their inverses from the last to the first, the slits exchanged.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.windowFlips`, `windowTable`: the flips in a window and
  the ordered triangles after some of them.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.turnPlace`: the places after the crossing.

## Main results

* `valid_windowFlips`: the flips may be made one after another.
* `anticlockwise_windowTable`: they make the triangles of the table.
* `windowTable_nine`: the closing keeps the orders.
-/

open Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

/-- Whether the increasing order of a triangle before the crossing runs clockwise. -/
def windowClockwise : Fin 10 → Bool :=
  ![false, true, true, false, false, true, true, false, false, true]

/-- The ordered triangles before the crossing. -/
def windowRow (j : Fin 10) : Ordered Local :=
  (windowStart j ∘ turnover (windowClockwise j), windowClockwise j)

/-- The nine flips with the slit from the left below. -/
def lowFlip : Fin 9 → Flip Local 10
  | 0 => ⟨fun b => bif b then 4 else 6, ![.bot, .c, .b, .e],
      ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩, true⟩
  | 1 => ⟨fun b => bif b then 5 else 3, ![.a, .c, .b, .top],
      ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, true⟩
  | 2 => ⟨fun b => bif b then 5 else 1, ![.a, .c, .p, .top],
      ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, false⟩
  | 3 => ⟨fun b => bif b then 4 else 8, ![.bot, .q, .b, .e],
      ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩, false⟩
  | 4 => ⟨fun b => bif b then 3 else 6, ![.a, .c, .b, .e],
      ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩, false⟩
  | 5 => ⟨fun b => bif b then 9 else 4, ![.q, .b, .e, .top],
      ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩, false⟩
  | 6 => ⟨fun b => bif b then 4 else 6, ![.a, .b, .e, .top],
      ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, true⟩
  | 7 => ⟨fun b => bif b then 5 else 0, ![.bot, .a, .c, .p],
      ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, false⟩
  | 8 => ⟨fun b => bif b then 3 else 0, ![.bot, .a, .c, .e],
      ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩, true⟩

/-- The places of the triangles after a crossing among those before it, the letter telling whether
the slit from the left is above. -/
def turnPlace : Bool → Equiv.Perm (Fin 10)
  | false => ⟨closingPlace, ![5, 1, 0, 7, 3, 4, 2, 6, 8, 9], by decide, by decide⟩
  | true => ⟨![5, 1, 0, 7, 3, 4, 2, 6, 8, 9], closingPlace, by decide, by decide⟩

/-- The flips of a crossing in its window, in their order. -/
def windowFlips : Bool → List (Flip Local 10)
  | false => List.ofFn lowFlip
  | true => List.ofFn fun k : Fin 9 =>
      (lowFlip k.rev).back.map exchange (turnPlace false)

theorem length_windowFlips (b : Bool) : (windowFlips b).length = 9 := by
  cases b <;> simp [windowFlips]

/-- The ordered triangles after some flips of a crossing. -/
def windowTable (b : Bool) (k : ℕ) : Fin 10 → Ordered Local :=
  after windowRow ((windowFlips b).take k)

/-- **The flips of a crossing may be made one after another.** -/
theorem valid_windowFlips : ∀ (b : Bool) (k : Fin 9),
    ((windowFlips b)[k.val]'(by rw [length_windowFlips]; exact k.isLt)).Valid
      (windowTable b k) := by
  intro b k
  suffices h : ∀ (b : Bool) (k : Fin 9),
      let f := (windowFlips b)[k.val]'(by rw [length_windowFlips]; exact k.isLt)
      f.pair false ≠ f.pair true ∧ (∀ x y, f.vertex x = f.vertex y → x = y) ∧
        ∀ c, (∀ l, (windowTable b k (f.pair c)).1 l = (f.lower c).1 l) ∧
          (windowTable b k (f.pair c)).2 = (f.lower c).2 from
    ⟨(h b k).1, (h b k).2.1, fun c => Prod.ext (funext ((h b k).2.2 c).1) ((h b k).2.2 c).2⟩
  decide +kernel

/-- **The flips make the triangles of the table**, run backwards with the slits exchanged for the
other letter. -/
theorem anticlockwise_windowTable : ∀ (k : Fin 10) (j : Fin 10),
    anticlockwise (windowTable false k j) = window k j ∧
      anticlockwise (windowTable true k j) = exchange ∘ window (k.rev : ℕ) (turnPlace true j) := by
  intro k j
  suffices h : ∀ (k : Fin 10) (j : Fin 10) (l : Fin 3),
      anticlockwise (windowTable false k j) l = window k j l ∧
        anticlockwise (windowTable true k j) l =
          exchange (window (k.rev : ℕ) (turnPlace true j) l) from
    ⟨funext fun l => (h k j l).1, funext fun l => (h k j l).2⟩
  decide +kernel

/-- **After a crossing the ordered triangles are those before it** with the slits exchanged. -/
theorem windowTable_nine : ∀ (b : Bool) (j : Fin 10),
    renameTri exchange (windowTable b 9 j) = windowRow (turnPlace b j) := by
  intro b j
  suffices h : ∀ (b : Bool) (j : Fin 10), (∀ l, (renameTri exchange (windowTable b 9 j)).1 l =
      (windowRow (turnPlace b j)).1 l) ∧
        (renameTri exchange (windowTable b 9 j)).2 = (windowRow (turnPlace b j)).2 from
    Prod.ext (funext (h b j).1) (h b j).2
  decide +kernel

/-- Every triangle of a window is changed by one of the two crossings. -/
theorem exists_pair_window : ∀ j : Fin 10, ∃ (b : Bool) (k : Fin 9) (c : Bool),
    ((windowFlips b)[k.val]'(by rw [length_windowFlips]; exact k.isLt)).pair c = j := by
  decide +kernel

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
