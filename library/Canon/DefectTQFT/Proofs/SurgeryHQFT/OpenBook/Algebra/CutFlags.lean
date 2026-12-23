/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutPageRules

/-!
# Which cuts are left

The excursions of a letter at the slots `i` and `i + 1` absorb the cuts of eleven edges, seven in
the first excursion and four in the second.  The excursions of all letters in turn leave none of
those cuts that the excursions at rest leave.

## Main definitions

* `DefectTQFT.BookPage.Cuts.clearInverse`, `Cuts.clearDirect`: what an excursion leaves.
* `DefectTQFT.BookPage.wordCuts`: what is left before the excursions of a letter.

## Main results

* `DefectTQFT.BookPage.wordCuts_step`, `wordCuts_last`: one letter, and all letters.
-/

universe w'

namespace DefectTQFT.BookPage

/-- The cuts of a row behind its first slot. -/
def Cuts.tail (F : Cuts) : Cuts :=
  ⟨false, (F.blocks 0).gap, (F.blocks 0).top, fun j => F.blocks (j + 1)⟩

/-- The cuts left by a crossing at `i`, `i + 1` undone and made again. -/
def Cuts.clearInverse (i : ℕ) (F : Cuts) : Cuts :=
  ⟨F.corner, F.gap && decide (i ≠ 0), F.top, fun j =>
    ⟨(F.blocks j).behindTop && decide (j ≠ i + 1), (F.blocks j).low && decide (j ≠ i),
      (F.blocks j).high && decide (j ≠ i),
      (F.blocks j).gap && decide (j + 1 ≠ i ∧ j ≠ i ∧ j ≠ i + 1),
      (F.blocks j).top && decide (j ≠ i)⟩⟩

/-- The cuts left by a crossing at `i`, `i + 1` made and undone. -/
def Cuts.clearDirect (i : ℕ) (F : Cuts) : Cuts :=
  ⟨F.corner, F.gap, F.top && decide (i ≠ 0), fun j =>
    ⟨(F.blocks j).behindTop && decide (j ≠ i), (F.blocks j).low && decide (j ≠ i + 1),
      (F.blocks j).high && decide (j ≠ i + 1), (F.blocks j).gap,
      (F.blocks j).top && decide (j + 1 ≠ i)⟩⟩

/-- The first excursion behind the first slot. -/
theorem Cuts.tail_clearInverse (i : ℕ) (F : Cuts) :
    (F.clearInverse (i + 1)).tail = F.tail.clearInverse i := by
  simp [Cuts.tail, Cuts.clearInverse, eq_comm]

/-- The second excursion behind the first slot. -/
theorem Cuts.tail_clearDirect (i : ℕ) (F : Cuts) :
    (F.clearDirect (i + 1)).tail = F.tail.clearDirect i := by
  simp [Cuts.tail, Cuts.clearDirect, eq_comm]

/-- The cuts left by the excursions of the letters before the `i`th, in a row of `n` slots. -/
def wordCuts (n i : ℕ) : Cuts :=
  ⟨false, decide (i = 0), decide (i = 0), fun j =>
    let b := decide ((i = 0 ∨ i < j) ∧ j < n)
    ⟨b, b, b, b, decide (i ≤ j ∧ j + 1 < n)⟩⟩

/-- **The excursions of one letter.** -/
theorem wordCuts_step (n i : ℕ) :
    ((wordCuts n i).clearInverse i).clearDirect i = wordCuts n (i + 1) := by
  simp only [wordCuts, Cuts.clearInverse, Cuts.clearDirect, Cuts.mk.injEq, true_and]
  refine ⟨?_, ?_, funext fun j => ?_⟩
  · simp
  · simp
  · simp only [SlotCuts.mk.injEq, ← Bool.decide_and, decide_eq_decide]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The excursions of all letters leave no cut.** -/
theorem wordCuts_last {n : ℕ} (hn : 2 ≤ n) : wordCuts n (n - 1) = noCuts := by
  simp only [wordCuts, noCuts, noSlotCuts, Cuts.mk.injEq, true_and]
  refine ⟨?_, ?_, funext fun j => ?_⟩
  · simp; omega
  · simp; omega
  · simp only [SlotCuts.mk.injEq, decide_eq_false_iff_not]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end DefectTQFT.BookPage
