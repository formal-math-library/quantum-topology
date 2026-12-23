/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.TurnedSums
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnColours

/-!
# Colourings of a turned row and its labels

The turned first stage of the book is cut into the cells of the slots.  A colouring of it with one
label at every common side is that of the labels of a turned row, and states at all triangles and
the degrees at the cuts make the labels those of a turned row with states.

## Main definitions

* `FieldTheoryResults.CutBook.turnedTable`: the triangles of the turned row.
* `FieldTheoryResults.CutBook.readTurned`: the labels of a turned row in a colouring.

## Main results

* `FieldTheoryResults.CutBook.turnedColouring_readTurned`, `FieldTheoryResults.CutBook.readTurned_turnedColouring`:
  reading is inverse to colouring.
* `FieldTheoryResults.CutBook.isTurnedLabels_iff`: the labels with states.
-/

open Function

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open DefectTQFT.BookPage (corner corner_slot corner_end gap_ne_slit)
open StateSum (RowLabels RowSlot RimLabels RowIndex)
open FieldTheoryResults.CouponRows (IsSlitsLabels IsTurnedLabels)

variable {J I₀ : Type*} {n : ℕ}

variable (n) in
/-- **The triangles of the turned row**: at a gap those below the flip, elsewhere those of the
row. -/
def turnedTable : Index n → Ordered (Vertex n)
  | .inr (.inl (g, b)) => (gapFlip g).lower !b
  | y => rowTable n (number n y)

/-- **One label at every common side of the turned row**: the two triangles of a gap share the
broken side from the bottom to the top, and other sides with the same ends that are no slits are one
side. -/
structure SharedTurned {α β : Type*} (σ : Index n → (Fin 3 → α) × β) : Prop where
  /-- The broken side of a gap. -/
  across : ∀ g, (σ (.inr (.inl (g, true)))).1 1 = (σ (.inr (.inl (g, false)))).1 1
  /-- The other sides. -/
  side : ∀ y y' m m', sidePair (turnedTable n y) m = sidePair (turnedTable n y') m' →
    (∀ l, sidePair (turnedTable n y) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) →
    sidePair (turnedTable n y) m ≠ s(Vertex.bottom, Vertex.top) → (σ y).1 m = (σ y').1 m'

/-- The corners of the two triangles of a turned gap. -/
theorem lower_gapFlip (g : Fin (n + 1)) :
    ((gapFlip g).lower false).1 = ![.bottom, gapRight g, .top] ∧
      ((gapFlip g).lower true).1 = ![.bottom, gapLeft g, .top] := by
  constructor <;> funext i <;> fin_cases i <;> rfl

/-- **The labels of a turned row in a colouring of its triangles.** -/
def readTurned (σ : Index n → (Fin 3 → J) × I₀) : RowIndex J I₀ n :=
  ((((σ (.inr (.inl (0, false)))).1 2, (σ (.inr (.inl (0, false)))).1 1),
      ((σ (.inr (.inl (0, true)))).1 0, (σ (.inr (.inl (0, true)))).1 2)),
    ![(σ (.inr (.inl (0, false)))).2, (σ (.inr (.inl (0, true)))).2, (σ (.inr (.inr false))).2,
      (σ (.inr (.inr true))).2],
    fun l => ⟨(σ (.inl (l, false))).1 1, (σ (.inl (l, true))).1 0,
      (σ (.inr (.inl (l.succ, false)))).1 1, (σ (.inr (.inl (l.succ, true)))).1 0,
      (σ (.inr (.inl (l.succ, true)))).1 2,
      ![(σ (.inl (l, true))).2, (σ (.inl (l, false))).2, (σ (.inr (.inl (l.succ, false)))).2,
        (σ (.inr (.inl (l.succ, true)))).2]⟩)

variable (r : RimLabels J) (hl : Fin n → J × J) (x₀ : RowSlot J I₀)

/-- A gap of the labels read in a colouring. -/
theorem shift_readTurned (r : RimLabels J) (σ : Index n → (Fin 3 → J) × I₀) (g : Fin (n + 1)) :
    let z := ((readTurned σ).labels x₀).shift g
    z.firstAcross = (σ (.inr (.inl (g, false)))).1 1 ∧
      z.firstUp = (σ (.inr (.inl (g, true)))).1 0 ∧
      z.firstDown = (σ (.inr (.inl (g, true)))).1 2 ∧
      z.state 0 = (σ (.inr (.inl (g, false)))).2 ∧ z.state 1 = (σ (.inr (.inl (g, true)))).2 := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | zero => simp [RowLabels.shift, RowIndex.labels, readTurned]
  | succ g =>
    obtain ⟨-, e₁, e₂, e₃, e₄, e₅, -⟩ := shift_labels_succ r x₀ (readTurned σ)
      ⟨g, Nat.lt_of_succ_lt_succ hg⟩
    exact ⟨e₁, e₂, e₃, e₄, e₅⟩

/-- **Reading is inverse to colouring**: a colouring of the turned row with one label at every
common side and the given ones on the rim and on the halves of slits is that of its labels. -/
theorem turnedColouring_readTurned {σ : Index n → (Fin 3 → J) × I₀}
    (hσ : SharedTurned σ)
    (htop : (σ (.inr (.inl (0, false)))).1 0 = r.topLeft)
    (hleft : (σ (.inr (.inr false))).1 0 = r.leftSide ∧ (σ (.inr (.inr false))).1 2 = r.bottomLeft)
    (hright : (σ (.inr (.inr true))).1 0 = r.topRight ∧ (σ (.inr (.inr true))).1 2 = r.rightSide)
    (hslit : ∀ l, (σ (.inl (l, true))).1 2 = (hl l).1 ∧ (σ (.inl (l, false))).1 0 = (hl l).2) :
    turnedColouring r hl ((readTurned σ).labels x₀) = σ := by
  have gapL : ∀ (g : ℕ) (hg : g + 1 < n + 1),
      gapLeft (n := n) ⟨g + 1, hg⟩ = .rightEnd ⟨g, Nat.lt_of_succ_lt_succ hg⟩ :=
    fun g hg => gapLeft_succ hg
  have hrow : ∀ y : Index n, (rowTable n (number n y)).1 = corner y := fun _ => rfl
  have slot : ∀ l : Fin n, ((readTurned σ).labels x₀).slot l = (readTurned σ).2.2 l :=
    fun l => dif_pos l.isLt
  have hside := hσ.across
  have hdown : ∀ l : Fin n, (σ (.inl (l, false))).1 2 =
      (σ (.inr (.inl (l.castSucc, true)))).1 2 := fun l => by
    refine hσ.side _ _ _ _ ?_ (fun l' => ?_) ?_
    · simp [sidePair, turnedTable, lower_gapFlip, hrow, corner_slot, Fin.succAbove, gapRight]
    · simp [sidePair, turnedTable, hrow, corner_slot, Fin.succAbove]
    · simp [sidePair, turnedTable, hrow, corner_slot, Fin.succAbove]
  have hup : ∀ l : Fin n, (σ (.inl (l, true))).1 1 =
      (σ (.inr (.inl (l.castSucc, true)))).1 0 := fun l => by
    refine hσ.side _ _ _ _ ?_ (fun l' => ?_) ?_
    · simp [sidePair, turnedTable, lower_gapFlip, hrow, corner_slot, Fin.succAbove, gapRight]
    · simp [sidePair, turnedTable, hrow, corner_slot, Fin.succAbove]
    · simp [sidePair, turnedTable, hrow, corner_slot, Fin.succAbove]
  have hlow : ∀ (g : ℕ) (hg : g + 1 < n + 1), (σ (.inr (.inl (⟨g + 1, hg⟩, false)))).1 2 =
      (σ (.inl (⟨g, Nat.lt_of_succ_lt_succ hg⟩, false))).1 1 := fun g hg => by
    refine hσ.side _ _ _ _ ?_ (fun l' => ?_) ?_
    · simp [sidePair, turnedTable, lower_gapFlip, hrow, corner_slot, Fin.succAbove, gapL g hg]
    · simp [sidePair, turnedTable, lower_gapFlip, Fin.succAbove, gapL g hg]
    · simp [sidePair, turnedTable, lower_gapFlip, Fin.succAbove, gapL g hg]
  have hhigh : ∀ (g : ℕ) (hg : g + 1 < n + 1), (σ (.inr (.inl (⟨g + 1, hg⟩, false)))).1 0 =
      (σ (.inl (⟨g, Nat.lt_of_succ_lt_succ hg⟩, true))).1 0 := fun g hg => by
    refine hσ.side _ _ _ _ ?_ (fun l' => ?_) ?_
    · simp [sidePair, turnedTable, lower_gapFlip, hrow, corner_slot, Fin.succAbove, gapL g hg]
    · simp [sidePair, turnedTable, lower_gapFlip, Fin.succAbove, gapL g hg]
    · simp [sidePair, turnedTable, lower_gapFlip, Fin.succAbove, gapL g hg]
  have hfirst : (σ (.inr (.inr false))).1 1 = (σ (.inr (.inl (0, false)))).1 2 := by
    refine hσ.side _ _ _ _ ?_ (fun l' => ?_) ?_
    · simp [sidePair, turnedTable, lower_gapFlip, hrow, corner_end, Fin.succAbove, gapLeft]
    · simp [sidePair, turnedTable, hrow, corner_end, Fin.succAbove]
    · simp [sidePair, turnedTable, hrow, corner_end, Fin.succAbove]
  have hlast : (σ (.inr (.inr true))).1 1 = (σ (.inr (.inl (Fin.last n, true)))).1 0 := by
    refine hσ.side _ _ _ _ ?_ (fun l' => ?_) ?_
    · simp [sidePair, turnedTable, lower_gapFlip, hrow, corner_end, Fin.succAbove, gapRight]
    · simp [sidePair, turnedTable, hrow, corner_end, Fin.succAbove]
    · simp [sidePair, turnedTable, hrow, corner_end, Fin.succAbove]
  funext y
  rcases y with ⟨l, b⟩ | ⟨g, b⟩ | b
  · obtain ⟨-, eu, ed, -, -⟩ := shift_readTurned x₀ r σ l.castSucc
    rw [Fin.val_castSucc] at eu ed
    cases b
    · refine Prod.ext (funext fun m => ?_) (by
        simp only [turnedColouring, rowColouring, slot]; rfl)
      fin_cases m
      · exact (hslit l).2.symm
      · simp only [turnedColouring, rowColouring, slot]; rfl
      · exact ed.trans (hdown l).symm
    · refine Prod.ext (funext fun m => ?_) (by
        simp only [turnedColouring, rowColouring, slot]; rfl)
      fin_cases m
      · simp only [turnedColouring, rowColouring, slot]; rfl
      · exact eu.trans (hup l).symm
      · exact (hslit l).1.symm
  · obtain ⟨ea, eu, ed, e₀, e₁⟩ := shift_readTurned x₀ r σ g
    cases b <;> refine Prod.ext (funext fun m => ?_)
      (by simp [turnedColouring, turnedGapColours, e₀, e₁]) <;> fin_cases m <;>
      simp [turnedColouring, turnedGapColours, ea, eu, ed]
    · obtain ⟨g, hg⟩ := g
      cases g with
      | zero => exact htop.symm
      | succ g =>
        obtain ⟨-, -, -, -, -, -, e⟩ := shift_labels_succ r x₀ (readTurned σ)
          ⟨g, Nat.lt_of_succ_lt_succ hg⟩
        exact e.trans (hhigh g hg).symm
    · obtain ⟨g, hg⟩ := g
      cases g with
      | zero => simp [RowLabels.shift, RowIndex.labels, readTurned]
      | succ g =>
        obtain ⟨e, -⟩ := shift_labels_succ r x₀ (readTurned σ) ⟨g, Nat.lt_of_succ_lt_succ hg⟩
        exact e.trans (hlow g hg).symm
    · exact (hside g).symm
  · obtain ⟨-, eu, -, -, -⟩ := shift_readTurned x₀ r σ (Fin.last n)
    rw [Fin.val_last] at eu
    cases b
    · refine Prod.ext (funext fun m => ?_)
        (by simp [turnedColouring, rowColouring, RowIndex.labels, readTurned])
      fin_cases m
      · exact hleft.1.symm
      · exact hfirst.symm
      · exact hleft.2.symm
    · refine Prod.ext (funext fun m => ?_)
        (by simp [turnedColouring, rowColouring, RowIndex.labels, readTurned])
      fin_cases m
      · exact hright.1.symm
      · exact eu.trans hlast.symm
      · exact hright.2.symm

/-- **Colouring and reading give back the labels.** -/
theorem readTurned_turnedColouring (x : RowIndex J I₀ n) :
    readTurned (turnedColouring r hl (x.labels x₀)) = x := by
  have slot : ∀ l : Fin n, (x.labels x₀).slot l = x.2.2 l := fun l => dif_pos l.isLt
  refine Prod.ext (Prod.ext rfl rfl) (Prod.ext (funext fun i => ?_) (funext fun l => ?_))
  · fin_cases i <;> rfl
  · obtain ⟨-, e₁, e₂, e₃, e₄, e₅, -⟩ := shift_labels_succ r x₀ x l
    simp only [readTurned, turnedColouring, turnedGapColours, rowColouring, Fin.val_succ,
      cond_true, cond_false, Matrix.cons_val, slot, e₁, e₂, e₃, e₄, e₅]
    generalize x.2.2 l = s
    obtain ⟨_, _, _, _, _, τ⟩ := s
    simp only [RowSlot.mk.injEq, true_and]
    funext j
    fin_cases j <;> rfl

variable {G : Type*} (deg : J → G) (st : J → J → J → Finset I₀)

/-- The slits of a part of a row with states, read off its gaps. -/
theorem isSlitsLabels_iff_shift : ∀ (ts : List (G × J × J)) (x : RowLabels J I₀),
    IsSlitsLabels deg st r ts x.slot x.firstUp x.firstDown (x.state 3) ↔
      (∀ l : Fin ts.length, deg (x.slot l).cut = (ts.get l).1 ∧
        (x.slot l).state 0 ∈ st (x.slot l).upRight (x.shift l).firstUp (ts.get l).2.1 ∧
        (x.slot l).state 1 ∈ st (ts.get l).2.2 (x.slot l).cut (x.shift l).firstDown) ∧
      (x.shift ts.length).firstDown = r.bottomRight ∧
        x.state 3 ∈ st r.topRight (x.shift ts.length).firstUp r.rightSide
  | [], x => ⟨fun h => ⟨fun l => l.elim0, h⟩, fun h => h.2⟩
  | t :: ts, x => by
    have ih := isSlitsLabels_iff_shift ts x.tail
    simp only [IsSlitsLabels]
    rw [show IsSlitsLabels deg st r ts (fun j => x.slot (j + 1)) (x.slot 0).nextUp
      (x.slot 0).nextLow (x.state 3) = IsSlitsLabels deg st r ts x.tail.slot x.tail.firstUp
        x.tail.firstDown (x.tail.state 3) from rfl, ih]
    constructor
    · rintro ⟨h₀, h, he⟩
      exact ⟨Fin.cases h₀ h, he⟩
    · rintro ⟨h, he⟩
      exact ⟨h ⟨0, ts.length.succ_pos⟩, fun l => h l.succ, he⟩

/-- **The turned rows with states are the labels of colourings with states at all triangles and
the degrees at the cuts.** -/
theorem isTurnedLabels_iff (ts : List (G × J × J)) (x : RowIndex J I₀ ts.length) :
    IsTurnedLabels deg st r ts (x.labels x₀) ↔
      (∀ y, (turnedColouring r (fun l => (ts.get l).2) (x.labels x₀) y).2 ∈
        st ((turnedColouring r (fun l => (ts.get l).2) (x.labels x₀) y).1 0)
          ((turnedColouring r (fun l => (ts.get l).2) (x.labels x₀) y).1 1)
          ((turnedColouring r (fun l => (ts.get l).2) (x.labels x₀) y).1 2)) ∧
      (∀ l, deg (x.2.2 l).cut = (ts.get l).1) ∧
      ((x.labels x₀).shift ts.length).firstDown = r.bottomRight := by
  have slot : ∀ l : Fin ts.length, (x.labels x₀).slot l = x.2.2 l := fun l => dif_pos l.isLt
  rw [IsTurnedLabels, isSlitsLabels_iff_shift r deg st]
  constructor
  · rintro ⟨h₀, h₁, h₂, ⟨hs, hd, h₃⟩, hg⟩
    refine ⟨fun y => ?_, fun l => slot l ▸ (hs l).1, hd⟩
    rcases y with ⟨l, b⟩ | ⟨⟨g, hg'⟩, b⟩ | b
    · cases b
      exacts [(hs l).2.2, (hs l).2.1]
    · cases g with
      | zero => cases b; exacts [h₀, h₁]
      | succ g =>
        obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ :=
          shift_labels_succ r x₀ x ⟨g, Nat.lt_of_succ_lt_succ hg'⟩
        have := hg ⟨g, Nat.lt_of_succ_lt_succ hg'⟩
        rw [slot] at this
        simp only [turnedColouring, turnedGapColours]
        cases b <;> simp [q₁, q₂, q₃, q₄, q₅, q₆, q₇, this.1, this.2]
    · cases b
      exacts [h₂, h₃]
  · rintro ⟨h, hc, hd⟩
    refine ⟨h (.inr (.inl (0, false))), h (.inr (.inl (0, true))), h (.inr (.inr false)),
      ⟨fun l => ⟨(slot l).symm ▸ hc l, h (.inl (l, true)), h (.inl (l, false))⟩, hd,
        h (.inr (.inr true))⟩, fun l => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := shift_labels_succ r x₀ x l
    have e₀ := h (.inr (.inl (l.succ, false)))
    have e₁ := h (.inr (.inl (l.succ, true)))
    simp only [turnedColouring, turnedGapColours, Fin.val_succ, cond_true, cond_false,
      Matrix.cons_val, q₁, q₂, q₃, q₄, q₅, q₆, q₇] at e₀ e₁
    rw [slot]
    exact ⟨e₀, e₁⟩

end FieldTheoryResults.CutBook

end
