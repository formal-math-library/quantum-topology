/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.StageSides
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowDegrees
import Canon.Lemmas.StateSum.RowGap

/-!
# Colourings of the row of an open book and labels of a row of slits

The triangles of the row of an open book are those of the tree of a row of slits: a pair at every
gap, a pair at every slit and one at each of the two outer corners.  So a colouring of the row with
one label at every common side is the same as labels and states of the tree.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.rowRim`, `slitPair`, `rowSlots`: the labels of the rim
  and the slits of a row.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.rowColouring`: the colours of the triangles of the
  labels of a row.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.readLabels`: the labels of a row in a colouring.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.rowColouring_readLabels`: reading is inverse to
  colouring on colourings with one label at common sides.
-/

open Function StateSum
open DefectTQFT.BookPage (corner corner_slot corner_gap corner_end gap_ne_slit)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex)

variable {n : ℕ} {I I₀ : Type*}

/-- The labels of the rim from those of its six sides in their order. -/
def rowRim (β : Fin 6 → I) : RimLabels I :=
  ⟨β 0, β 1, β 2, β 3, β 4, β 5⟩

/-- The two labels of every slot, the upper first, from those of the halves of slits at the
components. -/
def slitPair {ι : Type*} (lab : Fin n → ι) (σ : ι × Bool → I) (l : Fin n) : I × I :=
  (σ (lab l, true), σ (lab l, false))

/-- **The slits of a row**: of the degree of the cut, the side from the bottom to the right end
run backwards, and with their two labels. -/
def rowSlots {G : Type*} (E : Index n → Fin 3 → Fin 3 → G) (hl : Fin n → I × I) :
    List (G × I × I) :=
  List.ofFn fun l => (E (.inl (l, false)) 2 0, hl l)

/-- The colours of the two triangles of a gap with the top `p` and the rest of a row after it. -/
def gapColours (p : I) (z : RowLabels I I₀) (b : Bool) : (Fin 3 → I) × I₀ :=
  bif b then (![p, z.firstUp, z.firstAcross], z.state 0)
    else (![z.firstAcross, z.firstLow, z.firstDown], z.state 1)

/-- **The colours of the triangles of the labels of a row**, with the rim `r` and the two labels
`hl l` of the slit `l`. -/
def rowColouring (r : RimLabels I) (hl : Fin n → I × I) (x : RowLabels I I₀) :
    Index n → (Fin 3 → I) × I₀
  | .inl (l, false) => (![(hl l).2, (x.slot l).cut, (x.shift l).firstDown], (x.slot l).state 1)
  | .inl (l, true) => (![(x.slot l).upRight, (x.shift l).firstUp, (hl l).1], (x.slot l).state 0)
  | .inr (.inl (g, b)) => gapColours (x.topAt r.topLeft g) (x.shift g) b
  | .inr (.inr false) => (![r.leftSide, x.firstLow, r.bottomLeft], x.state 2)
  | .inr (.inr true) => (![r.topRight, (x.shift n).firstUp, r.rightSide], x.state 3)

/-- **The labels of a row in a colouring**; behind the last slit the first gap is repeated. -/
def readLabels (σ : Index n → (Fin 3 → I) × I₀) : RowLabels I I₀ where
  firstLow := (σ (.inr (.inl (0, false)))).1 1
  firstAcross := (σ (.inr (.inl (0, true)))).1 2
  firstUp := (σ (.inr (.inl (0, true)))).1 1
  firstDown := (σ (.inr (.inl (0, false)))).1 2
  slot l := if h : l < n then
      { cut := (σ (.inl (⟨l, h⟩, false))).1 1
        upRight := (σ (.inl (⟨l, h⟩, true))).1 0
        across := (σ (.inr (.inl (⟨l + 1, Nat.succ_lt_succ h⟩, true)))).1 2
        nextUp := (σ (.inr (.inl (⟨l + 1, Nat.succ_lt_succ h⟩, true)))).1 1
        nextLow := (σ (.inr (.inl (⟨l + 1, Nat.succ_lt_succ h⟩, false)))).1 2
        state := ![(σ (.inl (⟨l, h⟩, true))).2, (σ (.inl (⟨l, h⟩, false))).2,
          (σ (.inr (.inl (⟨l + 1, Nat.succ_lt_succ h⟩, true)))).2,
          (σ (.inr (.inl (⟨l + 1, Nat.succ_lt_succ h⟩, false)))).2] }
    else
      { cut := (σ (.inr (.inl (0, false)))).1 1
        upRight := (σ (.inr (.inl (0, true)))).1 0
        across := (σ (.inr (.inl (0, true)))).1 2
        nextUp := (σ (.inr (.inl (0, true)))).1 1
        nextLow := (σ (.inr (.inl (0, false)))).1 2
        state := fun _ => (σ (.inr (.inl (0, true)))).2 }
  state := ![(σ (.inr (.inl (0, true)))).2, (σ (.inr (.inl (0, false)))).2,
    (σ (.inr (.inr false))).2, (σ (.inr (.inr true))).2]

/-- The row behind a slit begins with the gap after it. -/
theorem shift_succ_eq : ∀ (i : ℕ) (x : RowLabels I I₀), x.shift (i + 1) =
    ⟨(x.slot i).cut, (x.slot i).across, (x.slot i).nextUp, (x.slot i).nextLow,
      fun m => x.slot (i + 1 + m),
      ![(x.slot i).state 2, (x.slot i).state 3, x.state 2, x.state 3]⟩
  | 0, x => by simp [RowLabels.shift, RowLabels.tail, Nat.add_comm 1]
  | i + 1, x => by
    rw [RowLabels.shift, shift_succ_eq i x.tail]
    simp [RowLabels.tail, Nat.add_right_comm _ 1]

/-- The gap after some slits, read in a colouring. -/
theorem shift_readLabels (σ : Index n → (Fin 3 → I) × I₀) (g : Fin (n + 1)) :
    ((readLabels σ).shift g).firstAcross = (σ (.inr (.inl (g, true)))).1 2 ∧
      ((readLabels σ).shift g).firstUp = (σ (.inr (.inl (g, true)))).1 1 ∧
      ((readLabels σ).shift g).firstDown = (σ (.inr (.inl (g, false)))).1 2 ∧
      ((readLabels σ).shift g).state 0 = (σ (.inr (.inl (g, true)))).2 ∧
      ((readLabels σ).shift g).state 1 = (σ (.inr (.inl (g, false)))).2 := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | zero => simp [RowLabels.shift, readLabels]
  | succ g => simp [shift_succ_eq, readLabels, Nat.lt_of_succ_lt_succ hg]

/-- **Reading is inverse to colouring**: a colouring with one label at every common side, the
given ones on the rim and on the halves of slits, is that of its labels. -/
theorem rowColouring_readLabels {σ : Index n → (Fin 3 → I) × I₀} {r : RimLabels I}
    {hl : Fin n → I × I} (hσ : SidesShared (fun y => rowTable n (number n y)) σ)
    (htop : (σ (.inr (.inl (0, true)))).1 0 = r.topLeft)
    (hleft : (σ (.inr (.inr false))).1 0 = r.leftSide ∧ (σ (.inr (.inr false))).1 2 = r.bottomLeft)
    (hright : (σ (.inr (.inr true))).1 0 = r.topRight ∧ (σ (.inr (.inr true))).1 2 = r.rightSide)
    (hslit : ∀ l, (σ (.inl (l, true))).1 2 = (hl l).1 ∧ (σ (.inl (l, false))).1 0 = (hl l).2) :
    rowColouring r hl (readLabels σ) = σ := by
  have agree : ∀ (y y' : Index n) (m m' : Fin 3),
      s(corner y (m.succAbove 0), corner y (m.succAbove 1)) =
        s(corner y' (m'.succAbove 0), corner y' (m'.succAbove 1)) →
      (∀ l, s(corner y (m.succAbove 0), corner y (m.succAbove 1)) ≠
        s(Vertex.leftEnd l, Vertex.rightEnd l)) → (σ y).1 m = (σ y').1 m' :=
    fun y y' m m' => hσ y y' m m'
  have gapL : ∀ (g : ℕ) (hg : g + 1 < n + 1),
      gapLeft (n := n) ⟨g + 1, hg⟩ = .rightEnd ⟨g, Nat.lt_of_succ_lt_succ hg⟩ :=
    fun g hg => gapLeft_succ hg
  have hmid : ∀ g : Fin (n + 1),
      (σ (.inr (.inl (g, false)))).1 0 = (σ (.inr (.inl (g, true)))).1 2 := fun g => by
    refine agree _ _ _ _ ?_ fun l => ?_
    · simp [corner_gap, Fin.succAbove]
    · simpa [corner_gap, Fin.succAbove] using gap_ne_slit g l
  have hdown : ∀ l : Fin n, (σ (.inl (l, false))).1 2 =
      (σ (.inr (.inl (l.castSucc, false)))).1 2 := fun l => by
    refine agree _ _ _ _ ?_ fun l' => ?_
    · simp [corner_gap, corner_slot, Fin.succAbove, gapRight]
    · simp [corner_slot, Fin.succAbove]
  have hup : ∀ l : Fin n, (σ (.inl (l, true))).1 1 =
      (σ (.inr (.inl (l.castSucc, true)))).1 1 := fun l => by
    refine agree _ _ _ _ ?_ fun l' => ?_
    · simp [corner_gap, corner_slot, Fin.succAbove, gapRight]
    · simp [corner_slot, Fin.succAbove]
  have hlow : ∀ (g : ℕ) (hg : g + 1 < n + 1), (σ (.inr (.inl (⟨g + 1, hg⟩, false)))).1 1 =
      (σ (.inl (⟨g, Nat.lt_of_succ_lt_succ hg⟩, false))).1 1 := fun g hg => by
    refine agree _ _ _ _ ?_ fun l' => ?_
    · simp [corner_gap, corner_slot, Fin.succAbove, gapL g hg]
    · simp [corner_gap, Fin.succAbove, gapL g hg]
  have hhigh : ∀ (g : ℕ) (hg : g + 1 < n + 1), (σ (.inr (.inl (⟨g + 1, hg⟩, true)))).1 0 =
      (σ (.inl (⟨g, Nat.lt_of_succ_lt_succ hg⟩, true))).1 0 := fun g hg => by
    refine agree _ _ _ _ ?_ fun l' => ?_
    · simp [corner_gap, corner_slot, Fin.succAbove, gapL g hg]
    · simp [corner_gap, Fin.succAbove, gapL g hg]
  have hfirst : (σ (.inr (.inr false))).1 1 = (σ (.inr (.inl (0, false)))).1 1 := by
    refine agree _ _ _ _ ?_ fun l' => ?_
    · simp [corner_gap, corner_end, Fin.succAbove, gapLeft]
    · simp [corner_end, Fin.succAbove]
  have hlast : (σ (.inr (.inr true))).1 1 = (σ (.inr (.inl (Fin.last n, true)))).1 1 := by
    refine agree _ _ _ _ ?_ fun l' => ?_
    · simp [corner_gap, corner_end, Fin.succAbove, gapRight]
    · simp [corner_end, Fin.succAbove]
  funext y
  rcases y with ⟨l, b⟩ | ⟨g, b⟩ | b
  · obtain ⟨-, eu, ed, -, -⟩ := shift_readLabels σ l.castSucc
    rw [Fin.val_castSucc] at eu ed
    cases b
    · refine Prod.ext (funext fun m => ?_) (by simp [rowColouring, readLabels])
      fin_cases m
      · exact (hslit l).2.symm
      · simp [rowColouring, readLabels]
      · exact ed.trans (hdown l).symm
    · refine Prod.ext (funext fun m => ?_) (by simp [rowColouring, readLabels])
      fin_cases m
      · simp [rowColouring, readLabels]
      · exact eu.trans (hup l).symm
      · exact (hslit l).1.symm
  · obtain ⟨ea, eu, ed, e₀, e₁⟩ := shift_readLabels σ g
    cases b <;> refine Prod.ext (funext fun m => ?_)
      (by simp [rowColouring, gapColours, e₀, e₁]) <;> fin_cases m <;>
      simp [rowColouring, gapColours, ea, eu, ed]
    · exact (hmid g).symm
    · obtain ⟨g, hg⟩ := g
      cases g with
      | zero => simp [RowLabels.shift, readLabels]
      | succ g => simp [shift_succ_eq, readLabels, Nat.lt_of_succ_lt_succ hg, hlow g hg]
    · obtain ⟨g, hg⟩ := g
      cases g with
      | zero => exact htop.symm
      | succ g => simp [RowLabels.topAt, readLabels, Nat.lt_of_succ_lt_succ hg, hhigh g hg]
  · obtain ⟨-, eu, -, -, -⟩ := shift_readLabels σ (Fin.last n)
    rw [Fin.val_last] at eu
    cases b
    · refine Prod.ext (funext fun m => ?_) (by simp [rowColouring, readLabels])
      fin_cases m
      · exact hleft.1.symm
      · exact hfirst.symm
      · exact hleft.2.symm
    · refine Prod.ext (funext fun m => ?_) (by simp [rowColouring, readLabels])
      fin_cases m
      · exact hright.1.symm
      · exact eu.trans hlast.symm
      · exact hright.2.symm

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
