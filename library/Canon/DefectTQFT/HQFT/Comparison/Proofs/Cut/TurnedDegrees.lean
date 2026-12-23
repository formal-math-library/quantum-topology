/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedLabels
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.RowColourings

/-!
# The colourings of a turned row are those of its labels

When states join only labels whose degrees multiply, labels of a turned row with states and with
the degrees of the rim, the slits and the cuts have at every side the degree of that side, and
their colours have one label at every common side.  So the colourings of the turned row with the
degrees of its sides, one label at common sides and given labels on the rim and the slits are
exactly the colours of the turned rows with states.

## Main definitions

* `FieldTheoryResults.CutBook.IsTurnedDegree`: degrees at the sides of a turned row.

## Main results

* `FieldTheoryResults.CutBook.deg_turnedColouring`: the degrees.
* `FieldTheoryResults.CutBook.sharedTurned_turnedColouring`: the common sides.
* `FieldTheoryResults.CutBook.exists_turnedSet_iff`: the colourings.
-/

open Function

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open DefectTQFT.BookPage (corner corner_slot corner_end gap_ne_slit)
open StateSum (RowLabels RowSlot RimLabels RowIndex)
open FieldTheoryResults.CouponRows (turnedSet mem_turnedSet IsTurnedLabels)
open FieldTheoryResults.SurgeryHQFT (sideLabel sideLabel_comm)

variable {J I₀ : Type*} {n : ℕ}

/-- **Degrees at the sides of the turned row**: they multiply round every triangle, the broken
side of a gap has one degree and so has every other common side that is no slit. -/
structure IsTurnedDegree {G : Type*} [Group G] (D : Index n → Fin 3 → Fin 3 → G) : Prop where
  /-- They multiply. -/
  trans : ∀ y, D y 2 0 = D y 2 1 * D y 1 0
  /-- The broken side of a gap. -/
  across : ∀ g, D (.inr (.inl (g, true))) 2 0 = D (.inr (.inl (g, false))) 2 0
  /-- The other sides. -/
  side : ∀ y y' a b a' b', (turnedTable n y).1 a = (turnedTable n y').1 a' →
    (turnedTable n y).1 b = (turnedTable n y').1 b' →
    (∀ l, s((turnedTable n y).1 a, (turnedTable n y).1 b) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l)) →
    s((turnedTable n y).1 a, (turnedTable n y).1 b) ≠ s(Vertex.bottom, Vertex.top) →
    D y a b = D y' a' b'

/-- The corners of a triangle of the turned row. -/
theorem turnedTable_corners (y : Index n) : (turnedTable n y).1 =
    match y with
    | .inr (.inl (g, true)) => ![.bottom, gapRight g, .top]
    | .inr (.inl (g, false)) => ![.bottom, gapLeft g, .top]
    | z => corner z := by
  rcases y with ⟨l, b⟩ | ⟨g, b⟩ | b
  · rfl
  · cases b
    · exact (lower_gapFlip g).2
    · exact (lower_gapFlip g).1
  · rfl

variable {G : Type*} [Group G] {deg : J → G} {st : J → J → J → Finset I₀}
  (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c) (r : RimLabels J) (x₀ : RowSlot J I₀)
  {D : Index n → Fin 3 → Fin 3 → G} (hD : IsTurnedDegree D) (hl : Fin n → J × J)

include hdeg hD in
/-- **The degrees of the sides of a turned row with states** are those given, when those on the
rim, on the slits and at the cuts are. -/
theorem deg_turnedColouring (x : RowIndex J I₀ n)
    (hst : ∀ y, (turnedColouring r hl (x.labels x₀) y).2 ∈
      st ((turnedColouring r hl (x.labels x₀) y).1 0) ((turnedColouring r hl (x.labels x₀) y).1 1)
        ((turnedColouring r hl (x.labels x₀) y).1 2))
    (hcut : ∀ l, deg (x.2.2 l).cut = D (.inl (l, false)) 2 0)
    (hbottom : ((x.labels x₀).shift n).firstDown = r.bottomRight)
    (hhi : ∀ l, deg (hl l).1 = D (.inl (l, true)) 1 0)
    (hlo : ∀ l, deg (hl l).2 = D (.inl (l, false)) 2 1)
    (h₁ : deg r.leftSide = D (.inr (.inr false)) 2 1)
    (h₂ : deg r.bottomLeft = D (.inr (.inr false)) 1 0)
    (h₃ : deg r.bottomRight = D (.inr (.inl (Fin.last n, true))) 1 0)
    (h₅ : deg r.topRight = D (.inr (.inr true)) 2 1)
    (h₄ : deg r.rightSide = D (.inr (.inr true)) 1 0)
    (y : Index n) (m : Fin 3) :
    deg ((turnedColouring r hl (x.labels x₀) y).1 m) = D y (m.succAbove 1) (m.succAbove 0) := by
  set z := x.labels x₀
  set c := turnedColouring r hl z
  have rc : ∀ y, deg ((c y).1 1) = deg ((c y).1 0) * deg ((c y).1 2) := fun y =>
    hdeg _ _ _ _ (hst y)
  have slot : ∀ l : Fin n, z.slot l = x.2.2 l := fun l => dif_pos l.isLt
  have hgap : ∀ k (g : Fin (n + 1)), g.val + k = n →
      deg (z.shift g).firstUp = D (.inr (.inl (g, true))) 2 1 ∧
        deg (z.shift g).firstDown = D (.inr (.inl (g, true))) 1 0 := by
    intro k
    induction k with
    | zero =>
      intro g hg
      obtain rfl : g = Fin.last n := Fin.ext hg
      constructor
      · have h := rc (.inr (.inr true))
        simp only [c, turnedColouring, rowColouring, Matrix.cons_val] at h
        rw [Fin.val_last, h, h₅, h₄, ← hD.trans]
        refine hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_ <;>
          simp [turnedTable_corners, corner_end, gapRight]
      · rw [Fin.val_last, hbottom, h₃]
    | succ k ih =>
      intro g hg
      obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.castSucc = g :=
        ⟨⟨g, by omega⟩, Fin.ext rfl⟩
      obtain ⟨hu, hd⟩ := ih i.succ (by simp at hg ⊢; omega)
      obtain ⟨q₁, q₂, q₃, q₄, -, -, q₇⟩ := shift_labels_succ r x₀ x i
      rw [Fin.val_succ] at hu hd
      have hacr : deg (x.2.2 i).across = D (.inr (.inl (i.succ, false))) 2 0 := by
        have h := rc (.inr (.inl (i.succ, true)))
        simp only [c, z, turnedColouring, turnedGapColours, Fin.val_succ, q₂, q₃, q₄,
          Matrix.cons_val, cond_true] at h
        rw [q₃] at hu
        rw [q₄] at hd
        rw [h, hu, hd, ← hD.trans, hD.across]
      have hlow : deg (x.2.2 i).cut = D (.inr (.inl (i.succ, false))) 1 0 := by
        refine (hcut i).trans (hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_) <;>
          simp [turnedTable_corners, corner_slot, gapLeft, Fin.succ_ne_zero]
      have hupR : deg (x.2.2 i).upRight = D (.inr (.inl (i.succ, false))) 2 1 := by
        have h := rc (.inr (.inl (i.succ, false)))
        simp only [c, z, turnedColouring, turnedGapColours, Fin.val_succ, q₁, q₂, q₇,
          Matrix.cons_val, cond_false] at h
        rw [hacr, hlow, hD.trans] at h
        exact (mul_right_cancel h).symm
      constructor
      · have h := rc (.inl (i, true))
        simp only [c, z, turnedColouring, rowColouring, Matrix.cons_val] at h
        rw [slot] at h
        rw [Fin.val_castSucc, h, hupR, hhi]
        rw [show D (.inr (.inl (i.succ, false))) 2 1 = D (.inl (i, true)) 2 1 from by
          refine hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_ <;>
            simp [turnedTable_corners, corner_slot, gapLeft, Fin.succ_ne_zero], ← hD.trans]
        refine hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_ <;>
          simp [turnedTable_corners, corner_slot, gapRight]
      · have h := rc (.inl (i, false))
        simp only [c, z, turnedColouring, rowColouring, Matrix.cons_val] at h
        rw [slot, hlo, hcut, hD.trans] at h
        rw [Fin.val_castSucc, ← mul_left_cancel h]
        refine hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_ <;>
          simp [turnedTable_corners, corner_slot, gapRight]
  have hlow : ∀ g : Fin (n + 1),
      deg (z.shift g).firstLow = D (.inr (.inl (g, false))) 1 0 := by
    intro g
    cases g using Fin.cases with
    | zero =>
      have h := rc (.inr (.inr false))
      simp only [c, turnedColouring, rowColouring, Matrix.cons_val] at h
      rw [Fin.val_zero, RowLabels.shift, h, h₁, h₂, ← hD.trans]
      refine hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_ <;>
        simp [turnedTable_corners, corner_end, gapLeft]
    | succ i =>
      rw [Fin.val_succ, (shift_labels_succ r x₀ x i).1, hcut i]
      refine hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_ <;>
        simp [turnedTable_corners, corner_slot, gapLeft, Fin.succ_ne_zero]
  have hacr : ∀ g : Fin (n + 1),
      deg (z.shift g).firstAcross = D (.inr (.inl (g, false))) 2 0 := by
    intro g
    have h := rc (.inr (.inl (g, true)))
    simp only [c, turnedColouring, turnedGapColours, Matrix.cons_val, cond_true] at h
    rw [h, (hgap (n - g) g (by omega)).1, (hgap (n - g) g (by omega)).2, ← hD.trans, hD.across]
  have htop : ∀ g : Fin (n + 1), deg (z.topAt r.topLeft g) = D (.inr (.inl (g, false))) 2 1 := by
    intro g
    have h := rc (.inr (.inl (g, false)))
    simp only [c, turnedColouring, turnedGapColours, Matrix.cons_val, cond_false] at h
    rw [hacr g, hlow g, hD.trans] at h
    exact (mul_right_cancel h).symm
  rcases y with ⟨i, b⟩ | ⟨g, b⟩ | b
  · obtain ⟨hu, hd⟩ := hgap (n - i) i.castSucc (by rw [Fin.val_castSucc]; omega)
    rw [Fin.val_castSucc] at hu hd
    cases b
    · fin_cases m
      · exact hlo i
      · exact (congrArg (fun s => deg (RowSlot.cut s)) (slot i)).trans (hcut i)
      · refine hd.trans (hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_) <;>
          simp [turnedTable_corners, corner_slot, gapRight, Fin.succAbove]
    · fin_cases m
      · refine Eq.trans (b := D (.inr (.inl (i.succ, false))) 2 1) ?_
          (hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_)
        · have := htop i.succ
          rwa [Fin.val_succ] at this
        all_goals simp [turnedTable_corners, corner_slot, gapLeft, Fin.succ_ne_zero, Fin.succAbove]
      · refine hu.trans (hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_) <;>
          simp [turnedTable_corners, corner_slot, gapRight, Fin.succAbove]
      · exact hhi i
  · obtain ⟨hu, hd⟩ := hgap (n - g) g (by omega)
    cases b <;> fin_cases m
    exacts [htop g, hacr g, hlow g, hu, (hacr g).trans (hD.across g).symm, hd]
  · cases b
    · fin_cases m
      · exact h₁
      · refine (hlow 0).trans (hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_) <;>
          simp [turnedTable_corners, corner_end, gapLeft]
      · exact h₂
    · fin_cases m
      · exact h₅
      · refine (hgap 0 (Fin.last n) (by simp)).1.trans
          (hD.side _ _ _ _ _ _ ?_ ?_ (fun l => ?_) ?_) <;>
          simp [turnedTable_corners, corner_end, gapRight]
      · exact h₄

/-- **The colours of the labels of a turned row have one label at every common side.** -/
theorem sharedTurned_turnedColouring (x : RowLabels J I₀)
    (hd : (x.shift n).firstDown = r.bottomRight) :
    SharedTurned (turnedColouring r hl x) := by
  set β : Fin 6 → J := ![r.topLeft, r.leftSide, r.bottomLeft, r.bottomRight, r.rightSide,
    r.topRight]
  have key : ∀ (y : Index n) (m : Fin 3),
      (∀ l, sidePair (turnedTable n y) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) →
      sidePair (turnedTable n y) m ≠ s(Vertex.bottom, Vertex.top) →
      (turnedColouring r hl x y).1 m =
        sideLabel β x ((turnedTable n y).1 (m.succAbove 0))
          ((turnedTable n y).1 (m.succAbove 1)) := by
    intro y m hl' hb
    have hd' : (x.shift n).firstDown = β 3 := hd
    rcases y with ⟨i, b⟩ | ⟨⟨g, hg⟩, b⟩ | b
    · cases b <;> fin_cases m <;>
        simp [sidePair, turnedTable_corners, corner_slot, Fin.succAbove, turnedColouring,
          rowColouring, sideLabel] at hl' hb ⊢
    · have h₀ : x.shift 0 = x := rfl
      have hs := fun i => shift_succ_eq i x
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hg) with rfl | hlt <;> rcases g with _ | g <;>
        cases b <;> fin_cases m <;>
        simp_all [sidePair, turnedTable_corners, Fin.succAbove, gapLeft, gapRight, Fin.ext_iff,
          Nat.ne_of_lt, turnedColouring, turnedGapColours, sideLabel, RowLabels.topAt, β]
    · cases b <;> fin_cases m <;>
        simp [turnedTable_corners, corner_end, Fin.succAbove, turnedColouring,
          rowColouring, sideLabel, β]
  refine ⟨fun g => rfl, fun y y' m m' e hne hb => ?_⟩
  rw [key y m hne hb, key y' m' (fun l => e ▸ hne l) (e ▸ hb)]
  rcases Sym2.eq_iff.1 e with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · rw [e₀, e₁]
  · rw [e₀, e₁, sideLabel_comm]

include hdeg in
/-- **The colourings of the turned row are the turned rows with states**: those with the degrees
of the sides, states, one label at common sides and the given labels on the rim and the slits. -/
theorem exists_turnedSet_iff [Fintype J] [Fintype I₀]
    (ts : List (G × J × J)) {E : Index ts.length → Fin 3 → Fin 3 → G} (hE : IsTurnedDegree E)
    (hts : ∀ l, (ts.get l).1 = E (.inl (l, false)) 2 0)
    (hhi : ∀ l, deg (ts.get l).2.1 = E (.inl (l, true)) 1 0)
    (hlo : ∀ l, deg (ts.get l).2.2 = E (.inl (l, false)) 2 1)
    (h₁ : deg r.leftSide = E (.inr (.inr false)) 2 1)
    (h₂ : deg r.bottomLeft = E (.inr (.inr false)) 1 0)
    (h₃ : deg r.bottomRight = E (.inr (.inl (Fin.last ts.length, true))) 1 0)
    (h₅ : deg r.topRight = E (.inr (.inr true)) 2 1)
    (h₄ : deg r.rightSide = E (.inr (.inr true)) 1 0)
    (σ : Index ts.length → (Fin 3 → J) × I₀) :
    (∃ x ∈ turnedSet deg st r ts x₀,
        turnedColouring r (fun l => (ts.get l).2) (x.labels x₀) = σ) ↔
      (∀ y, (∀ m, deg ((σ y).1 m) = E y (m.succAbove 1) (m.succAbove 0)) ∧
        (σ y).2 ∈ st ((σ y).1 0) ((σ y).1 1) ((σ y).1 2)) ∧
      SharedTurned σ ∧
      ((σ (.inr (.inl (0, false)))).1 0 = r.topLeft ∧
        (σ (.inr (.inl (Fin.last ts.length, true)))).1 2 = r.bottomRight) ∧
      ((σ (.inr (.inr false))).1 0 = r.leftSide ∧ (σ (.inr (.inr false))).1 2 = r.bottomLeft) ∧
      ((σ (.inr (.inr true))).1 0 = r.topRight ∧ (σ (.inr (.inr true))).1 2 = r.rightSide) ∧
      ∀ l, (σ (.inl (l, true))).1 2 = (ts.get l).2.1 ∧
        (σ (.inl (l, false))).1 0 = (ts.get l).2.2 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hst, hcut, hd⟩ := (isTurnedLabels_iff r x₀ deg st ts x).1 ((mem_turnedSet ts x₀ x).1 hx)
    exact ⟨fun y => ⟨fun m => deg_turnedColouring hdeg r x₀ hE _ x hst
        (fun l => (hcut l).trans (hts l)) hd hhi hlo h₁ h₂ h₃ h₅ h₄ y m, hst y⟩,
      sharedTurned_turnedColouring r _ _ hd, ⟨rfl, hd⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      fun l => ⟨rfl, rfl⟩⟩
  · rintro ⟨h, hsh, ⟨htop, hbot⟩, hleft, hright, hslit⟩
    have e := turnedColouring_readTurned r (fun l => (ts.get l).2) x₀ hsh htop hleft hright hslit
    refine ⟨readTurned σ, (mem_turnedSet ts x₀ _).2
      ((isTurnedLabels_iff r x₀ deg st ts _).2 ⟨fun y => ?_, fun l => ?_, ?_⟩), e⟩
    · rw [e]
      exact (h y).2
    · rw [hts]
      exact (h (.inl (l, false))).1 1
    · obtain ⟨-, -, ed, -, -⟩ := shift_readTurned x₀ r σ (Fin.last ts.length)
      exact ed.trans hbot

end FieldTheoryResults.CutBook

end
