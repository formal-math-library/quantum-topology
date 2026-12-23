/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookStateSum

/-!
# The colourings of a row of slits are the labels of rows

When states join only labels whose degrees multiply, labels of a row that have their states and
the degrees of the cuts have at every side the degree of that side in the open book, because the
degrees of the rim and of the slits determine the others from the right end of the row.  So the
colours of the labels of a row determine them.

## Main results

* `FieldTheoryResults.SurgeryHQFT.isSlotsLabels_iff`: the states of a part of a row, triangle by triangle.
* `FieldTheoryResults.SurgeryHQFT.readLabels_rowColouring`: colours of labels of a row determine them.
-/

open Set Function StateSum DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex rimPair)
open DefectTQFT.BookPage (corner corner_slot corner_gap corner_end gap_ne_slit IsEdgeDegree)

universe w'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Labels

variable {G J I₀ : Type*} (deg : J → G) (st : J → J → J → Finset I₀) (r : RimLabels J)

/-- **The states of a part of a row, triangle by triangle.** -/
theorem isSlotsLabels_iff : ∀ (ts : List (G × J × J)) (z : RowLabels J I₀),
    IsSlotsLabels deg st r ts z.slot z.firstUp z.firstDown (z.state 3) ↔
      (∀ l (h : l < ts.length), deg (z.slot l).cut = ts[l].1 ∧
        (z.slot l).state 0 ∈ st (z.slot l).upRight (z.shift l).firstUp ts[l].2.1 ∧
        (z.slot l).state 1 ∈ st ts[l].2.2 (z.slot l).cut (z.shift l).firstDown ∧
        (z.slot l).state 2 ∈ st (z.slot l).upRight (z.slot l).nextUp (z.slot l).across ∧
        (z.slot l).state 3 ∈ st (z.slot l).across (z.slot l).cut (z.slot l).nextLow) ∧
      (z.shift ts.length).firstDown = r.bottomRight ∧
        z.state 3 ∈ st r.topRight (z.shift ts.length).firstUp r.rightSide
  | [], z => by simp [IsSlotsLabels, RowLabels.shift]
  | t :: ts, z => by
    simp only [IsSlotsLabels]
    have ih := isSlotsLabels_iff ts z.tail
    simp only [RowLabels.tail] at ih
    rw [show ((z.state 3 : I₀)) = ![(z.slot 0).state 2, (z.slot 0).state 3, z.state 2, z.state 3] 3
      from rfl, ih]
    constructor
    · rintro ⟨h₀, h, hd, hi⟩
      refine ⟨fun l hl => ?_, hd, hi⟩
      cases l with
      | zero => exact h₀
      | succ l => exact h l (Nat.lt_of_succ_lt_succ hl)
    · rintro ⟨h, hd, hi⟩
      exact ⟨h 0 (Nat.succ_pos _), fun l hl => h (l + 1) (Nat.succ_lt_succ hl), hd, hi⟩

variable {n : ℕ} (r : RimLabels J) (hl : Fin n → J × J) (E : Fin n → G)

/-- **The labels of a row have a state at every triangle**, the cuts their degrees and the last
gap the side of the rim below it. -/
theorem isRowLabels_iff (x : RowLabels J I₀) :
    IsRowLabels deg st r (List.ofFn fun i => (E i, hl i)) x ↔
      (∀ y, (rowColouring r hl x y).2 ∈ st ((rowColouring r hl x y).1 0)
        ((rowColouring r hl x y).1 1) ((rowColouring r hl x y).1 2)) ∧
      (∀ l : Fin n, deg (x.slot l).cut = E l) ∧ (x.shift n).firstDown = r.bottomRight := by
  simp only [IsRowLabels, isSlotsLabels_iff, List.length_ofFn, List.getElem_ofFn]
  have hs := fun i => (shift_succ_eq i x)
  constructor
  · rintro ⟨h₀, h₁, h₂, h, hd, hi⟩
    refine ⟨fun y => ?_, fun l => ?_, hd⟩
    · rcases y with ⟨l, b⟩ | ⟨⟨g, hg⟩, b⟩ | b
      · have := h l l.isLt
        cases b
        exacts [this.2.2.1, this.2.1]
      · cases g with
        | zero =>
          cases b
          · simpa [rowColouring, gapColours, RowLabels.shift] using h₁
          · simpa [rowColouring, gapColours, RowLabels.shift, RowLabels.topAt] using h₀
        | succ g =>
          have := h g (Nat.lt_of_succ_lt_succ hg)
          cases b
          · simpa [rowColouring, gapColours, hs, RowLabels.topAt] using this.2.2.2.2
          · simpa [rowColouring, gapColours, hs, RowLabels.topAt] using this.2.2.2.1
      · cases b
        · simpa [rowColouring] using h₂
        · simpa [rowColouring] using hi
    · have := (h l l.isLt).1
      simpa using this
  · rintro ⟨h, hc, hd⟩
    refine ⟨?_, ?_, ?_, fun l hl' => ?_, hd, ?_⟩
    · simpa [rowColouring, gapColours, RowLabels.shift, RowLabels.topAt] using
        h (.inr (.inl (0, true)))
    · simpa [rowColouring, gapColours, RowLabels.shift] using h (.inr (.inl (0, false)))
    · simpa [rowColouring] using h (.inr (.inr false))
    · refine ⟨hc ⟨l, hl'⟩, ?_, ?_, ?_, ?_⟩
      · simpa [rowColouring] using h (.inl (⟨l, hl'⟩, true))
      · simpa [rowColouring] using h (.inl (⟨l, hl'⟩, false))
      · simpa [rowColouring, gapColours, hs, RowLabels.topAt] using
          h (.inr (.inl (⟨l + 1, Nat.succ_lt_succ hl'⟩, true)))
      · simpa [rowColouring, gapColours, hs, RowLabels.topAt] using
          h (.inr (.inl (⟨l + 1, Nat.succ_lt_succ hl'⟩, false)))
    · simpa [rowColouring] using h (.inr (.inr true))

/-- The six sides of the rim in the row have the labels of the rim, when the last gap ends at
the bottom right one. -/
theorem rowColouring_rim (β : Fin 6 → J) (x : RowLabels J I₀)
    (hd : (x.shift n).firstDown = β 3) (y : Index n) (m : Fin 3) (l : Fin 6)
    (e : sidePair (rowTable n (number n y)) m = s((rimPair n l).1, (rimPair n l).2)) :
    (rowColouring (rowRim β) hl x y).1 m = β l := by
  change s(corner y (m.succAbove 0), corner y (m.succAbove 1)) = _ at e
  rcases y with ⟨i, b⟩ | ⟨⟨g, hg⟩, b⟩ | b
  · cases b <;> fin_cases m <;> fin_cases l <;>
      simp [corner_slot, Fin.succAbove, rimPair, Model.rimEdges] at e
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hg) with rfl | hlt <;> rcases g with _ | g <;>
      cases b <;> fin_cases m <;> fin_cases l <;>
      simp_all [corner_gap, Fin.succAbove, rimPair, Model.rimEdges, gapLeft, gapRight, Fin.ext_iff,
        Nat.ne_of_lt, rowColouring, gapColours, rowRim, RowLabels.shift, RowLabels.topAt]
  · cases b <;> fin_cases m <;> fin_cases l <;>
      simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges] at e ⊢ <;>
      simp_all [rowColouring, rowRim]

/-- The halves of the slits in the row have the labels of the slits. -/
theorem rowColouring_slit {ι : Type} (lab : Fin n → ι) (σ : ι × Bool → J) (r : RimLabels J)
    (x : RowLabels J I₀) (y : Index n) (m : Fin 3) (l : Fin n)
    (e : sidePair (rowTable n (number n y)) m = s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    (rowColouring r (slitPair lab σ) x y).1 m =
      σ (lab l, Model.side (rowStage n) (number n y) l) := by
  change s(corner y (m.succAbove 0), corner y (m.succAbove 1)) = _ at e
  rcases y with ⟨i, b⟩ | ⟨g, b⟩ | b
  · cases b <;> fin_cases m <;>
      simp [corner_slot, Fin.succAbove] at e <;> subst e <;>
      simp [rowColouring, slitPair, Model.side, rowStage, row, Fin.exists_fin_succ]
  · exfalso
    cases b <;> fin_cases m <;> simp [corner_gap, Fin.succAbove] at e
    all_goals exact gap_ne_slit g l (Sym2.eq_iff.2 e)
  · exfalso
    cases b <;> fin_cases m <;> simp [corner_end, Fin.succAbove] at e

/-- The label at the side between two vertices of a row. -/
def sideLabel (β : Fin 6 → J) (x : RowLabels J I₀) : Vertex n → Vertex n → J
  | .top, .leftUp | .leftUp, .top => β 0
  | .leftUp, .leftDown | .leftDown, .leftUp => β 1
  | .leftDown, .bottom | .bottom, .leftDown => β 2
  | .bottom, .rightDown | .rightDown, .bottom => β 3
  | .rightDown, .rightUp | .rightUp, .rightDown => β 4
  | .rightUp, .top | .top, .rightUp => β 5
  | .bottom, .leftUp | .leftUp, .bottom => x.firstLow
  | .bottom, .rightEnd l | .rightEnd l, .bottom => (x.slot l).cut
  | .bottom, .leftEnd l | .leftEnd l, .bottom => (x.shift l).firstDown
  | .top, .leftEnd l | .leftEnd l, .top => (x.shift l).firstUp
  | .top, .rightEnd l | .rightEnd l, .top => (x.slot l).upRight
  | .top, .rightDown | .rightDown, .top => (x.shift n).firstUp
  | .leftEnd l, .rightEnd _ | .rightEnd _, .leftEnd l => (x.shift l).firstAcross
  | .leftEnd l, .leftUp | .leftUp, .leftEnd l => (x.shift l).firstAcross
  | .rightDown, .rightEnd _ | .rightEnd _, .rightDown => (x.shift n).firstAcross
  | .rightDown, .leftUp | .leftUp, .rightDown => (x.shift n).firstAcross
  | _, _ => β 0

/-- The label of a pair of vertices does not depend on their order. -/
theorem sideLabel_comm (β : Fin 6 → J) (x : RowLabels J I₀) (u v : Vertex n) :
    sideLabel β x u v = sideLabel β x v u := by
  cases u <;> cases v <;> rfl

/-- A side that is no slit has the label of its two ends. -/
theorem rowColouring_eq_sideLabel (β : Fin 6 → J) (hl : Fin n → J × J) (x : RowLabels J I₀)
    (hd : (x.shift n).firstDown = β 3) (y : Index n) (m : Fin 3)
    (hne : ∀ l, sidePair (rowTable n (number n y)) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    (rowColouring (rowRim β) hl x y).1 m =
      sideLabel β x (corner y (m.succAbove 0)) (corner y (m.succAbove 1)) := by
  change ∀ l, s(corner y (m.succAbove 0), corner y (m.succAbove 1)) ≠ _ at hne
  rcases y with ⟨i, b⟩ | ⟨⟨g, hg⟩, b⟩ | b
  · cases b <;> fin_cases m <;>
      simp [corner_slot, Fin.succAbove, rowColouring, sideLabel] at hne ⊢
  · have h₀ : x.shift 0 = x := rfl
    have hs := fun i => shift_succ_eq i x
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hg) with rfl | hlt <;> rcases g with _ | g <;>
      cases b <;> fin_cases m <;>
      simp_all [corner_gap, Fin.succAbove, gapLeft, gapRight, Fin.ext_iff, Nat.ne_of_lt,
        rowColouring, gapColours, rowRim, sideLabel, RowLabels.topAt]
  · cases b <;> fin_cases m <;> simp [corner_end, Fin.succAbove, rowColouring, rowRim, sideLabel]

/-- **The colours of labels of a row have one label at every common side.** -/
theorem rowColouring_sidesShared (β : Fin 6 → J) (hl : Fin n → J × J) (x : RowLabels J I₀)
    (hd : (x.shift n).firstDown = β 3) :
    SidesShared (fun y => rowTable n (number n y)) (rowColouring (rowRim β) hl x) := by
  intro y y' m m' e hne
  rw [rowColouring_eq_sideLabel β hl x hd y m hne,
    rowColouring_eq_sideLabel β hl x hd y' m' fun l => e ▸ hne l]
  rcases Sym2.eq_iff.1 (show s(corner y (m.succAbove 0), corner y (m.succAbove 1)) =
      s(corner y' (m'.succAbove 0), corner y' (m'.succAbove 1)) from e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, sideLabel_comm]

end Labels

section Read

variable {J I₀ : Type*} {n : ℕ}

/-- **Reading the colours of labels of a row** gives them back up to its last slit. -/
theorem readLabels_rowColouring (r : RimLabels J) (hl : Fin n → J × J) (x : RowLabels J I₀) :
    (readLabels (rowColouring r hl x)).firstLow = x.firstLow ∧
      (readLabels (rowColouring r hl x)).firstAcross = x.firstAcross ∧
      (readLabels (rowColouring r hl x)).firstUp = x.firstUp ∧
      (readLabels (rowColouring r hl x)).firstDown = x.firstDown ∧
      (readLabels (rowColouring r hl x)).state = x.state ∧
      ∀ l < n, (readLabels (rowColouring r hl x)).slot l = x.slot l := by
  have h₀ : x.shift 0 = x := rfl
  have hs := fun i => shift_succ_eq i x
  refine ⟨?_, ?_, ?_, ?_, funext fun q => ?_, fun l hl' => ?_⟩
  iterate 4 simp [readLabels, rowColouring, gapColours, h₀]
  · fin_cases q <;> simp [readLabels, rowColouring, gapColours, h₀]
  · simp [readLabels, rowColouring, gapColours, hl', hs, rowSlot_eta]

end Read

section Degrees

variable {G : Type*} [Group G] {J I₀ : Type*} {ι : Type} {deg : J → G} {st : J → J → J → Finset I₀}
  (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c) {n : ℕ} {d : ι → G} {lab : Fin n → ι}
  {D : Index n → Fin 3 → Fin 3 → G} (hD : IsEdgeDegree d lab D)
  (htrans : ∀ y a b c, D y a c = D y a b * D y b c)

include hdeg hD htrans

/-- **The degrees of the sides of a row are those of the book** when those of the rim and of the
slits are. -/
theorem deg_rowColouring (β : Fin 6 → J) (hl : Fin n → J × J) (x : RowLabels J I₀)
    (hx : IsRowLabels deg st (rowRim β) (List.ofFn fun i => (D (.inl (i, false)) 2 0, hl i)) x)
    (hrim : ∀ y m p, sidePair (rowTable n (number n y)) m = s((rimPair n p).1, (rimPair n p).2) →
      deg (β p) = D y (m.succAbove 1) (m.succAbove 0))
    (hhi : ∀ i, deg (hl i).1 = D (.inl (i, true)) 1 0)
    (hlo : ∀ i, deg (hl i).2 = D (.inl (i, false)) 2 1)
    (y : Index n) (m : Fin 3) :
    deg ((rowColouring (rowRim β) hl x y).1 m) = D y (m.succAbove 1) (m.succAbove 0) := by
  obtain ⟨hst, hcut, hd⟩ := (isRowLabels_iff deg st _ hl _ x).1 hx
  set c := rowColouring (rowRim β) hl x
  set e : Index n → Fin 3 → G := fun y m => D y (m.succAbove 1) (m.succAbove 0)
  have re : ∀ y, e y 1 = e y 0 * e y 2 := fun y => htrans y 2 1 0
  have rc : ∀ y, deg ((c y).1 1) = deg ((c y).1 0) * deg ((c y).1 2) := fun y =>
    hdeg _ _ _ _ (hst y)
  have hcg : ∀ y m y' m', corner y (Fin.succAbove m 1) = corner y' (Fin.succAbove m' 1) →
      corner y (Fin.succAbove m 0) = corner y' (Fin.succAbove m' 0) →
      (∀ j, s(corner y (Fin.succAbove m 1), corner y (Fin.succAbove m 0)) ≠
        s(Vertex.leftEnd j, Vertex.rightEnd j)) → e y m = e y' m' :=
    fun _ _ _ _ h₁ h₂ h₃ => hD.congr _ _ _ _ _ _ h₁ h₂ h₃
  -- the two sides before every gap, from the right end
  have hgap : ∀ k (g : Fin (n + 1)), g.val + k = n →
      deg (x.shift g).firstUp = e (.inr (.inl (g, true))) 1 ∧
        deg (x.shift g).firstDown = e (.inr (.inl (g, false))) 2 := by
    intro k
    induction k with
    | zero =>
      intro g hg
      obtain rfl : g = Fin.last n := Fin.ext hg
      constructor
      · have h := rc (.inr (.inr true))
        have h₀ : deg (β 5) = e (.inr (.inr true)) 0 := hrim _ 0 5 (by
          show s(corner _ _, corner _ _) = _
          simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
        have h₂ : deg (β 4) = e (.inr (.inr true)) 2 := hrim _ 2 4 (by
          show s(corner _ _, corner _ _) = _
          simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
        simp only [c, rowColouring, rowRim, Matrix.cons_val] at h
        rw [Fin.val_last, h, h₀, h₂, ← re]
        refine hcg _ _ _ _ ?_ ?_ fun j => ?_ <;>
          simp [corner_end, corner_gap, Fin.succAbove, gapRight]
      · rw [Fin.val_last, hd]
        exact hrim _ 2 3 (by
          show s(corner _ _, corner _ _) = _
          simp [corner_gap, Fin.succAbove, rimPair, Model.rimEdges, gapRight])
    | succ k ih =>
      intro g hg
      have hgn : g.val < n := by omega
      obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.castSucc = g := ⟨⟨g, hgn⟩, Fin.ext rfl⟩
      obtain ⟨hu, hd'⟩ := ih i.succ (by simp at hg ⊢; omega)
      set gF : Index n := .inr (.inl (i.succ, false))
      set gT : Index n := .inr (.inl (i.succ, true))
      set sF : Index n := .inl (i, false)
      set sT : Index n := .inl (i, true)
      have hsh := shift_succ_eq i.val x
      have hcut' : deg (x.slot i).cut = e gF 1 := (hcut i).trans
        (hcg sF 1 gF 1 (by simp [sF, gF, corner_slot, corner_gap, Fin.succAbove, gapLeft,
            Fin.succ_ne_zero])
          (by simp [sF, gF, corner_slot, corner_gap, Fin.succAbove])
          fun j => by simp [sF, corner_slot, Fin.succAbove])
      have hacr : deg (x.slot i).across = e gF 0 := by
        have h := rc gF
        simp only [c, gF, rowColouring, gapColours, Fin.val_succ, hsh, RowLabels.topAt,
          Matrix.cons_val, cond_false] at h
        simp only [Fin.val_succ, hsh] at hd'
        rw [hcut', hd', re] at h
        exact (mul_right_cancel h).symm
      have hupR : deg (x.slot i).upRight = e gT 0 := by
        have h := rc gT
        simp only [c, gT, rowColouring, gapColours, Fin.val_succ, hsh, RowLabels.topAt,
          Matrix.cons_val, cond_true] at h
        simp only [Fin.val_succ, hsh] at hu
        rw [hu, hacr, re, hcg gF 0 gT 2 (by simp [gF, gT, corner_gap, Fin.succAbove])
          (by simp [gF, gT, corner_gap, Fin.succAbove])
          (fun j => by simpa [gF, corner_gap, Fin.succAbove, Sym2.eq_swap] using
            gap_ne_slit i.succ j)] at h
        exact (mul_right_cancel h).symm
      constructor
      · have h := rc sT
        simp only [c, sT, rowColouring, Matrix.cons_val] at h
        rw [Fin.val_castSucc, h, hupR, hhi i, show D (.inl (i, true)) 1 0 = e sT 2 from rfl,
          hcg gT 0 sT 0 (by simp [sT, gT, corner_slot, corner_gap, Fin.succAbove])
            (by simp [sT, gT, corner_slot, corner_gap, Fin.succAbove, gapLeft, Fin.succ_ne_zero])
            (fun j => by simp [gT, corner_gap, Fin.succAbove]), ← re]
        refine hcg _ _ _ _ ?_ ?_ fun j => ?_ <;>
          simp [sT, corner_slot, corner_gap, Fin.succAbove, gapRight]
      · have h := rc sF
        simp only [c, sF, rowColouring, Matrix.cons_val] at h
        rw [hlo i, hcut i, show D (.inl (i, false)) 2 0 = e sF 1 from rfl,
          show D (.inl (i, false)) 2 1 = e sF 0 from rfl, re] at h
        rw [Fin.val_castSucc, ← mul_left_cancel h]
        refine hcg _ _ _ _ ?_ ?_ fun j => ?_ <;>
          simp [sF, corner_slot, corner_gap, Fin.succAbove, gapRight]
  have hlow : ∀ g : Fin (n + 1),
      deg (x.shift g).firstLow = e (.inr (.inl (g, false))) 1 := by
    intro g
    cases g using Fin.cases with
    | zero =>
      have h := rc (.inr (.inr false))
      simp only [c, rowColouring, rowRim, Matrix.cons_val] at h
      have h₀ : deg (β 1) = e (.inr (.inr false)) 0 := hrim _ 0 1 (by
        show s(corner _ _, corner _ _) = _
        simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
      have h₂ : deg (β 2) = e (.inr (.inr false)) 2 := hrim _ 2 2 (by
        show s(corner _ _, corner _ _) = _
        simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
      rw [Fin.val_zero, RowLabels.shift, h, h₀, h₂, ← re]
      refine hcg _ _ _ _ ?_ ?_ fun j => ?_ <;>
        simp [corner_end, corner_gap, Fin.succAbove, gapLeft]
    | succ i =>
      rw [Fin.val_succ, shift_succ_eq i.val x]
      refine (hcut i).trans (hcg _ 1 _ _ ?_ ?_ fun j => ?_) <;>
        simp [corner_slot, corner_gap, Fin.succAbove, gapLeft, Fin.succ_ne_zero]
  have hacr : ∀ g : Fin (n + 1),
      deg (x.shift g).firstAcross = e (.inr (.inl (g, false))) 0 := by
    intro g
    have h := rc (.inr (.inl (g, false)))
    simp only [c, rowColouring, gapColours, Matrix.cons_val, cond_false] at h
    rw [hlow g, (hgap (n - g) g (by omega)).2, re] at h
    exact (mul_right_cancel h).symm
  have hmid : ∀ g : Fin (n + 1), e (.inr (.inl (g, false))) 0 = e (.inr (.inl (g, true))) 2 :=
    fun g => hcg _ _ _ _ (by simp [corner_gap, Fin.succAbove])
      (by simp [corner_gap, Fin.succAbove])
      fun j => by simpa [corner_gap, Fin.succAbove, Sym2.eq_swap] using gap_ne_slit g j
  have htop : ∀ g : Fin (n + 1), deg (x.topAt (β 0) g) = e (.inr (.inl (g, true))) 0 := by
    intro g
    have h := rc (.inr (.inl (g, true)))
    simp only [c, rowColouring, gapColours, rowRim, Matrix.cons_val, cond_true] at h
    rw [(hgap (n - g) g (by omega)).1, hacr g, hmid g, re] at h
    exact (mul_right_cancel h).symm
  rcases y with ⟨i, b⟩ | ⟨g, b⟩ | b
  · obtain ⟨hu, hd'⟩ := hgap (n - i) i.castSucc (by rw [Fin.val_castSucc]; omega)
    rw [Fin.val_castSucc] at hu hd'
    cases b
    · fin_cases m
      · exact hlo i
      · exact hcut i
      · refine (show deg ((c (.inl (i, false))).1 2) = _ from hd').trans
            (hcg _ _ _ _ ?_ ?_ fun j => ?_) <;>
          simp [corner_slot, corner_gap, Fin.succAbove, gapRight]
    · fin_cases m
      · refine Eq.trans (b := e (.inr (.inl (i.succ, true))) 0) ?_ (hcg _ _ _ _ ?_ ?_ fun j => ?_)
        · have := htop i.succ
          rwa [Fin.val_succ, RowLabels.topAt] at this
        all_goals simp [corner_slot, corner_gap, Fin.succAbove, gapLeft, Fin.succ_ne_zero]
      · refine (show deg ((c (.inl (i, true))).1 1) = _ from hu).trans
            (hcg _ _ _ _ ?_ ?_ fun j => ?_) <;>
          simp [corner_slot, corner_gap, Fin.succAbove, gapRight]
      · exact hhi i
  · obtain ⟨hu, hd'⟩ := hgap (n - g) g (by omega)
    cases b <;> fin_cases m
    exacts [hacr g, hlow g, hd', htop g, hu, (hacr g).trans (hmid g)]
  · cases b
    · fin_cases m
      · exact hrim _ 0 1 (by
          show s(corner _ _, corner _ _) = _
          simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
      · refine (show deg ((c (.inr (.inr false))).1 1) = _ from hlow 0).trans
          (hcg _ _ _ _ ?_ ?_ fun j => ?_) <;> simp [corner_end, corner_gap, Fin.succAbove, gapLeft]
      · exact hrim _ 2 2 (by
          show s(corner _ _, corner _ _) = _
          simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
    · fin_cases m
      · exact hrim _ 0 5 (by
          show s(corner _ _, corner _ _) = _
          simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
      · refine (show deg ((c (.inr (.inr true))).1 1) = _
            from (hgap 0 (Fin.last n) (by simp)).1).trans
          (hcg _ _ _ _ ?_ ?_ fun j => ?_) <;> simp [corner_end, corner_gap, Fin.succAbove, gapRight]
      · exact hrim _ 2 4 (by
          show s(corner _ _, corner _ _) = _
          simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])

end Degrees

end FieldTheoryResults.SurgeryHQFT

end
