/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.InnerSides
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedSides

/-!
# The middles of the turned first stage

The middle of a side of the turned first stage is that of a side of the row, the broken side of a
gap counting as the side across it.  So it is on the boundary exactly at the rim and at the slits,
equal middles off the boundary belong to one side, and outside the segments of a layout such a side
is one of a triangle outside them or the broken side of a gap between them.

## Main definitions

* `FieldTheoryResults.CutBook.crossPair`: the ends of the side of the row with the middle of a turned side.

## Main results

* `FieldTheoryResults.CutBook.crossPair_eq_of_middle_eq`: equal middles.
* `FieldTheoryResults.CutBook.exists_boundMiddle_eq`, `FieldTheoryResults.CutBook.middle_mem_innerPage`: the boundary.
* `FieldTheoryResults.CutBook.away_or_border`: the sides outside the segments.
-/

open Function Set

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex rimPair)
open DefectTQFT.BookPage (corner corner_slot corner_gap corner_end gap_ne_slit)

variable {n : ℕ}

/-- The ends of the side of the row with the middle of a side of the turned first stage. -/
def crossPair : Index n → Fin 3 → Sym2 (Vertex n)
  | .inr (.inl (g, b)), m =>
    if m = 1 then s(gapRight g, gapLeft g) else sidePair (turnedTable n (.inr (.inl (g, b)))) m
  | y, m => sidePair (turnedTable n y) m

/-- The corners of a triangle of the row are different. -/
theorem corner_injective (y : Index n) : Injective (corner y) := by
  rcases y with ⟨k, b⟩ | ⟨g, b⟩ | b
  · cases b <;> simp only [(corner_slot k).1, (corner_slot k).2] <;> intro a c e <;>
      fin_cases a <;> fin_cases c <;> simp at e ⊢
  · have h := gapCorners_injective g
    cases b
    · rw [show corner (.inr (.inl (g, false))) = gapCorners g ∘ ![0, 1, 2] from by
        rw [(corner_gap g).1]; funext i; fin_cases i <;> rfl]
      exact h.comp (by decide)
    · rw [show corner (.inr (.inl (g, true))) = gapCorners g ∘ ![1, 2, 3] from by
        rw [(corner_gap g).2]; funext i; fin_cases i <;> rfl]
      exact h.comp (by decide)
  · cases b <;> simp only [corner_end.1, corner_end.2] <;> intro a c e <;>
      fin_cases a <;> fin_cases c <;> simp at e ⊢

variable (w : List (Fin (n - 1) × Bool))

/-- Off the gaps the first stage has the middles of the row. -/
theorem middle_of_notGap {y : Index n} (hy : ∀ g b, y ≠ .inr (.inl (g, b))) (m : Fin 3) :
    stageMiddle (turnedLayering w) 0 (number n y) m =
      (bookSchedule w).tri 0 (number n y) (edgeMiddle (m.succAbove 0) (m.succAbove 1)) :=
  DFunLike.congr_fun (turnedLayering_of_notGap w (pair_ne_number hy)).1 _

/-- **A middle of the turned first stage is one of the row.** -/
theorem exists_row_middle (y : Index n) (m : Fin 3) :
    ∃ y₁ m₁, sidePair (rowTable n (number n y₁)) m₁ = crossPair y m ∧
      stageMiddle (turnedLayering w) 0 (number n y) m =
        (bookSchedule w).tri 0 (number n y₁) (edgeMiddle (m₁.succAbove 0) (m₁.succAbove 1)) := by
  by_cases hy : ∀ g c, y ≠ .inr (.inl (g, c))
  · refine ⟨y, m, ?_, ?_⟩
    · rcases y with _ | ⟨g, c⟩ | _ <;> first | rfl | exact absurd rfl (hy g c)
    · exact middle_of_notGap w hy m
  push Not at hy
  obtain ⟨g, c, rfl⟩ := hy
  have hfaces : ∀ (c : Bool) (m : Fin 3), ∃ e m',
      s((upperFace turnOrder e).succAbove ((m' : Fin 3).succAbove 0),
        (upperFace turnOrder e).succAbove (m'.succAbove 1)) =
      if m = 1 then s(1, 2) else s((lowerFace turnOrder c).succAbove (m.succAbove 0),
        (lowerFace turnOrder c).succAbove (m.succAbove 1)) := by
    decide
  obtain ⟨e, m', hm⟩ := hfaces (!c) m
  refine ⟨.inr (.inl (g, !e)), m', ?_, ?_⟩
  · rw [number_gap, Bool.not_not, rowTable_gapFlip]
    refine (congrArg (Sym2.map (gapCorners g)) hm).trans ?_
    rw [crossPair]
    split_ifs <;> rfl
  · refine (tri_turned_gap w g c _).trans ?_
    rw [number_gap, Bool.not_not, (gapQuad_spec w g).2.2.1, map_edgeMiddle, map_edgeMiddle]
    refine congrArg (gapQuad w g) ((proj_foldCoords _).symm.trans
      (congrArg (proj turnOrder evenRatios)
        (Eq.trans ?_ (congrArg (Sym2.lift ⟨edgeMiddle, edgeMiddle_comm⟩) hm).symm)))
    rcases eq_or_ne m 1 with rfl | h1
    · have hb : ∀ c : Bool, (lowerFace turnOrder c).succAbove ((1 : Fin 3).succAbove 0) = 0 ∧
          (lowerFace turnOrder c).succAbove ((1 : Fin 3).succAbove 1) = 3 := by decide
      rw [(hb _).1, (hb _).2, foldCoords_diag, if_pos rfl]
      rfl
    · have hl : ∀ (c : Bool) (m : Fin 3), m ≠ 1 →
          (lowerFace turnOrder c).succAbove (m.succAbove 0) ≠
            (lowerFace turnOrder c).succAbove (m.succAbove 1) ∧
          ¬ (((lowerFace turnOrder c).succAbove (m.succAbove 0) = 0 ∨
              (lowerFace turnOrder c).succAbove (m.succAbove 1) = 0) ∧
            ((lowerFace turnOrder c).succAbove (m.succAbove 0) = 3 ∨
              (lowerFace turnOrder c).succAbove (m.succAbove 1) = 3)) := by
        decide
      rw [if_neg h1, foldCoords_edgeMiddle (hl _ m h1).1 (hl _ m h1).2]
      rfl

/-- The weights of a middle of the turned first stage. -/
theorem exists_weight_middle (y : Index n) (m : Fin 3) :
    ∃ u v : Vertex n, s(u, v) = crossPair y m ∧ ∃ j q,
      (bookSchedule w).tri 0 j q = stageMiddle (turnedLayering w) 0 (number n y) m ∧
      Model.weight (rowCorners n) j q = halfWeights u v := by
  obtain ⟨y₁, m₁, h, e⟩ := exists_row_middle w y m
  exact ⟨_, _, h, _, _, e.symm, weight_middle (corner_injective y₁) m₁⟩

/-- **Equal middles have the same ends.** -/
theorem crossPair_eq_of_middle_eq {y y' : Index n} {m m' : Fin 3}
    (e : stageMiddle (turnedLayering w) 0 (number n y) m =
      stageMiddle (turnedLayering w) 0 (number n y') m') : crossPair y m = crossPair y' m' := by
  obtain ⟨u, v, h, j, q, e₁, e₂⟩ := exists_weight_middle w y m
  obtain ⟨u', v', h', j', q', e₁', e₂'⟩ := exists_weight_middle w y' m'
  have hw := e₂.symm.trans ((weight_eq_of_tri_eq w (e₁.trans (e.trans e₁'.symm))).trans e₂')
  obtain ⟨hu, hv⟩ := eq_or_eq_of_halfWeights hw
  rw [← h, ← h']
  obtain ⟨hu', hv'⟩ := eq_or_eq_of_halfWeights hw.symm
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp_all [Sym2.eq_swap]

/-- **Off the rim and the slits a middle is inside the page.** -/
theorem middle_mem_innerPage {y : Index n} {m : Fin 3}
    (hrim : ∀ j, crossPair y m ≠ s((rimPair n j).1, (rimPair n j).2))
    (hslit : ∀ l, crossPair y m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    stageMiddle (turnedLayering w) 0 (number n y) m ∈ innerPage n := by
  obtain ⟨y₁, m₁, h, e⟩ := exists_row_middle w y m
  rw [e]
  have h₀ : bookTable w 0 = rowTable n := by simp [bookTable, after_nil]
  refine tri_middle_mem w (Nat.zero_le _) _ _ (fun j => ?_) fun l => ?_ <;> rw [h₀, h]
  exacts [hrim j, hslit l]

/-- **On the rim and the slits a middle is one of the boundary of the row.** -/
theorem exists_boundMiddle_eq {y : Index n} {m : Fin 3} :
    (∀ j, crossPair y m = s((rimPair n j).1, (rimPair n j).2) →
      stageMiddle (turnedLayering w) 0 (number n y) m = boundMiddle w (.inl j)) ∧
    ∀ l, crossPair y m = s(Vertex.leftEnd l, Vertex.rightEnd l) → ∃ b,
      y = .inl (l, b) ∧ m = (bif b then 2 else 0) ∧
        stageMiddle (turnedLayering w) 0 (number n y) m = boundMiddle w (.inr (l, b)) := by
  refine ⟨fun j hj => ?_, fun l hl => ?_⟩
  · obtain ⟨y₁, m₁, h, e⟩ := exists_row_middle w y m
    rw [e]
    refine tri_middle_rim w (Nat.zero_le _) _ _ ?_
    rw [show bookTable w 0 = rowTable n by simp [bookTable, after_nil]]
    exact h.trans hj
  · rcases y with ⟨i, b⟩ | ⟨g, b⟩ | b
    · obtain ⟨rfl, rfl⟩ : i = l ∧ m = (bif b then 2 else 0) := by
        change s(corner _ _, corner _ _) = _ at hl
        cases b <;> fin_cases m <;> simp [corner_slot, Fin.succAbove] at hl ⊢ <;>
          exact hl
      refine ⟨b, rfl, rfl, ?_⟩
      exact middle_of_notGap w (by simp) _
    · exfalso
      simp only [crossPair] at hl
      split_ifs at hl with h1
      · exact gap_ne_slit g l hl
      · cases b <;> fin_cases m <;>
          simp [sidePair, turnedTable_corners, Fin.succAbove] at hl h1
    · exfalso
      change s(corner _ _, corner _ _) = _ at hl
      cases b <;> fin_cases m <;> simp [corner_end, Fin.succAbove] at hl

variable (L : CutExterior.Layout w)

/-- **A side off the boundary outside the segments** is one of a triangle outside them, or the
broken side of a gap that is not inside one. -/
theorem away_or_border {y : Index n} {m : Fin 3}
    (hi : stageMiddle (turnedLayering w) 0 (number n y) m ∈ innerPage n)
    (hs : stageMiddle (turnedLayering w) 0 (number n y) m ∉ L.segments) :
    (∀ c, number n y ∉ segmentTriangles n (L.first c) (L.size c)) ∨
      ∃ g b, y = .inr (.inl (g, b)) ∧ m = 1 ∧
        ∀ c, ¬ (L.first c < g ∧ (g : ℕ) < L.first c + L.size c) := by
  by_cases h : ∀ c, number n y ∉ segmentTriangles n (L.first c) (L.size c)
  · exact Or.inl h
  push Not at h
  obtain ⟨c, hc⟩ := h
  simp only [segmentTriangles, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨l, ⟨hl₁, hl₂⟩, hy⟩ := hc
  set a : L.Arc := ⟨c, l - L.first c, by omega⟩
  have hla : L.slot a = l := Fin.ext (by simp [CutExterior.Layout.slot, a]; omega)
  have no : ∀ e : Fin 4, stageMiddle (turnedLayering w) 0 (number n y) m =
      innerMiddle L (.inl (a, e)) → False := fun e he =>
    hs (he ▸ (innerMiddle_mem L _).2)
  have side : ∀ y' m', sidePair (turnedTable n y) m = sidePair (turnedTable n y') m' →
      (∀ k, sidePair (turnedTable n y) m ≠ s(Vertex.leftEnd k, Vertex.rightEnd k)) →
      sidePair (turnedTable n y) m ≠ s(Vertex.bottom, Vertex.top) →
      stageMiddle (turnedLayering w) 0 (number n y) m =
        stageMiddle (turnedLayering w) 0 (number n y') m' := fun y' m' e hk hb => by
    obtain ⟨y₁, m₁, h₁, e₁⟩ := exists_row_middle w y m
    obtain ⟨y₂, m₂, h₂, e₂⟩ := exists_row_middle w y' m'
    have cp : ∀ z q, sidePair (turnedTable n z) q ≠ s(Vertex.bottom, Vertex.top) →
        crossPair z q = sidePair (turnedTable n z) q := by
      rintro (⟨i, b⟩ | ⟨g, b⟩ | b) q hq <;> try rfl
      simp only [crossPair]
      split_ifs with h1
      · subst h1
        exact absurd (by cases b <;> simp [sidePair, turnedTable_corners, Fin.succAbove]) hq
      · rfl
    rw [cp _ _ hb] at h₁
    rw [cp _ _ (e ▸ hb), ← e] at h₂
    rw [e₁, e₂]
    have h₀ : bookTable w 0 = rowTable n := by simp [bookTable, after_nil]
    exact tri_middle_congr w (Nat.zero_le _) _ _ ((h₀.symm ▸ h₁).trans (h₀.symm ▸ h₂).symm)
      fun k => (h₀.symm ▸ h₁) ▸ hk k
  simp only [slotCell, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · fin_cases m
    · exact absurd (by
        exact middle_of_notGap w (by simp) _ :
        stageMiddle (turnedLayering w) 0 (number n (.inl (l, false))) 0 =
          boundMiddle w (.inr (l, false))) (fun e => boundMiddle_notMem w _ (e ▸ hi))
    · exact (no 1 (by rw [← hla]; rfl)).elim
    · exact (no 0 (by rw [← hla]; rfl)).elim
  · fin_cases m
    · exact (no 3 (by rw [← hla]; rfl)).elim
    · exact (no 2 (by rw [← hla]; rfl)).elim
    · exact absurd (by
        exact middle_of_notGap w (by simp) _ :
        stageMiddle (turnedLayering w) 0 (number n (.inl (l, true))) 2 =
          boundMiddle w (.inr (l, true))) (fun e => boundMiddle_notMem w _ (e ▸ hi))
  · by_cases h1 : m = 1
    · refine Or.inr ⟨_, _, rfl, h1, fun c' hc' => ?_⟩
      subst h1
      refine hs ((congrArg (· ∈ L.segments) ?_).mpr
        (innerMiddle_mem L (.inr ⟨c', ⟨(l : ℕ) - L.first c' - 1, by simp at hc' ⊢; omega⟩⟩)).2)
      rw [innerMiddle, innerSide, show innerGap L ⟨c', ⟨(l : ℕ) - L.first c' - 1,
        by simp at hc' ⊢; omega⟩⟩ = l.castSucc from Fin.ext (by
          simp [innerGap, gapInputs, CutExterior.Layout.slot] at hc' ⊢; omega)]
    · refine (no (if m = 2 then 0 else 2) ?_).elim
      fin_cases m
      · refine (side (.inl (L.slot a, true)) 1 ?_ (fun k => ?_) ?_).trans rfl <;>
          simp [sidePair, turnedTable_corners, corner_slot, hla, gapRight, Fin.succAbove]
      · exact absurd rfl h1
      · refine (side (.inl (L.slot a, false)) 2 ?_ (fun k => ?_) ?_).trans rfl <;>
          simp [sidePair, turnedTable_corners, corner_slot, hla, gapRight, Fin.succAbove]
  · by_cases h1 : m = 1
    · refine Or.inr ⟨_, _, rfl, h1, fun c' hc' => ?_⟩
      subst h1
      refine hs ((congrArg (· ∈ L.segments) ?_).mpr
        (innerMiddle_mem L (.inr ⟨c', ⟨(l : ℕ) - L.first c', by simp at hc' ⊢; omega⟩⟩)).2)
      rw [innerMiddle, innerSide, show innerGap L ⟨c', ⟨(l : ℕ) - L.first c',
        by simp at hc' ⊢; omega⟩⟩ = l.succ from Fin.ext (by
          simp [innerGap, gapInputs, CutExterior.Layout.slot] at hc' ⊢; omega),
        number_gap, number_gap]
      exact stageMiddle_gap_comm _ _ _
    · refine (no (if m = 2 then 1 else 3) ?_).elim
      fin_cases m
      · refine (side (.inl (L.slot a, true)) 0 ?_ (fun k => ?_) ?_).trans rfl <;>
          simp [sidePair, turnedTable_corners, corner_slot, hla, gapLeft, Fin.succ_ne_zero,
            Fin.succAbove]
      · exact absurd rfl h1
      · refine (side (.inl (L.slot a, false)) 1 ?_ (fun k => ?_) ?_).trans rfl <;>
          simp [sidePair, turnedTable_corners, corner_slot, hla, gapLeft, Fin.succ_ne_zero,
            Fin.succAbove]

end FieldTheoryResults.CutBook

end
