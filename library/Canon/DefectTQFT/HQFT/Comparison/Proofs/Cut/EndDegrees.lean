/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.JoinedEnds
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedEndDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedRow

/-!
# The degrees at the two ends of the cut book of a layout

The sides of the turned first stage at the two ends of a cut book have degrees of turned rows.  At
the boundary those at the end are those at the start where the monodromy comes from, and when the
row at the start is labelled they are the inverses of the labels of the rim and of the circles.

## Main definitions

* `FieldTheoryResults.CutBook.startDegree`, `FieldTheoryResults.CutBook.endDegree`: the degrees at the two ends.
* `FieldTheoryResults.CutBook.boundDegree`: the degrees at the boundary, run backwards.

## Main results

* `FieldTheoryResults.CutBook.colourDeg_start`, `FieldTheoryResults.CutBook.colourDeg_end`: the degrees of labels.
* `FieldTheoryResults.CutBook.endDegree_boundSide`: the boundary at the end.
* `FieldTheoryResults.CutBook.boundDegree_rim`, `FieldTheoryResults.CutBook.boundDegree_slit`: the boundary at a
  labelled row.
-/

open Function Set

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open DefectTQFT.BookPage (corner corner_end rimOf)
open FieldTheoryResults.BookStages (rimDegree)
open FieldTheoryResults.RimSystem

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : CutExterior.Layout w) {d : C(page n, ℝ)}
  (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4) (hd₀ : ∀ p, d p = 0 ↔ p ∉ L.segments)
  {G : Type w'} [Group G] (ρ : PathDegree (CutBook w L.rects) G)

/-- The degrees of the sides of the turned first stage at the start. -/
def startDegree (y : Index n) (a b : Fin 3) : G :=
  (L.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook w)
    (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) 0 (number n y) a b

/-- The degrees of the sides of the last stage, on the turned first stage. -/
def endDegree (y : Index n) (a b : Fin 3) : G :=
  (L.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook w)
    (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy)) (turnedLayering w).flips
    ((turnedLayering w).closing.symm (number n y)) a b

/-- The degree at a side on the boundary at the start, run backwards. -/
def boundDegree (x : Fin 6 ⊕ (Fin n × Bool)) : G :=
  startDegree L hd hd₀ ρ (boundSide x).1 ((boundSide x).2.succAbove 1) ((boundSide x).2.succAbove 0)

/-- A triangle of the last stage is one of the first stage carried back. -/
theorem tri_end (y : Index n) (q : stdSimplex ℝ (Fin 3)) :
    (turnedLayering w).tri (turnedLayering w).flips
        ((turnedLayering w).closing.symm (number n y)) q =
      (bookHomeomorph w).symm ((turnedLayering w).tri 0 (number n y) q) :=
  (bookHomeomorph w).eq_symm_apply.2 (((turnedLayering w).tri_closing _ q).trans
    (congrArg (fun i => (turnedLayering w).tri 0 i q)
      ((turnedLayering w).closing.apply_symm_apply _)))

section Ends

variable [T2Space (CutBook w ∅)]
  [T2Space (range ((cutQuot w L.rects).comp
    ((timeLift w d).comp (isotopyMap (bookSchedule w).isotopy))))]

/-- **The degrees at the start are those of a turned row.** -/
theorem isTurnedDegree_startDegree : IsTurnedDegree (startDegree L hd hd₀ ρ) :=
  isTurnedDegree_stageDegree w (L.isCutMap hd hd₀) (isBookMap_turnedBook w) _

/-- **The degrees at the end are those of a turned row.** -/
theorem isTurnedDegree_endDegree : IsTurnedDegree (endDegree L hd hd₀ ρ) where
  trans _ := (L.isCutMap hd hd₀).stageDegree_trans (isBookMap_turnedBook w) _ le_rfl _ _ _ _
  across g := (L.isCutMap hd hd₀).stageDegree_congr (isBookMap_turnedBook w) _ fun s => by
    rw [tri_end, tri_end, across_edgeCurve_eq]
  side _ _ _ _ _ _ ha hb hne h :=
    (L.isCutMap hd hd₀).stageDegree_congr (isBookMap_turnedBook w) _ fun s => by
      rw [tri_end, tri_end, turned_edgeCurve_eq w ha hb hne h]

variable (hρ : ∀ ⦃a b : Fin (turnedLayering w).flips × Fin 4⦄ ⦃l l' : Fin 3⦄,
  (turnedLayering w).IsCut L.cutTriangles a → (turnedLayering w).IsCut L.cutTriangles b →
  (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀)).sideCentre a l =
      (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀)).sideCentre b l' →
    (L.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook w)
        (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy))
        ((turnedLayering w).stageOf a).1 ((turnedLayering w).stageOf a).2 (l.succAbove 0)
        (l.succAbove 1) =
      (L.isCutMap hd hd₀).stageDegree (isBookMap_turnedBook w)
        (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy))
        ((turnedLayering w).stageOf b).1 ((turnedLayering w).stageOf b).2 (l'.succAbove 0)
        (l'.succAbove 1))

include hρ

/-- **The degree of a label at the start.** -/
theorem colourDeg_start (y : Index n) (m : Fin 3) :
    colourDeg (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy))
        (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀))
        (cutSide (isBookMap_turnedBook w) (L.isCutMap hd hd₀) 0 (number n y) m) =
      startDegree L hd hd₀ ρ y (m.succAbove 1) (m.succAbove 0) :=
  (L.isCutMap hd hd₀).colourDeg_atSide (isBookMap_turnedBook w) _ (isGlued_turnedLayering w) hρ
    (Nat.zero_le _) (Or.inl (atStage_sideFace _ 0 _)) m

/-- **The degree of a label at the end.** -/
theorem colourDeg_end (y : Index n) (m : Fin 3) :
    colourDeg (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy))
        (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀))
        (cutSide (isBookMap_turnedBook w) (L.isCutMap hd hd₀) (turnedLayering w).flips
          ((turnedLayering w).closing.symm (number n y)) m) =
      endDegree L hd hd₀ ρ y (m.succAbove 1) (m.succAbove 0) :=
  (L.isCutMap hd hd₀).colourDeg_atSide (isBookMap_turnedBook w) _ (isGlued_turnedLayering w) hρ
    le_rfl (Or.inl (atStage_sideFace _ _ _)) m

/-- The degree of the label of a class on the boundary. -/
theorem colourDeg_bindPoint (x : Fin 6 ⊕ (Fin n × Bool)) :
    colourDeg (ρ.comap (squeezedIncl w L.rects d (bookSchedule w).isotopy))
        (Layering.cutSystem (isBookMap_turnedBook w) (L.isCutMap hd hd₀)) (bindPoint L d x) =
      boundDegree L hd hd₀ ρ x := by
  rw [← cutSide_start_bound L hd hd₀ x]
  exact colourDeg_start L hd hd₀ ρ hρ _ _

/-- **The boundary at the end** is that at the start where the monodromy comes from. -/
theorem endDegree_boundSide (x : Fin 6 ⊕ (Fin n × Bool)) :
    endDegree L hd hd₀ ρ (boundSide x).1 ((boundSide x).2.succAbove 1)
        ((boundSide x).2.succAbove 0) = boundDegree L hd hd₀ ρ (pullSide w x) := by
  rw [← colourDeg_bindPoint L hd hd₀ ρ hρ, ← cutSide_end_bound L hd hd₀ x]
  exact (colourDeg_end L hd hd₀ ρ hρ _ _).symm

end Ends

section Row

variable {L hd hd₀ ρ}

/-- A triangle at a slit is that of the row. -/
theorem startDegree_slot (k : Fin n) (b : Bool) (a c : Fin 3) :
    startDegree L hd hd₀ ρ (.inl (k, b)) a c =
      pageEdge w (ρ.comap (pageFront w L.rects)) (.inl (k, b)) a c :=
  stageDegree_turned_front ρ _ fun s => by
    rw [(turnedLayering_of_notGap w (pair_ne_number (by simp))).1]
    rfl

/-- The same at the end. -/
theorem endDegree_slot (k : Fin n) (b : Bool) (a c : Fin 3) :
    endDegree L hd hd₀ ρ (.inl (k, b)) a c =
      pageEdge w (ρ.comap (pageBack w L.rects)) (.inl (k, b)) a c :=
  stageDegree_turned_back ρ _ fun s => by
    rw [(turnedLayering_of_notGap w (pair_ne_number (by simp))).1]
    rfl

variable {t e : Fin n → G} (h : IsRowLabelledAt w (ρ.comap (pageFront w L.rects)) t e)

include h

/-- **The halves of the slits of a labelled row.** -/
theorem boundDegree_slit (k : Fin n) :
    boundDegree L hd hd₀ ρ (.inr (k, false)) = 1 ∧
      boundDegree L hd hd₀ ρ (.inr (k, true)) = (e k)⁻¹ := by
  set η := ρ.comap (pageFront w L.rects)
  have inv : ∀ (b : Bool) (a c : Fin 3), pageEdge w η (.inl (k, b)) c a =
      (pageEdge w η (.inl (k, b)) a c)⁻¹ := fun b a c => by
    have h₀ := pageEdge_trans (w := w) (η := η) (.inl (k, b)) a a a
    rw [left_eq_mul] at h₀
    have h₁ := pageEdge_trans (w := w) (η := η) (.inl (k, b)) a c a
    rw [h₀] at h₁
    exact eq_inv_of_mul_eq_one_right h₁.symm
  constructor
  · refine (startDegree_slot k false 2 1).trans ((inv false 1 2).trans ?_)
    rw [show pageEdge w η (.inl (k, false)) 1 2 = 1 from h.lower k, inv_one]
  · refine (startDegree_slot k true 1 0).trans ((inv true 0 1).trans ?_)
    rw [show pageEdge w η (.inl (k, true)) 0 1 = e k from h.upper k]

omit h in
/-- **The rim at the start** is that of the row, run backwards. -/
theorem boundDegree_rim (p : Fin 6) :
    boundDegree L hd hd₀ ρ (.inl p) =
      (rimDegree (rimOf (pageEdge w (ρ.comap (pageFront w L.rects)))) p)⁻¹ := by
  set η := ρ.comap (pageFront w L.rects)
  set y := (boundSide (n := n) (.inl p)).1
  set m := (boundSide (n := n) (.inl p)).2
  obtain ⟨y', m', hrow, ha, hb, hne, hbt, hp⟩ : ∃ y' m',
      (y', m') = boundEdge n (.inl p) ∧
      corner y' (Fin.succAbove m' 1) = (turnedTable n y).1 (m.succAbove 1) ∧
      corner y' (Fin.succAbove m' 0) = (turnedTable n y).1 (m.succAbove 0) ∧
      (∀ l, s((turnedTable n y).1 (m.succAbove 1), (turnedTable n y).1 (m.succAbove 0)) ≠
        s(Vertex.leftEnd l, Vertex.rightEnd l)) ∧
      s((turnedTable n y).1 (m.succAbove 1), (turnedTable n y).1 (m.succAbove 0)) ≠
        s(Vertex.bottom, Vertex.top) ∧
      rimDegree (rimOf (pageEdge w η)) p =
        pageEdge w η (boundEdge n (.inl p)).1 ((boundEdge n (.inl p)).2.succAbove 0)
          ((boundEdge n (.inl p)).2.succAbove 1) := by
    refine ⟨(boundEdge n (.inl p)).1, (boundEdge n (.inl p)).2, rfl, ?_⟩
    have e₀ : boundEdge n (.inl 0) = (.inr (.inl (0, true)), 0) := rfl
    have e₁ : boundEdge n (.inl 1) = (.inr (.inr false), 0) := rfl
    have e₂ : boundEdge n (.inl 2) = (.inr (.inr false), 2) := rfl
    have e₃ : boundEdge n (.inl 3) = (.inr (.inl (Fin.last n, false)), 2) := rfl
    have e₄ : boundEdge n (.inl 4) = (.inr (.inr true), 2) := rfl
    have e₅ : boundEdge n (.inl 5) = (.inr (.inr true), 0) := rfl
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [y, m, boundSide, e₀, e₁, e₂, e₃, e₄, e₅, turnedTable_corners, corner_end,
        DefectTQFT.BookPage.corner_gap, Fin.succAbove, gapLeft, gapRight, rimDegree, rimOf]
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hrow
  obtain ⟨y₁, a₁, b₁, h₁, h₂, h₃⟩ := exists_row_side w y (m.succAbove 1) (m.succAbove 0) hbt
  refine ((stageDegree_turned_front ρ _ h₃).trans (pageEdge_congr (h₁.trans ha.symm)
    (h₂.trans hb.symm) fun l => h₁.symm ▸ h₂.symm ▸ hne l)).trans ?_
  rw [hp]
  set z := (boundEdge n (.inl p)).1
  set q := (boundEdge n (.inl p)).2
  have h₀ := pageEdge_trans (w := w) (η := η) z (q.succAbove 0) (q.succAbove 0) (q.succAbove 0)
  rw [left_eq_mul] at h₀
  have h₁' := pageEdge_trans (w := w) (η := η) z (q.succAbove 0) (q.succAbove 1) (q.succAbove 0)
  rw [h₀] at h₁'
  exact eq_inv_of_mul_eq_one_right h₁'.symm

end Row

end FieldTheoryResults.CutBook

end
