/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScene
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LevelSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StageCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Book

/-!
# The screen of a book shows it stage by stage

The map of the screen of a book keeps the height after the moves, and at the slots the flattening
stands still, so the slots in the box are the paths of the centres.  So the picture of a book at a
time is as the stages say.  Where the flattening stands still a stage is seen as a page with the
depth corrected in the columns, and at the seam it moves a strand of the row in depth only.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.depthShift`: the corrected depth.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.isShownBook`: the screen shows the book.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.stagePath_eq_page`: a stage is seen as a page.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.stagePath_snd`: a strand keeps its place across.
-/

open Set RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookFlips bookWord bookSchedule pageScreen PageStrand restPath)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Coordinates (screen screenTime screenPage columnDepth slant straightPos seamPoint)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}

namespace BookScene

/-- **At the slots the flattening stands still.** -/
theorem slot_eq_stagePath (E : BookScene C) (x : Fin n) (z : ℝ) :
    E.slot x z = stagePath (bookSchedule w) E.margin
      (C.correct E.margin E.seamTime E.seamRoom E.saturation) 0 (Sum.inr x) z := by
  set t := screenTime E.margin (axisPoint z) with ht
  set c := (centres (bookWord w) ∘ (bookSchedule w).time) t x
  refine (Coordinates.flatScreen_of_still n E.margin _ _ _ _ _ _ _ _ _ _ E.seamRoom_pos
    E.seamTime_pos E.seamTime_le_quarter (x := screen n E.margin (toSpace c t)) ?_).symm
  rw [Coordinates.screenPage_screen, Coordinates.screenTime_screen n E.one_sub_pos.ne']
  exact slot_far (bookSchedule w) E.seam_still E.seamRoom_pos le_rfl E.seam_apart x t

/-- The correction of the depth at a point seen. -/
abbrev depthShift (E : BookScene C) (y : ℝ × ℝ) : ℝ :=
  columnDepth C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration
    (1 - E.margin - (1 - 2 * E.margin) * y.2) (mid n + 3 / 4 * (y.1 - 1 / 2))

/-- **Where the flattening stands still only the depth is corrected.** -/
theorem correct_eq_depthShift (E : BookScene C) {x : ℝ × ℝ × ℝ}
    (h : screenTime E.margin x ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) ∨
      ∀ i, 2 * E.seamRoom ≤ |(screenPage n x).re - (seamPoint n (.inl i)).re|) :
    C.correct E.margin E.seamTime E.seamRoom E.saturation x = (x.1 + E.depthShift x.2, x.2) :=
  Coordinates.flatScreen_of_still n E.margin _ _ _ _ _ _ _ _ _ _ E.seamRoom_pos E.seamTime_pos
    E.seamTime_le_quarter h

/-- **Away from the seam a stage is seen as a page** with the depth corrected in the columns. -/
theorem stagePath_eq_page (E : BookScene C) (k : ℕ) (x : PageStrand n) {z : ℝ}
    (h : screenTime E.margin (axisPoint z) ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) ∨
      ∀ i, 2 * E.seamRoom ≤ |(slant (straightPos n
        (stagePlace (bookSchedule w) k x (screenTime E.margin (axisPoint z))))).re -
          (seamPoint n (.inl i)).re|) :
    stagePath (bookSchedule w) E.margin (C.correct E.margin E.seamTime E.seamRoom E.saturation)
        k x z =
      (pageScreen n E.depthShift).point
        (stagePlace (bookSchedule w) k x (screenTime E.margin (axisPoint z))) z := by
  have hz : (screen n E.margin (toSpace (stagePlace (bookSchedule w) k x
      (screenTime E.margin (axisPoint z))) (screenTime E.margin (axisPoint z)))).2.2 = z := by
    show (1 - E.margin - screenTime E.margin (axisPoint z)) / (1 - 2 * E.margin) = z
    simp only [screenTime, axisPoint]
    rw [div_eq_iff E.one_sub_pos.ne']
    ring
  rw [stagePath, correct_eq_depthShift E, Stages.pageScreen_point, hz]
  rwa [Coordinates.screenPage_screen, Coordinates.screenTime_screen n E.one_sub_pos.ne']

/-- **A strand keeps its place across** away from the seam and, at a place of the row, at it. -/
theorem stagePath_snd (E : BookScene C) (k : ℕ) (x : PageStrand n) {z : ℝ}
    (h : screenTime E.margin (axisPoint z) ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) ∨
      ∃ y, stagePlace (bookSchedule w) k x (screenTime E.margin (axisPoint z)) = restPath n y) :
    (stagePath (bookSchedule w) E.margin (C.correct E.margin E.seamTime E.seamRoom E.saturation)
        k x z).2 =
      (screen n E.margin (toSpace (stagePlace (bookSchedule w) k x
        (screenTime E.margin (axisPoint z))) (screenTime E.margin (axisPoint z)))).2 := by
  set p := toSpace (stagePlace (bookSchedule w) k x (screenTime E.margin (axisPoint z)))
    (screenTime E.margin (axisPoint z)) with hp
  have hpage : screenPage n (screen n E.margin p) = slant (straightPos n
      (stagePlace (bookSchedule w) k x (screenTime E.margin (axisPoint z)))) :=
    Coordinates.screenPage_screen n E.margin p
  rcases h with h | ⟨y, hy⟩
  · rw [stagePath, correct_eq_depthShift E (.inl ?_)]
    rwa [Coordinates.screenTime_screen n E.one_sub_pos.ne']
  rw [hy, ← seamPoint] at hpage
  rcases y with i | m
  swap
  · rw [stagePath, correct_eq_depthShift E (.inr fun i => ?_)]
    rw [← hp, hpage]
    linarith [E.seam_apart (show (.inr m : PageStrand n) ≠ .inl i by simp), E.seamRoom_pos]
  -- at a point of the seam the flattening keeps the place across
  have e := Coordinates.seamShift_near (Coordinates.seamSlope n) E.seamTime_pos
    E.seamTime_le_quarter E.seamRoom_pos E.saturation_pos
    (fun _ _ h => E.seam_apart (Sum.inl_injective.ne h))
    (screenTime E.margin (screen n E.margin p)) (i := i) (y := screenPage n (screen n E.margin p))
    (by simp [hpage, E.seamRoom_pos.le]) (by simp [hpage, E.saturation_pos.le])
  refine Prod.ext ?_ rfl
  show 4 / 3 * (_ - mid n) + 1 / 2 = (screen n E.margin p).2.1
  rw [e, hpage, sub_self, mul_zero, sub_zero, ← hpage]
  simp [screenPage]
  ring

/-- **The screen of a book shows it.** -/
theorem isShownBook (E : BookScene C) :
    IsShownBook (bookSchedule w) C.depth C.straighten C.move E.moves
      (C.correct E.margin E.seamTime E.seamRoom E.saturation) E.margin E.slot where
  straightening := C.straightening
  isFit k := (C.isWindowMove k).toIsFit
  maps := C.maps
  moved := E.isMoved
  eps_nonneg := E.margin_pos.le
  eps_le := E.margin_le
  length_pos := bookFlips_pos w
  cover i := by
    obtain ⟨f, hf, b, hb⟩ := (Stages.isCovering_bookFlips (w := w)).exists_pair i
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hf
    exact ⟨⟨m, hm⟩, b, hb⟩
  differentiable := E.contDiff_correct.differentiable (by simp)
  height _ := rfl
  slot_differentiable x :=
    (contDiff_seamSlot (hr := bookSchedule w) C.duration_pos C.duration_lt x).differentiable
      (by simp)
  slot_eq x z _ := E.slot_eq_stagePath x z

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
