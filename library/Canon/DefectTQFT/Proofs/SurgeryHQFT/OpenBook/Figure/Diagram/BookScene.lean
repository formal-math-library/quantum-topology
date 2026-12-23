/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookChoices
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScreen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamEnds

/-!
# The screen of a book

After the parameters of the moves come, in this order, the cut-off moves, the time and the room at
the seam, the margin of the box and the saturation of the flattening.  They give one map of space
to the box that shows the straight picture of the book, and one isotopy that reads it there.

## Main definitions

* `Cell.BookScene`: the data of the screen with their conditions.
* `Cell.BookScene.map`, `Cell.BookScene.slot`, `Cell.BookScene.scale`: the map, the slots and the
  scales of the framings.

## Main results

* `Cell.exists_bookScene`: the data exist, with the isotopy.
* `Cell.BookScene.map_mem`, `Cell.BookScene.injOn_map`, `Cell.BookScene.sign`: the map on the
  picture.
-/

open Set Filter Function Topology RibbonGraphB Manifold
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule allLetters slots
  PageStrand rowTable wordIndex)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Coordinates (screen flatScreen columnDepth seamPoint seamSlope bookSpot spot slant straightPos
  flatPage columnShift)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}

namespace BookChoices

variable (C : BookChoices s slack)

/-- The places across of the columns. -/
abbrev point (k : Fin (bookFlips w).length) : ℂ :=
  columnPoint n (C.move k)

/-- **The flattening at the seam and in the columns** for a margin, a time and a room at the seam
and a saturation. -/
abbrev correct (ε ε' ρ' η : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatScreen n ε (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' η C.point
    (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration

theorem duration_lt : C.duration < 1 / 4 := by
  have hF : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast bookFlips_pos w
  refine C.duration_le.trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

end BookChoices

/-- **The screen of a book.** -/
structure BookScene (C : BookChoices s slack) where
  /-- The cut-off moves. -/
  moves : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The time of the seam. -/
  seamTime : ℝ
  /-- The room across between the strands at the seam. -/
  seamRoom : ℝ
  /-- The saturation of the flattening. -/
  saturation : ℝ
  /-- The margin of the box. -/
  margin : ℝ
  /-- The time of the round closure. -/
  boxTime : ℝ → ℝ
  isMoved : IsMoved (bookSchedule w) C.straighten C.move moves
  seamTime_pos : 0 < seamTime
  seamTime_le : seamTime ≤ 1 / (8 * (bookFlips w).length)
  /-- Next to the seam the centres stand at the slots. -/
  seam_still : ∀ t,
    (t ≤ 2 * seamTime → (centres (bookWord w) ∘ (bookSchedule w).time) t = slots n) ∧
    (1 - 2 * seamTime ≤ t → (centres (bookWord w) ∘ (bookSchedule w).time) t =
      slots n ∘ Braid.strandPerm (bookWord w))
  seamRoom_pos : 0 < seamRoom
  seam_apart : Pairwise fun x y : PageStrand n =>
    3 * seamRoom ≤ |(seamPoint n x).re - (seamPoint n y).re|
  saturation_pos : 0 < saturation
  injective_correct : Injective (C.correct margin seamTime seamRoom saturation)
  det_correct : ∀ x,
    0 < det3 (fderiv ℝ (C.correct margin seamTime seamRoom saturation) x (1, 0, 0))
      (fderiv ℝ (C.correct margin seamTime seamRoom saturation) x (0, 1, 0))
      (fderiv ℝ (C.correct margin seamTime seamRoom saturation) x (0, 0, 1))
  correct_near : ∀ x,
    |(C.correct margin seamTime seamRoom saturation x).2.1 - x.2.1| < 1 / 10
  margin_pos : 0 < margin
  margin_lt : margin < seamTime / 2
  boxTime_eq : ∃ b > 0, ∀ h ∈ Ioo (-b) (1 + b), boxTime h = 1 - margin - (1 - 2 * margin) * h
  isBox : IsBox ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 boxTime

namespace BookScene

variable {C : BookChoices s slack} (E : BookScene C)

/-- **The map of space to the box.** -/
abbrev map : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  C.correct E.margin E.seamTime E.seamRoom E.saturation ∘ screen n E.margin ∘ E.moves

/-- The slots in the box, run from the bottom to the top. -/
abbrev slot : Fin n → ℝ → ℝ × ℝ × ℝ :=
  seamSlot (centres (bookWord w) ∘ (bookSchedule w).time) E.margin C.point
    (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration

/-- The scales of the framings at the levels. -/
abbrev scale : Fin (bookFlips w).length × Fin 4 → ℝ :=
  endScale (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) E.margin

include E in
theorem seamTime_le_quarter : E.seamTime ≤ 1 / 4 := by
  have hF : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast bookFlips_pos w
  refine E.seamTime_le.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem margin_le : E.margin ≤ 1 / (4 * (bookFlips w).length) := by
  have e : 1 / (4 * ((bookFlips w).length : ℝ)) = 2 * (1 / (8 * (bookFlips w).length)) := by ring
  linarith [E.margin_lt, E.seamTime_le, E.seamTime_pos]

theorem margin_lt_half : E.margin < 1 / 2 := by
  linarith [E.margin_lt, E.seamTime_le_quarter]

theorem one_sub_pos : 0 < 1 - 2 * E.margin := by
  linarith [E.margin_lt_half]

/-- **The run closes at the seam** by the permutation of the word. -/
theorem closes (_E : BookScene C) :
    ClosesBy (bookWord w) (bookFlips w) (wordIndex (bookWord w)) :=
  Stages.bookFlips_closing w

include E in
/-- **The correction in the columns** is at most a quarter and vanishes next to the seam. -/
theorem depth_le (t x : ℝ) :
    |columnDepth C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width
        C.duration t x| ≤ 1 / 4 ∧
      ((∃ j : ℤ, |t - j| < 2 * E.seamTime) → columnDepth C.point
        (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration t x = 0) :=
  abs_columnDepth_le_periodic _ _ C.width_pos C.duration_pos C.duration_le E.seamTime_le
    C.column_le t x

include E in
/-- The coupons stand in their columns. -/
theorem isColumned : IsColumned (bookSchedule w) (fun k => bookWeight w k) C.straighten C.move
    (fun k => (s.rowFactor k 3, s.rowFactor k 4)) E.seamTime C.width C.duration C.inner :=
  C.isColumned E.seamTime_pos E.seamTime_le

theorem contDiff_correct :
    ContDiff ℝ ∞ (C.correct E.margin E.seamTime E.seamRoom E.saturation) :=
  Coordinates.contDiff_flatScreen n _ _ _ _ _ _ _ _ _ _ _ C.duration_pos C.duration_lt

theorem contDiff_map : ContDiff ℝ ∞ E.map :=
  E.contDiff_correct.comp ((Coordinates.contDiff_screen n _).comp E.isMoved.contDiff)

/-- **The picture is shown without self-intersection.** -/
theorem injOn_map : InjOn E.map (straightSupport (bookSchedule w) C.straighten) :=
  E.isMoved.injOn_screen E.injective_correct E.one_sub_pos.ne'

/-- **The map shows every spider with the sign of its flip.** -/
theorem sign (k : Fin (bookFlips w).length) (j : Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let P := spider ((centres (bookWord w) ∘ (bookSchedule w).time)
      ((k.1 + 1 / 2) / (bookFlips w).length)) (bookFlips w)[k.1] (C.straighten k)
      (bookFlips w).length k
    0 < outward (bookFlips w)[k.1].positive *
      det3 (fderiv ℝ (E.map ∘ P) (DualModel.leg j t) (1, 0, 0))
        (fderiv ℝ (E.map ∘ P) (DualModel.leg j t) (0, 1, 0))
        (fderiv ℝ (E.map ∘ P) (DualModel.leg j t) (0, 0, 1)) :=
  E.isMoved.sign C.straightening (E.contDiff_correct.differentiable (by simp)) E.det_correct
    E.one_sub_pos k j ht

/-- **The picture is shown inside the cube** between the margins. -/
theorem map_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ straightSupport (bookSchedule w) C.straighten)
    (hpt : p.2.2 ∈ Icc (0 : ℝ) 1) :
    (E.map p).1 ∈ Ioo (0 : ℝ) 1 ∧ (E.map p).2.1 ∈ Ioo (0 : ℝ) 1 ∧
      (p.2.2 ∈ Ioo E.margin (1 - E.margin) → (E.map p).2.2 ∈ Ioo (0 : ℝ) 1) :=
  E.isMoved.flatScreen_mem E.one_sub_pos E.margin_le E.seamRoom_pos E.seamTime_pos
    E.seamTime_le_quarter (fun _ _ h => E.seam_apart (Sum.inl_injective.ne h))
    (fun i => Coordinates.abs_seamPoint_im_le (.inl i))
    (fun _ ht x => abs_columnDepth_le _ _ C.width_pos C.duration_pos C.duration_le E.seamTime_le
      C.column_le ht x)
    E.correct_near hp hpt

end BookScene

/-- **The screen exists**, with an isotopy that reads it in the box. -/
theorem exists_bookScene (C : BookChoices s slack) {r : ℕ} {g : Fin r → Fin n}
    {lk : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (hlk : Braid.IsClosedBraidFrom w g lk) :
    ∃ (E : BookScene C) (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsSupportedFamily univ Φ ∧
      (∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
        Φ 1 (linkStrand lk i s + (0, 0, u)) = Φ 1 (linkStrand lk i s) + (0, 0, u)) ∧
      (∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ 1 (spot n (Braid.strand w k (w.length * t)) t) = spot n (columnShift C.point
          (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration 1 t
          (slant (straightPos n (centres (bookWord w) ((bookSchedule w).time t) k)))) t) ∧
      (∀ p ∈ straightSupport (bookSchedule w) C.straighten, ∀ᶠ x in 𝓝 p,
        Φ 1 (bookSpot (allLetters n) w (bookSchedule w).time x) =
          spot n (flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
            E.saturation C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width
            C.duration (E.moves x).2.2
            (slant (straightPos n (straightPoint (E.moves x))))) (E.moves x).2.2) ∧
      ∀ p ∈ straightSupport (bookSchedule w) C.straighten,
        p.2.2 ∈ Icc E.margin (1 - E.margin) → ∀ᶠ x in 𝓝 p,
          Φ 1 (bookSpot (allLetters n) w (bookSchedule w).time x) =
            boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime (E.map x) := by
  set hr := bookSchedule w
  set F := (bookFlips w).length
  have hF : (1 : ℝ) ≤ F := by exact_mod_cast bookFlips_pos w
  set Q : C(page n × Icc (0 : ℝ) 1, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  have hQ : ∀ x : page n, Q (x, 1) = Q (pageMonodromy (bookWord w) x, 0) := fun _ => rfl
  obtain ⟨M, hM⟩ := exists_isMoved (hr := hr) (bookFlips_pos w) C.straightening hQ
    C.isWindowMove C.room C.maps
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_seamTime hr
  obtain ⟨ρ', hρ', hq⟩ := Coordinates.exists_seamRoom n
  set ε' := min (δ₀ / 2) (1 / (8 * F : ℝ))
  have hε'₀ : 0 < ε' := lt_min (half_pos hδ₀) (by positivity)
  have hε'δ : 2 * ε' ≤ δ₀ := by linarith [min_le_left (δ₀ / 2) (1 / (8 * F : ℝ))]
  have hε'4 : ε' ≤ 1 / 4 := (min_le_right _ _).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨τ, hτ, hτd, hτ4, b, hb, hτe⟩ :=
    Coordinates.exists_boxTime (ε := ε' / 4) (by linarith) (by linarith)
  obtain ⟨η₁, hη₁, hreg⟩ := Coordinates.exists_flatScreen_regular n (ε' / 4)
    (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' C.point
    (fun k : Fin F => windowTime F k.1 0) s.slopes C.width C.duration hρ' C.duration_pos
    C.duration_lt
  obtain ⟨η₂, hη₂, hiso⟩ := hM.exists_bookScreen (L := allLetters n) (w := w) (bookFlips_pos w)
    C.straightening hQ hlk C.isWindowMove C.room C.maps (fun i => seamPoint n (.inl i))
    (seamSlope n) hρ' hε'₀ hε'4 (fun k t _ => slot_far hr hδ hρ' hε'δ hq k t) C.point
    (fun k : Fin F => windowTime F k.1 0) s.slopes C.width C.duration_pos C.duration_lt
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨hinj, hdet, hnear⟩ := hreg η ⟨hη, min_le_left _ _⟩
  obtain ⟨Φ, hΦ, hvert, hstrand, hgerm, hbox⟩ := hiso η ⟨hη, min_le_right _ _⟩
  let E : BookScene C := {
    moves := M, seamTime := ε', seamRoom := ρ', saturation := η, margin := ε' / 4, boxTime := τ
    isMoved := hM
    seamTime_pos := hε'₀
    seamTime_le := min_le_right _ _
    seam_still := fun t => ⟨fun h => (hδ t).1 (by linarith), fun h => (hδ t).2 (by linarith)⟩
    seamRoom_pos := hρ'
    seam_apart := hq
    saturation_pos := hη
    injective_correct := hinj
    det_correct := hdet
    correct_near := hnear
    margin_pos := by linarith
    margin_lt := by linarith
    boxTime_eq := ⟨b, hb, hτe⟩
    isBox := Coordinates.isBox_screen hτ hτd hτ4 }
  exact ⟨E, Φ, hΦ, hvert, hstrand, hgerm,
    hbox E.margin_le E.one_sub_pos hb hτe⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
