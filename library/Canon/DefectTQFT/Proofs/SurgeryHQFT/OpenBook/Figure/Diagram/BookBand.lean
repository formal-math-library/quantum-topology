/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookClear
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookLevels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LevelSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferLegs

/-!
# The paths of the legs in a band beside a window of a book

Beyond the edge of the stages the moved legs of a window run on the paths of the bend, from the
middle moved to the mean of the ends out to their own ends.  The share along a path is that of
the height, except next to the ends, and the share of the bend follows its profile; for a small
slack both are within the given bound.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.screenShare`: the share along the legs at a height.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookChoices.screenShare_ends`: the share at the two ends.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookChoices.exists_bendPath_band`: the paths.
-/

open Set RibbonGraphB
open DefectTQFT.SurgeryHQFT.BendTransfer (bendPath)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule pageScreen)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (isUpper leg)
open Coordinates (screen screenTime)

/-- The share along the legs of the window `k` at a height on the screen. -/
def screenShare (ε : ℝ) (F k : ℕ) (z : ℝ) : ℝ :=
  windowShare F k (screenTime ε (axisPoint z))

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack δ ε : ℝ}
  (M : BookChoices s slack) {k : Fin (bookFlips w).length} {side : Bool} {lo hi : ℝ}

theorem screenShare_timeHeight (hε : ε < 1 / 2) (F k : ℕ) (t : ℝ) :
    screenShare ε F k (timeHeight ε t) = windowShare F k t :=
  congrArg (windowShare F k)
    (screenTime_of_height (p := axisPoint (timeHeight ε t)) (by linarith) rfl)

/-- The share at a time beside the middle of a window. -/
theorem windowShare_middle_add (k : Fin (bookFlips w).length) (x : ℝ) :
    windowShare (bookFlips w).length k ((k.1 + 1 / 2) / (bookFlips w).length + x) =
      min 1 (|x| / (MoveBall.rate / (12 * (bookFlips w).length))) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have e : ((bookFlips w).length : ℝ) * ((k.1 + 1 / 2) / (bookFlips w).length + x) -
      (k.1 + 1 / 2) = (bookFlips w).length * x := by
    field_simp
    ring
  rw [windowShare, e, abs_mul, abs_of_pos hF]
  norm_num [MoveBall.rate]
  congr 1
  field_simp
  ring

namespace BookChoices

/-- **At the ends of a band** the share is small and almost one. -/
theorem screenShare_ends (hε : ε < 1 / 2) (hδ : 20 * slack ≤ δ)
    (hinner : (bif side then hi else lo) = timeHeight ε
      ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (M.edge k * M.range)))
    (houter : (bif side then lo else hi) = timeHeight ε
      ((k.1 + 1 / 2) / (bookFlips w).length +
        outward side * (1 / (20 * (bookFlips w).length)))) :
    screenShare ε (bookFlips w).length k (bif side then hi else lo) ≤ δ ∧
      1 - δ ≤ screenShare ε (bookFlips w).length k (bif side then lo else hi) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hslack : 0 ≤ slack := M.tol_pos.le.trans M.tol_le_slack
  have hd : 0 ≤ M.edge k * M.range := by
    obtain ⟨_, hT⟩ := M.staged k
    exact M.range_pos.le.trans hT.range_le_edge
  have hH : MoveBall.rate / (12 * ((bookFlips w).length : ℝ)) ≤
      1 / (20 * (bookFlips w).length) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num [MoveBall.rate]
    linarith
  have hH₀ : 0 < MoveBall.rate / (12 * ((bookFlips w).length : ℝ)) :=
    div_pos (by norm_num [MoveBall.rate]) (by positivity)
  constructor
  · rw [hinner, screenShare_timeHeight hε, windowShare_middle_add, abs_mul,
      DualModel.abs_outward, one_mul, abs_of_nonneg hd]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hH₀]
    nlinarith [M.flat k, M.range_pos, M.corner_le_slack]
  · rw [houter, screenShare_timeHeight hε, windowShare_middle_add, abs_mul,
      DualModel.abs_outward, one_mul, abs_of_nonneg (by positivity),
      min_eq_left ((one_le_div hH₀).2 hH)]
    linarith

/-- **The legs of a side are on the paths of the bend in its band**, shown with the depth moved
by any function of the place on the screen. -/
theorem exists_bendPath_band (hε : ε < 1 / 2) (f : ℝ × ℝ → ℝ) (hδ : 20 * slack ≤ δ) (j : Fin 4)
    (hj : isUpper ((bookFlips w)[k.1].order.symm j) = side) {p : ℝ × ℝ × ℝ}
    (hp : (∃ r ∈ Icc (12 / 17 : ℝ) 1, p = spider
          (Model.centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) (bookFlips w)[k.1]
          (M.straighten k) (bookFlips w).length k (leg j r)) ∨
        ∃ r, p = toSpace (legEnd (bookSchedule w) k j) r ∧ MoveBall.rate / 12 ≤
          outward side * (((bookFlips w).length : ℝ) * r - (k.1 + 1 / 2)))
    (hout : M.edge k * M.range ≤
      |((M.move k).apply 1 p).2.2 - (k.1 + 1 / 2) / (bookFlips w).length|) :
    let y : ℝ × ℝ × ℝ := ((screen n ε ((M.move k).apply 1 p)).1 +
      f (screen n ε ((M.move k).apply 1 p)).2, (screen n ε ((M.move k).apply 1 p)).2)
    let σ := screenShare ε (bookFlips w).length k y.2.2
    let q := Real.bendProfile M.corner σ
    ∃ τ ∈ Ioc (0 : ℝ) 1, (τ = σ ∨ 1 - δ ≤ τ ∧ 1 - δ ≤ σ) ∧ |q - (1 - τ)| ≤ δ ∧
      y = (pageScreen n f).point (bendPath (place (quadCorner (bookSchedule w) k) 0)
        (windowMean w k) (legEnd (bookSchedule w) k j) τ q) y.2.2 := by
  intro y σ q
  have hB := M.isWindowMove k
  have hslack : 0 ≤ slack := M.tol_pos.le.trans M.tol_le_slack
  have hσ : σ = windowShare (bookFlips w).length k ((M.move k).apply 1 p).2.2 :=
    screenShare_timeHeight hε _ _ _
  have hpoint : ∀ z : ℂ, (M.move k).apply 1 p = toSpace z ((M.move k).apply 1 p).2.2 →
      y = (pageScreen n f).point z y.2.2 := fun z e => by
    have h := Stages.pageScreen_point n f ε z ((M.move k).apply 1 p).2.2
    rw [← e] at h
    exact h
  rcases hp with ⟨r, hr, rfl⟩ | ⟨r, rfl, hr⟩
  · obtain ⟨turn, hT⟩ := M.staged k
    have hpass := hT.pass j
    rw [BookShears.line, slot_leg_one] at hpass
    obtain ⟨τ, hτ, hor, hnear, e⟩ := exists_bendPath_leg hB (M.straightening k).contDiff
      (M.straightening k).boundary (M.near k) (M.fixed k) (by linarith [M.tol_le]) j
      (fun σ' hσ' => (M.collar k _ σ' hσ').imp fun _ h => ⟨h.1, h.2.2⟩) (M.far k j) hpass hr rfl
      ((hT.high_le_edge j).trans (hout.trans_eq (by simp [windowTime])))
    refine ⟨τ, hτ, ?_, ?_, hpoint _ ?_⟩
    · rw [hσ]
      exact hor.imp_right fun h =>
        ⟨by linarith [M.tol_le_slack], by linarith [M.tol_le_slack]⟩
    · show |Real.bendProfile M.corner σ - (1 - τ)| ≤ δ
      rw [hσ]
      refine hnear.trans ?_
      show 4 * M.corner + _ ≤ _
      linarith [M.tol_le_slack, M.corner_le_slack]
    · show _ = toSpace (bendPath _ _ _ τ (Real.bendProfile M.corner σ)) _
      rw [hσ]
      exact e
  · have hu : 2 * M.range < |((M.move k).frame
        (leg ((bookFlips w)[k.1].order.symm j) 1)).1| :=
      M.far k j _ (by rw [sub_self, norm_zero]; linarith [M.tol_pos])
    obtain ⟨hone, hfix⟩ := apply_one_lane hB j hu (t := r) (by rw [hj]; exact hr)
    have hzero : Real.bendProfile M.corner 1 = 0 :=
      Real.bendProfile.of_one_le M.corner_pos M.corner_le (le_abs_self 1)
    have hσ₁ : σ = 1 := by
      rw [hσ, hfix]
      exact hone
    refine ⟨1, ⟨one_pos, le_rfl⟩, Or.inl hσ₁.symm, ?_, hpoint _ ?_⟩
    · show |Real.bendProfile M.corner σ - (1 - 1)| ≤ δ
      rw [hσ₁, hzero]
      simp
      linarith
    · show _ = toSpace (bendPath _ _ _ 1 (Real.bendProfile M.corner σ)) _
      rw [hσ₁, hzero, hfix]
      simp [toSpace, bendPath]

end BookChoices

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
