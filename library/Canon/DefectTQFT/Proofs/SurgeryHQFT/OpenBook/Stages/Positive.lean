/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Configuration
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Table

/-!
# The triangles of a crossing are positive

Seen from the middle of the two slots the centres of the slits are `∓ζ / 2` for a direction `ζ`.
The first triangles are positive while `ζ` points to the right, the fifth ones while it points up
and the last ones while it points to the left; where two of these meet the flips between them may
be made.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Corners`: the places of the corners of a window.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Corners.window_pos`: positivity.
-/

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (cross slitDir)

/-- The place of the neighbours, the bottom and the top seen from the middle of a crossing. -/
structure Corners where
  /-- The abscissa of the bottom and of the top. -/
  axisAt : ℝ
  /-- The height of the top. -/
  high : ℝ
  /-- The left neighbour. -/
  left : ℂ
  /-- The right neighbour. -/
  right : ℂ
  high_ge : 1000 ≤ high
  axisAt_le : |axisAt| ≤ high / 500
  left_re : left.re ≤ -(27 / 20)
  left_re_ge : -(high / 500) ≤ left.re
  left_im : |left.im| ≤ 1
  right_re : 27 / 20 ≤ right.re
  right_re_le : right.re ≤ high / 500
  right_im : |right.im| ≤ 1

namespace Corners

variable (F : Corners)

/-- The places of the corners for the direction `ζ`. -/
def place (ζ : ℂ) : Local → ℂ
  | .bot => ⟨F.axisAt, -F.high⟩
  | .top => ⟨F.axisAt, F.high⟩
  | .a => -(1 / 2 : ℝ) • ζ - (1 / 20 : ℝ) • slitDir
  | .b => -(1 / 2 : ℝ) • ζ + (1 / 20 : ℝ) • slitDir
  | .c => (1 / 2 : ℝ) • ζ - (1 / 20 : ℝ) • slitDir
  | .e => (1 / 2 : ℝ) • ζ + (1 / 20 : ℝ) • slitDir
  | .p => F.left
  | .q => F.right

variable {F}

theorem bottom_pos {m H : ℝ} {u v : ℂ} (hH : 1000 ≤ H) (hgap : 1 / 20 ≤ u.re - v.re)
    (hu : |u.im| ≤ 2) (hv : |v.im| ≤ 2) (hum : |u.re - m| ≤ H / 200) (hvm : |v.re - m| ≤ H / 200) :
    0 < cross ⟨m, -H⟩ u v := by
  have h1 : -((H / 200) * 2) ≤ (u.re - m) * v.im := by
    refine le_trans (neg_le_neg ?_) (neg_abs_le _)
    rw [abs_mul]
    exact mul_le_mul hum hv (abs_nonneg _) (by linarith)
  have h2 : u.im * (v.re - m) ≤ 2 * (H / 200) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul hu hvm (abs_nonneg _) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left hgap (show (0 : ℝ) ≤ H by linarith)
  simp only [cross]
  linarith

theorem top_pos {m H : ℝ} {u v : ℂ} (hH : 1000 ≤ H) (hgap : 1 / 20 ≤ u.re - v.re)
    (hu : |u.im| ≤ 2) (hv : |v.im| ≤ 2) (hum : |u.re - m| ≤ H / 200) (hvm : |v.re - m| ≤ H / 200) :
    0 < cross u ⟨m, H⟩ v := by
  have h1 : -((H / 200) * 2) ≤ u.im * (v.re - m) := by
    refine le_trans (neg_le_neg ?_) (neg_abs_le _)
    rw [abs_mul, mul_comm _ (2 : ℝ)]
    exact mul_le_mul hu hvm (abs_nonneg _) (by norm_num)
  have h2 : (u.re - m) * v.im ≤ H / 200 * 2 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul hum hv (abs_nonneg _) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hgap (show (0 : ℝ) ≤ H by linarith)
  simp only [cross]
  linarith

theorem top_pos' {m H : ℝ} {u v : ℂ} (hH : 1000 ≤ H) (hgap : 1 / 20 ≤ v.re - u.re)
    (hu : |u.im| ≤ 2) (hv : |v.im| ≤ 2) (hum : |u.re - m| ≤ H / 200) (hvm : |v.re - m| ≤ H / 200) :
    0 < cross u v ⟨m, H⟩ := by
  have := top_pos hH hgap hv hu hvm hum
  simp only [cross] at this ⊢
  linarith

/-- The directions at which the triangles after `k` flips are asked to be positive: to the right
before the fifth flip, up in between, to the left after the fourth. -/
def Allowed (k : Fin 10) (ζ : ℂ) : Prop :=
  (k.val < 4 → 7 / 10 ≤ ζ.re ∧ 0 ≤ ζ.im) ∧ (0 < k.val → k.val < 9 → 7 / 10 ≤ ζ.im ∧ |ζ.re| ≤ 71 / 100) ∧
    (4 < k.val → ζ.re ≤ -(7 / 10) ∧ 0 ≤ ζ.im)

/-- The corners of the slits and the neighbours stay in a band that is narrow next to the top. -/
theorem place_mem (F : Corners) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {u : Local} (hb : u ≠ .bot) (ht : u ≠ .top) :
    |(F.place ζ u).im| ≤ 2 ∧ |(F.place ζ u).re - F.axisAt| ≤ F.high / 200 := by
  have hx := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hH := F.high_ge
  have hm := abs_le.1 F.axisAt_le
  have hl := F.left_re
  have hl' := F.left_re_ge
  have hli := abs_le.1 F.left_im
  have hr := F.right_re
  have hr' := F.right_re_le
  have hri := abs_le.1 F.right_im
  cases u <;> first | contradiction |
    (simp [place, slitDir, abs_le]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)

-- the hundred cases need more heartbeats than the default
set_option maxHeartbeats 3000000 in
/-- **The triangles of a window are positive.** -/
theorem window_pos (F : Corners) {k : Fin 10} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hk : Allowed k ζ)
    (j : Fin 10) :
    0 < cross (F.place ζ (window k j 0)) (F.place ζ (window k j 1))
      (F.place ζ (window k j 2)) := by
  have hx := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hH := F.high_ge
  have hm := abs_le.1 F.axisAt_le
  have hl := F.left_re
  have hl' := F.left_re_ge
  have hli := abs_le.1 F.left_im
  have hr := F.right_re
  have hr' := F.right_re_le
  have hri := abs_le.1 F.right_im
  obtain ⟨hR, hU, hL⟩ := hk
  have B := @place_mem F ζ hζ
  fin_cases k <;> fin_cases j <;>
    simp [window, windowStart, flipped] at hR hU hL ⊢ <;>
    first
    | exact bottom_pos hH (by simp [place, slitDir]; linarith) (B (by decide) (by decide)).1
        (B (by decide) (by decide)).1 (B (by decide) (by decide)).2 (B (by decide) (by decide)).2
    | exact top_pos hH (by simp [place, slitDir]; linarith) (B (by decide) (by decide)).1
        (B (by decide) (by decide)).1 (B (by decide) (by decide)).2 (B (by decide) (by decide)).2
    | exact top_pos' hH (by simp [place, slitDir]; linarith) (B (by decide) (by decide)).1
        (B (by decide) (by decide)).1 (B (by decide) (by decide)).2 (B (by decide) (by decide)).2
    | (simp [cross, place, slitDir]; nlinarith)
    | (obtain ⟨hy', hx'⟩ := hU
       rw [abs_le] at hx'
       simp [cross, place, slitDir]
       nlinarith [mul_nonneg (sub_nonneg.2 hx'.2) (sub_nonneg.2 hli.1),
         mul_nonneg (sub_nonneg.2 hx'.1) (sub_nonneg.2 hli.2),
         mul_nonneg (sub_nonneg.2 hx'.2) (sub_nonneg.2 hli.2),
         mul_nonneg (sub_nonneg.2 hx'.1) (sub_nonneg.2 hli.1),
         mul_nonneg (sub_nonneg.2 hx'.2) (sub_nonneg.2 hri.1),
         mul_nonneg (sub_nonneg.2 hx'.1) (sub_nonneg.2 hri.2),
         mul_nonneg (sub_nonneg.2 hx'.2) (sub_nonneg.2 hri.2),
         mul_nonneg (sub_nonneg.2 hx'.1) (sub_nonneg.2 hri.1),
         mul_nonneg (sub_nonneg.2 hy') (sub_nonneg.2 hl),
         mul_nonneg (sub_nonneg.2 hy') (sub_nonneg.2 hr)])

end Corners

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
