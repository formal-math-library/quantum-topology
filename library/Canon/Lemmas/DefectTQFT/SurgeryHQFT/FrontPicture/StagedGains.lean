/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedLeg
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFrame

/-!
# Shears with given rows

A linear picture reads a vector by three rows: the depth, the place across and the height.  A
linear shear replaces one of the last two rows by itself plus multiples of the other two, so it
can give it any direction that lies on the side of the old one.  Four shears in turn thus take
the two screen rows through a sequence of directions, up to positive factors, when the
determinants of consecutive directions with the depth keep the sign of that of the picture.

## Main definitions

* `RibbonGraphB.ScreenShear.read`: the picture of a vector by three rows.
* `RibbonGraphB.ScreenShear.rowDet`: the determinant of two consecutive rows with the depth.

## Main results

* `RibbonGraphB.ScreenShear.exists_gains`: the gains.
-/

noncomputable section

namespace RibbonGraphB.ScreenShear

/-- The picture of a vector by three rows. -/
def read (X Y H v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (dot3 X v, dot3 Y v, dot3 H v)

/-- The determinant of the rows `i` and `i + 1` with the depth, the place across before the
height. -/
def rowDet (X : ℝ × ℝ × ℝ) (R : ℕ → ℝ × ℝ × ℝ) (i : ℕ) : ℝ :=
  bif i % 2 == 1 then det3 X (R i) (R (i + 1)) else det3 X (R (i + 1)) (R i)

/-- A shear gives the moved row any direction on the side of the old one. -/
theorem exists_gain (X r o T : ℝ × ℝ × ℝ) {c : ℝ} (hc : 0 < c)
    (h : 0 < det3 X T o * det3 X r o) :
    ∃ g : ℝ × ℝ, ∃ μ > 0, ∀ v,
      dot3 r v + (g.1 * dot3 X v + g.2 * (c * dot3 o v)) = μ * dot3 T v := by
  have hC : det3 X T o ≠ 0 := left_ne_zero_of_mul h.ne'
  refine ⟨(det3 T r o / det3 X T o, det3 X r T / det3 X T o / c),
    det3 X r o / det3 X T o, ?_, fun v => ?_⟩
  · rcases mul_pos_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_pos h₂ h₁
    · exact div_pos_of_neg_of_neg h₂ h₁
  · field_simp
    simp only [det3, dot3]
    ring

/-- **Four shears take the screen rows through given directions.** -/
theorem exists_gains (X Y : ℝ × ℝ × ℝ) (R : ℕ → ℝ × ℝ × ℝ)
    (h : ∀ i < 4, 0 < rowDet X R i * det3 X Y (R 0)) :
    ∃ g : ℕ → ℝ × ℝ, ∃ μ : ℕ → ℝ, μ 0 = 1 ∧ (∀ i ≤ 4, 0 < μ i) ∧ ∀ v, ∀ i < 4,
      kept i (state g (read X Y (R 0) v) i) = μ i * dot3 (R i) v ∧
      moved i (state g (read X Y (R 0) v) (i + 1)) = μ (i + 1) * dot3 (R (i + 1)) v ∧
      moved (i + 1) (state g (read X Y (R 0) v) (i + 1)) = μ i * dot3 (R i) v := by
  have h₀ := h 0 (by norm_num)
  have h₁ := h 1 (by norm_num)
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 (by norm_num)
  simp [rowDet] at h₀ h₁ h₂ h₃
  have key : ∀ {a b D : ℝ}, 0 < a * D → 0 < b * D → 0 < a * b := fun {a b D} ha hb =>
    pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos ha hb) (by ring : _ = a * b * (D * D)))
      (mul_self_nonneg D)
  obtain ⟨g₀, μ₁, p₁, e₀⟩ := exists_gain X Y (R 0) (R 1) one_pos h₀
  have a₁ : 0 < det3 X (R 2) (R 1) * det3 X (R 0) (R 1) := by
    refine lt_of_lt_of_eq (key h₁ h₀) ?_
    simp only [det3]
    ring
  obtain ⟨g₁, μ₂, p₂, e₁⟩ := exists_gain X (R 0) (R 1) (R 2) p₁ a₁
  have a₂ : 0 < det3 X (R 3) (R 2) * det3 X (μ₁ • R 1) (R 2) := by
    refine lt_of_lt_of_eq (mul_pos p₁ (key h₂ h₁)) ?_
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  obtain ⟨g₂, μ₃, p₃, e₂⟩ := exists_gain X (μ₁ • R 1) (R 2) (R 3) p₂ a₂
  have a₃ : 0 < det3 X (R 4) (R 3) * det3 X (μ₂ • R 2) (R 3) := by
    refine lt_of_lt_of_eq (mul_pos p₂ (key h₃ h₂)) ?_
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  obtain ⟨g₃, μ₄, p₄, e₃⟩ := exists_gain X (μ₂ • R 2) (R 3) (R 4) p₃ a₃
  have hs : ∀ (m : ℝ) (r v : ℝ × ℝ × ℝ), dot3 (m • r) v = m * dot3 r v := fun m r v => by
    simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [hs] at e₂ e₃
  refine ⟨fun i => if i = 0 then g₀ else if i = 1 then g₁ else if i = 2 then g₂ else g₃,
    fun i => if i = 0 then 1 else if i = 1 then μ₁ else if i = 2 then μ₂ else
      if i = 3 then μ₃ else μ₄, rfl, fun i hi => ?_, fun v i hi => ?_⟩
  · dsimp only
    split_ifs
    exacts [one_pos, p₁, p₂, p₃, p₄]
  · have f₀ := e₀ v
    have f₁ := e₁ v
    have f₂ := e₂ v
    have f₃ := e₃ v
    interval_cases i <;> simp [state, kept, moved, screenPoint, read] at f₀ f₁ f₂ f₃ ⊢ <;>
      simp [f₀, f₁, f₂, f₃]

end RibbonGraphB.ScreenShear

end
