/-
The mark of a point of a picture is a label with an orientation.
-/
import Canon.DefectTQFT.Gray.Picture
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Marks are labels with orientations

In a picture in space the mark of a point is known from the label of its stratum and from an
oriented frame of the stratum, unless the stratum is seen edge-on there.

* `DefectTQFT.Mark.existsUnique_orientValue_pos`: exactly one mark fits a label and a frame.
-/

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- Exactly one sign makes a number that is not zero positive. -/
theorem existsUnique_sign_mul_pos {r : ℝ} (hr : r ≠ 0) :
    ∃! σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) * r := by
  rcases hr.lt_or_gt with h | h
  · refine ⟨-1, by simpa using h, fun σ hσ => ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [h.not_gt] at hσ
    · rfl
  · refine ⟨1, by simpa using h, fun σ hσ => ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rfl
    · simp [h.not_gt] at hσ

/-- **A mark is a label with an orientation.** Let `v` be a frame of a point, a line or a surface
with the label `l.2`, and let its projection to the last coordinates, as many as the stratum has
dimensions, be a frame too. Then there is exactly one mark with this label that is positive on
`v`. -/
theorem Mark.existsUnique_orientValue_pos (l : Σ i, L i) (hl : l.1 ≠ 3)
    {v : Fin l.1 → Fin 3 → ℝ} (hv : LinearIndependent ℝ fun a (b : Fin l.1) =>
      v a (b.castLE (Nat.le_of_lt_succ l.1.2)).rev) :
    ∃! m : Mark L, m.stratum = l ∧ 0 < m.orientValue (List.ofFn v) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hv)
  obtain ⟨i, x⟩ := l
  match i, x, v with
  | 0, P, v =>
    obtain ⟨σ, hσ, hu⟩ := existsUnique_sign_mul_pos (one_ne_zero (α := ℝ))
    refine ⟨.point P σ, ⟨rfl, by simpa [orientValue] using hσ⟩, fun m ⟨h₁, h₂⟩ => ?_⟩
    cases m with
    | point Q τ =>
      rw [hu τ (by simpa [orientValue] using h₂), show Q = P by simpa [stratum] using h₁]
    | _ => simp [stratum] at h₁
  | 1, X, (v : Fin 1 → Fin 3 → ℝ) =>
    obtain ⟨σ, hσ, hu⟩ := existsUnique_sign_mul_pos (r := v 0 2)
      fun h => hd.ne_zero ((Matrix.det_fin_one _).trans h)
    refine ⟨.line X σ, ⟨rfl, by simpa [orientValue] using hσ⟩, fun m ⟨h₁, h₂⟩ => ?_⟩
    cases m with
    | line Y τ =>
      rw [hu τ (by simpa [orientValue] using h₂), show Y = X by simpa [stratum] using h₁]
    | _ => simp [stratum] at h₁
  | 2, x, (v : Fin 2 → Fin 3 → ℝ) =>
    obtain ⟨σ, hσ, hu⟩ := existsUnique_sign_mul_pos (r := v 0 2 * v 1 1 - v 0 1 * v 1 2)
      fun h => hd.ne_zero ((Matrix.det_fin_two _).trans h)
    refine ⟨.surface (x, σ), ⟨rfl, by simpa [orientValue] using hσ⟩, fun m ⟨h₁, h₂⟩ => ?_⟩
    cases m with
    | surface y =>
      obtain ⟨y, τ⟩ := y
      rw [hu τ (by simpa [orientValue] using h₂), show y = x by simpa [stratum] using h₁]
    | crease y => simp [orientValue] at h₂
    | _ => simp [stratum] at h₁
  | 3, _, _ => exact absurd rfl hl

end DefectTQFT
