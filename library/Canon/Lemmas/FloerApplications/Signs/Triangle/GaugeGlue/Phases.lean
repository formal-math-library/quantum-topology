/-
The turns on the triangle as factors of gauges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnChange
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeGlue

/-!
# Turns as gauge factors

A turn is a field of complex linear isomorphisms that is the identity where its function is a
whole number, and the opposite turn inverts it.

## Main results

* `FarFloer.Signs.phaseField_cancel`, `FarFloer.Signs.phaseField_isUnit`: the fields.
* `FarFloer.Signs.phaseField_eq_one`: the turn where the function is whole.
-/

open FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- A turn shifted by a whole number is the turn. -/
theorem endRotation_shiftEnd_sub_one (k : ℤ) (s : ℝ) :
    FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) (s - 1) =
      FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s := by
  have h := endRotation_affine (d := d) k (1, -1) s
  simp only [Int.cast_one, Int.cast_neg, one_mul, mul_one] at h
  rwa [sub_eq_add_neg]

/-- A turn is the identity where its function is a whole number. -/
theorem phaseField_eq_one (h : ∃ n : ℤ, φ p = n) (k : ℤ) :
    (phaseField φ k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 1 := by
  obtain ⟨n, hn⟩ := h
  have e := endRotation_affine (d := d) k (0, n) 0
  simp only [Int.cast_zero, mul_zero, zero_add] at e
  rw [phaseField, hn, e]
  exact FloerAnalysis.TR.endRotation_zero _

/-- Opposite turns cancel. -/
theorem phaseField_cancel (φ : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) :
    (phaseField φ (-k) p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * phaseField φ k p = 1 ∧
      (phaseField φ k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * phaseField φ (-k) p = 1 :=
  ⟨ContinuousLinearMap.ext fun v => (phaseField_neg φ k p v).1,
    ContinuousLinearMap.ext fun v => (phaseField_neg φ k p v).2⟩

/-- A turn is invertible and commutes with `i`. -/
theorem phaseField_isUnit (φ : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) :
    IsUnit (phaseField φ k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∧
      Commute (phaseField φ k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (FloerAnalysis.Gauge.mulI d) :=
  ⟨isUnit_endRotation _ _,
    ContinuousLinearMap.ext fun v => FloerAnalysis.TR.endRotation_smul_I _ _ v⟩

end FarFloer.Signs
