/-
Factors between lifts.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree

/-!
# Factors between lifts

Two lifts of a vector to spinors differ by a complex factor.

* `FloerAnalysis.SpinClass.spinorFactor_ne_zero`: the factor is not zero.
* `FloerAnalysis.SpinClass.spinorFactor_trans`: the factors compose.
-/

open PoleDegree EulerVect

namespace FloerAnalysis.SpinClass

/-- A factor to a lift is not zero. -/
theorem spinorFactor_ne_zero {v : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0)
    (h' : IsSpinor v s') (hs' : s' ≠ 0) : spinorFactor s s' ≠ 0 := fun e =>
  hs' (by rw [eq_spinorFactor hv h hs h', e]; simp)

/-- Factors compose. -/
theorem spinorFactor_trans {v : ℝ × ℂ} {s₁ s₂ s₃ : ℂ × ℂ} (hv : v ≠ 0) (h₁ : IsSpinor v s₁)
    (h₁0 : s₁ ≠ 0) (h₂ : IsSpinor v s₂) (h₂0 : s₂ ≠ 0) (h₃ : IsSpinor v s₃) :
    spinorFactor s₁ s₂ * spinorFactor s₂ s₃ = spinorFactor s₁ s₃ := by
  have e₂ := eq_spinorFactor hv h₁ h₁0 h₂
  have e₃ := eq_spinorFactor hv h₂ h₂0 h₃
  set c := spinorFactor s₁ s₂
  set d := spinorFactor s₂ s₃
  have e : s₃ = (c * d * s₁.1, c * d * s₁.2) := by
    rw [e₃, e₂]
    exact Prod.ext (by ring) (by ring)
  rw [e, spinorFactor_mul h₁0]

end FloerAnalysis.SpinClass
