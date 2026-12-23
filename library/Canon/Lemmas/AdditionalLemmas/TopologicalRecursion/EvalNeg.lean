/-
Power series with the variable replaced by its negative.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Series

/-!
# Power series at `-X`

## Main results

* `AdditionalLemmas.TopologicalRecursion.coeff_evalNegHom`: the coefficients.
* `AdditionalLemmas.TopologicalRecursion.exists_sq_eq_evalNegHom`: square roots with constant term `1`.
-/

namespace AdditionalLemmas.TopologicalRecursion

open PowerSeries

/-- Replacing the variable by its negative changes the signs of the odd coefficients. -/
theorem coeff_evalNegHom (F : ℂ⟦X⟧) (n : ℕ) : coeff n (evalNegHom F) = (-1) ^ n * coeff n F :=
  coeff_rescale F (-1) n

/-- The constant term stays the same. -/
theorem constantCoeff_evalNegHom (F : ℂ⟦X⟧) : constantCoeff (evalNegHom F) = constantCoeff F := by
  simpa using coeff_evalNegHom F 0

/-- A series with constant term `1` at `-X` is the square of one series with constant term `1`, whose
first coefficient is minus half its own. -/
theorem exists_sq_eq_evalNegHom {F : ℂ⟦X⟧} (hF : constantCoeff F = 1) :
    ∃ T : ℂ⟦X⟧, T ^ 2 = evalNegHom F ∧ constantCoeff T = 1 ∧ coeff 1 T = -(coeff 1 F / 2) := by
  obtain ⟨T, hT, hT0⟩ :=
    FurtherTheory.exists_sq_eq_of_constantCoeff ((constantCoeff_evalNegHom F).trans hF)
  refine ⟨T, hT, hT0, ?_⟩
  have h := congrArg (coeff 1) hT
  rw [sq, coeff_one_mul, hT0, coeff_evalNegHom] at h
  linear_combination h / 2

end AdditionalLemmas.TopologicalRecursion
