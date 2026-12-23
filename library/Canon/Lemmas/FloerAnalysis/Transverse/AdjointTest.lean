/-
Test functions for the adjoint of a linearised equation on the strip.
-/
import Canon.Lemmas.FloerAnalysis.Transverse.LinearRegularity

/-!
# Tests for the adjoint equation

A square-integrable field on the strip is a weak solution of a linear equation, with real values on
the edges, if it is orthogonal to the values of the adjoint operator at the fields of linear forms
that are zero on the real vectors at the edges.

## Main definition

* `FloerAnalysis.Transverse.IsAdjointTest`: these forms, with the values of the adjoint.
-/

open HeegaardFloer MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Transverse

variable {d : ℕ}

/-- The field `w` of linear forms is smooth, with compact support, and zero on the real vectors at
the edges of the strip, and `g` is the value at `w` of the adjoint of the operator `D`. -/
structure IsAdjointTest (D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ)
    (w g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ w
  hasCompactSupport : HasCompactSupport w
  apply_eq_zero (t : ℝ) (v : Fin d → ℂ) (hv : v ∈ realVectors d) : w (0, t) v = 0 ∧ w (1, t) v = 0
  continuousOn : ContinuousOn g strip
  support_subset : Function.support g ⊆ tsupport w
  integral_eq (η : ℝ × ℝ → Fin d → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ openStrip) : ∫ q in strip, w q (D η q) = ∫ q in strip, g q (η q)

end FloerAnalysis.Transverse
