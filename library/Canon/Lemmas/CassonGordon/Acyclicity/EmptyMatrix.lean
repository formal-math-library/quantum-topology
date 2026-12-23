/-
The signature defect of an empty twisted intersection matrix.
-/
import Canon.Knot.CassonGordonSignature

/-!
# The defect of the empty matrix

The empty matrix has signature zero everywhere on the circle, so its defect for `r` copies and the
ordinary signature `sW` is `-sW / r`.

## Main results

* `Knot.CassonGordon.isDefect_empty`.
-/

open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsCassonGordonSignature (hermitianSignature IsAveragedSignature IsDefect)

/-- An empty matrix has signature zero. -/
theorem hermitianSignature_empty (A : Matrix (Fin 0) (Fin 0) ℂ) : hermitianSignature A = 0 := by
  simp [hermitianSignature, Matrix.charpoly, Matrix.det_isEmpty]

/-- **The defect of the empty matrix.** -/
theorem isDefect_empty (ζ₀ : Circle) (r : ℕ) (sW : ℤ) :
    IsDefect (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) ζ₀ r sW (-(sW : ℚ) / r) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ζ₀
  exact ⟨0, ⟨θ, 0, 0, hθ, Filter.Eventually.of_forall fun _ => hermitianSignature_empty _,
    Filter.Eventually.of_forall fun _ => hermitianSignature_empty _, by simp⟩, by rw [zero_sub]⟩

end Knot.CassonGordon

end
