import Canon.Associator.Drinfeld
import Canon.KZ.Associator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Words in the pairs of strands that realise the Knizhnik–Zamolodchikov associator

The polynomial made of the terms of degree at most `m` of the associator, in the two pairs of
neighbouring strands divided by `2πi`, has the truncated value at every family of elements for
the pairs.

## Main definitions

* `Export.kzTruncation m`: the polynomial in the ordered pairs of strands.
-/

noncomputable section

namespace Export

/-- The two pairs of neighbouring strands of three, as scaled letters. -/
def kzLetters : Fin 2 → FreeAlgebra ℂ {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
  ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • FreeAlgebra.ι ℂ ⟨(0, 1), by decide⟩,
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • FreeAlgebra.ι ℂ ⟨(1, 2), by decide⟩]

/-- The terms of degree at most `m` of the associator, in the pairs of neighbouring strands. -/
def kzTruncation (m : ℕ) : FreeAlgebra ℂ {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
  ∑ n ∈ Finset.range (m + 1),
    FreeAlgebra.lift ℂ kzLetters (GradedCompletion.component _ n KZ.phi)

/-- The value of the truncation at a family is the sum of the values of the terms. -/
theorem lift_kzTruncation {A : Type*} [Ring A] [Algebra ℂ A]
    (f : {p : Fin 3 × Fin 3 // p.1 ≠ p.2} → A) (m : ℕ) :
    FreeAlgebra.lift ℂ f (kzTruncation m) =
      ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff n (Associator.eval KZ.phi
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • f ⟨(0, 1), by decide⟩)
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • f ⟨(1, 2), by decide⟩)) := by
  rw [kzTruncation, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Associator.eval, PowerSeries.coeff_map, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun i => ?_)) _
  fin_cases i <;> simp [kzLetters]

end Export
