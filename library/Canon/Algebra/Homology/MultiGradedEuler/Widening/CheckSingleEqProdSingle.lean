import Canon.Algebra.Homology.MultiGradedEuler
import Mathlib.Algebra.BigOperators.Pi

namespace MultiGraded.Widening

/-- On a carrier `ι → A` with `ι` finite, `single s 1` is the product over `i` of
`single (Pi.single i (s i)) 1`. -/
theorem single_eq_prod_single {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*}
    [AddCommMonoid A] (s : ι → A) :
    (AddMonoidAlgebra.single s 1 : AddMonoidAlgebra ℤ (ι → A)) =
      ∏ i, AddMonoidAlgebra.single (Pi.single i (s i)) 1 := by
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, Finset.univ_sum_single]

/-- The same over `Fin ℓ → ℚ`, one carrier of `(½ℤ)^ℓ`. -/
theorem single_eq_prod_single_fin_rat {ℓ : ℕ} (s : Fin ℓ → ℚ) :
    (AddMonoidAlgebra.single s 1 : AddMonoidAlgebra ℤ (Fin ℓ → ℚ)) =
      ∏ i, AddMonoidAlgebra.single (Pi.single i (s i)) 1 :=
  single_eq_prod_single s

end MultiGraded.Widening
