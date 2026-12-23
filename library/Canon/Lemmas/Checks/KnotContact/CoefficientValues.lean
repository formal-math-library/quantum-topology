/-
Values of the coefficients of conormal algebras at signs.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Values of coefficients

The coefficients `ℤ[λ^±1, μ^±1, U^±1]` of the algebra of a conormal torus are compared at the values
`1` and `-1` of the variables.

## Main definitions

* `Checks.ConormalDGA.monomial`: the monomials in `λ`, `μ` and `U`.
* `Checks.ConormalDGA.unknotScalar`: the element `U + λ + μ + λ μ`.
* `Checks.ConormalDGA.signValue`: the value of a coefficient at three signs.
-/

noncomputable section

namespace Checks.ConormalDGA

/-- The monomial with the exponents `v` of `λ`, `μ` and `U`. -/
def monomial (v : Fin 3 → ℤ) : AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ) :=
  AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm v) 1

/-- The element `U + λ + μ + λ μ`. -/
def unknotScalar : AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ) :=
  monomial ![0, 0, 1] + monomial ![1, 0, 0] + monomial ![0, 1, 0] + monomial ![1, 1, 0]

/-- The value of a coefficient where `λ`, `μ` and `U` are the signs `u`. -/
def signValue (u : Fin 3 → ℤˣ) : AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ) →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ (Fin 3 →₀ ℤ) ((Units.coeHom ℤ).comp
    { toFun := fun a => ∏ i, u i ^ a.toAdd i
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] })

theorem signValue_single (u : Fin 3 → ℤˣ) (v : Fin 3 → ℤ) (z : ℤ) :
    signValue u (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm v) z) =
      z * (∏ i, u i ^ v i : ℤˣ) := by
  simp [signValue]

theorem signValue_unknotScalar (u : Fin 3 → ℤˣ) :
    signValue u unknotScalar = u 2 + u 0 + u 1 + u 0 * u 1 := by
  simp [unknotScalar, monomial, signValue_single, Fin.prod_univ_three]

end Checks.ConormalDGA

end
