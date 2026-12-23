import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra
import Canon.Lemmas.CategoryTheory.PolynomialUnitAction

/-!
# Frobenius algebras on the object of `PolyUnit`

In the monoidal category `PolyUnit`, whose one object has the polynomials over `ℚ` as
endomorphisms, two nonzero rationals `c` and `d` make the object a Frobenius algebra: the unit
is `d`, the multiplication `d⁻¹`, the comultiplication `c` and the counit `c⁻¹`.
-/

open CategoryTheory MonoidalCategory Polynomial

namespace PolyUnit

/-- The Frobenius algebra on the object of `PolyUnit` with unit the constant `d`, multiplication
`d⁻¹`, comultiplication `c` and counit `c⁻¹`, for nonzero rationals `c` and `d`. -/
noncomputable def frobeniusAlgebraIn (c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0) :
    FrobeniusAlgebraIn PolyUnit where
  Q := pt
  v := (C d : ℚ[X])
  v' := (C c⁻¹ : ℚ[X])
  w := (C c : ℚ[X])
  w' := (C d⁻¹ : ℚ[X])
  frobenius :=
    ⟨show (C c * (1 * C d⁻¹) : ℚ[X]) = C d⁻¹ * C c by ring,
      show (C d⁻¹ * C c : ℚ[X]) = C c * (1 * C d⁻¹) by ring⟩
  counit :=
    ⟨show (C c * C c⁻¹ : ℚ[X]) = 1 by rw [← C_mul, mul_inv_cancel₀ hc, C_1],
      show (C c * C c⁻¹ : ℚ[X]) = 1 by rw [← C_mul, mul_inv_cancel₀ hc, C_1]⟩
  unit :=
    ⟨show (C d * C d⁻¹ : ℚ[X]) = 1 by rw [← C_mul, mul_inv_cancel₀ hd, C_1],
      show (C d * C d⁻¹ : ℚ[X]) = 1 by rw [← C_mul, mul_inv_cancel₀ hd, C_1]⟩
  coassoc := show (C c * (C c * 1) : ℚ[X]) = C c * C c by ring
  assoc := show (C d⁻¹ * C d⁻¹ : ℚ[X]) = 1 * (C d⁻¹ * C d⁻¹) by ring

end PolyUnit
