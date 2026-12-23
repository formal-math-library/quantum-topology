/-
Two is invertible in polynomials over a ring in which it is invertible.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Invertible

/-!
# One half in polynomial rings

The families of weighted grids use one half, so the polynomial rings of their variables need an
inverse of two.

## Main declarations

* `MvPolynomial.invertibleTwo` (a local instance where it is used), `MvPolynomial.invOf_two_eq_C`.
-/

namespace MvPolynomial

variable {σ k : Type*} [CommSemiring k] [Invertible (2 : k)]

/-- Two is invertible in polynomials over a ring in which it is.  Files that need it make it a
local instance. -/
@[implicit_reducible]
noncomputable def invertibleTwo : Invertible (2 : MvPolynomial σ k) :=
  (Invertible.map (C : k →+* MvPolynomial σ k) 2).copy _ (map_ofNat C 2).symm

attribute [local instance] invertibleTwo

/-- One half is a constant. -/
theorem invOf_two_eq_C : (⅟2 : MvPolynomial σ k) = C (⅟2 : k) :=
  invOf_eq_left_inv (by rw [← map_ofNat (C : k →+* MvPolynomial σ k), ← map_mul, invOf_mul_self,
    map_one])

end MvPolynomial
