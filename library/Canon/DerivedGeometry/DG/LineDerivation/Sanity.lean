import Canon.DerivedGeometry.DG.LineDerivation

/-!
# Tests for the vector field of the affine line

`d/dx` sends `x` to `1`, `x ^ (n + 1)` to `(n + 1) x ^ n` and kills the constants; it is the only
derivation of `k[x]` over `k` with the first of these values.
-/

namespace DerivedGeometry.LineDerivationSanity

universe u

variable (k : Type u) [CommRing k]

/-- The derivative of the coordinate is `1`. -/
theorem lineDerivation_X :
    (lineDerivation k).toLinearMap (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) =
      (1 : MvPolynomial (Fin 1) k) :=
  MvPolynomial.pderiv_X_self _

/-- The derivative of a power of the coordinate. -/
theorem lineDerivation_pow (n : ℕ) :
    (lineDerivation k).toLinearMap (MvPolynomial.X 0 ^ (n + 1) : MvPolynomial (Fin 1) k) =
      ((n + 1 : ℕ) : MvPolynomial (Fin 1) k) * MvPolynomial.X 0 ^ n := by
  show MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X 0 ^ (n + 1) : MvPolynomial (Fin 1) k) = _
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, Nat.add_sub_cancel]

/-- The constants are killed. -/
theorem lineDerivation_C (r : k) :
    (lineDerivation k).toLinearMap (MvPolynomial.C r : MvPolynomial (Fin 1) k) =
      (0 : MvPolynomial (Fin 1) k) :=
  MvPolynomial.pderiv_C

/-- It is the one derivation of `k[x]` that sends `x` to `1`. -/
theorem lineDerivation_eq_of_X
    (D : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k))
    (hD : D (MvPolynomial.X 0) = 1) (p : MvPolynomial (Fin 1) k) :
    D p = (show MvPolynomial (Fin 1) k from (lineDerivation k).toLinearMap p) := by
  have h : D = MvPolynomial.pderiv 0 := MvPolynomial.derivation_ext fun i => by
    rw [Subsingleton.elim i 0, hD, MvPolynomial.pderiv_X_self]
  subst h
  rfl

end DerivedGeometry.LineDerivationSanity
