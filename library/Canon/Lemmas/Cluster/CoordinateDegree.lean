import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Degrees in one variable on the field of rational functions in several variables

For an index `i` the field `ℚ(A_j : j ∈ I)` of rational functions embeds in the field of rational
functions in the one variable `A_i` over the field of rational functions in the other variables.
The degree of a nonzero rational function in `A_i`, numerator minus denominator, is additive on
products. This gives homomorphisms `v_i` from the multiplicative group to `ℤ` with
`v_i (A_j) = 1` if `j = i` and `0` otherwise, and with them linear forms on the exterior square
of the multiplicative group that separate the wedges `A_i ∧ A_j`.
-/

noncomputable section

namespace MvPolynomial

variable {I : Type*} [DecidableEq I]

/-- The homomorphism from the polynomials in the variables `I` to the rational functions in the
variable `i` over the field of rational functions in the other variables. -/
def toRatFuncAt (i : I) :
    MvPolynomial I ℚ →+* RatFunc (FractionRing (MvPolynomial {j // j ≠ i} ℚ)) :=
  (algebraMap (Polynomial (FractionRing (MvPolynomial {j // j ≠ i} ℚ)))
      (RatFunc (FractionRing (MvPolynomial {j // j ≠ i} ℚ)))).comp
    ((Polynomial.mapRingHom (algebraMap (MvPolynomial {j // j ≠ i} ℚ)
        (FractionRing (MvPolynomial {j // j ≠ i} ℚ)))).comp
      (((optionEquivLeft ℚ {j // j ≠ i}).toRingEquiv.toRingHom).comp
        (rename (Equiv.optionSubtypeNe i).symm : MvPolynomial I ℚ →ₐ[ℚ] _).toRingHom))

/-- The homomorphism to the rational functions in the variable `i` is injective. -/
theorem toRatFuncAt_injective (i : I) : Function.Injective (toRatFuncAt i) := by
  unfold toRatFuncAt
  rw [RingHom.coe_comp, RingHom.coe_comp, RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp
    ((Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
      ((optionEquivLeft ℚ _).injective.comp
        (rename_injective _ (Equiv.optionSubtypeNe i).symm.injective)))

/-- The variable `i` goes to the variable of the rational functions. -/
theorem toRatFuncAt_X_self (i : I) : toRatFuncAt i (X i) = RatFunc.X := by
  simp [toRatFuncAt, RatFunc.algebraMap_X]

/-- Another variable `j` goes to a constant of the rational functions in the variable `i`. -/
theorem toRatFuncAt_X_of_ne {i j : I} (h : j ≠ i) :
    toRatFuncAt i (X j) = RatFunc.C (algebraMap (MvPolynomial {j // j ≠ i} ℚ)
      (FractionRing (MvPolynomial {j // j ≠ i} ℚ)) (X ⟨j, h⟩)) := by
  simp [toRatFuncAt, Equiv.optionSubtypeNe_symm_of_ne h, RatFunc.algebraMap_C]

/-- The embedding of the field of rational functions in the variables `I` in the field of
rational functions in the variable `i` over the field of rational functions in the others. -/
def fractionToRatFuncAt (i : I) :
    FractionRing (MvPolynomial I ℚ) →+* RatFunc (FractionRing (MvPolynomial {j // j ≠ i} ℚ)) :=
  IsFractionRing.lift (toRatFuncAt_injective i)

/-- The degree in the variable `i` of a nonzero rational function, degree of the numerator minus
degree of the denominator: a homomorphism from the multiplicative group to `ℤ`. -/
def coordinateDegree (i : I) : Additive (FractionRing (MvPolynomial I ℚ))ˣ →+ ℤ where
  toFun u := (fractionToRatFuncAt i ((Additive.toMul u : (FractionRing (MvPolynomial I ℚ))ˣ) :
    FractionRing (MvPolynomial I ℚ))).intDegree
  map_zero' := by
    change (fractionToRatFuncAt i ((1 : (FractionRing (MvPolynomial I ℚ))ˣ) :
      FractionRing (MvPolynomial I ℚ))).intDegree = 0
    rw [Units.val_one, map_one, RatFunc.intDegree_one]
  map_add' u v := by
    change (fractionToRatFuncAt i ((Additive.toMul u * Additive.toMul v :
      (FractionRing (MvPolynomial I ℚ))ˣ) : FractionRing (MvPolynomial I ℚ))).intDegree = _
    rw [Units.val_mul, map_mul, RatFunc.intDegree_mul]
    · exact (map_ne_zero _).2 (Units.ne_zero _)
    · exact (map_ne_zero _).2 (Units.ne_zero _)

/-- The degree in the variable `i` of the coordinate `A_j` is `1` if `j = i` and `0` otherwise. -/
theorem coordinateDegree_of_val_eq (i j : I) (u : (FractionRing (MvPolynomial I ℚ))ˣ)
    (hu : (u : FractionRing (MvPolynomial I ℚ)) = algebraMap (MvPolynomial I ℚ) _ (X j)) :
    coordinateDegree i (Additive.ofMul u) = if j = i then 1 else 0 := by
  change (fractionToRatFuncAt i (u : FractionRing (MvPolynomial I ℚ))).intDegree = _
  rw [hu, fractionToRatFuncAt, IsFractionRing.lift_algebraMap]
  split_ifs with h
  · subst h
    rw [toRatFuncAt_X_self, RatFunc.intDegree_X]
  · rw [toRatFuncAt_X_of_ne h, RatFunc.intDegree_C]

/-- The linear form on the exterior square of the multiplicative group of the field of rational
functions given by the degrees in the variables `i` and `j`: it sends `a ∧ b` to
`v_i(a) v_j(b) - v_j(a) v_i(b)`. -/
def wedgeDegree (i j : I) :
    ⋀[ℤ]^2 (Additive (FractionRing (MvPolynomial I ℚ))ˣ) →ₗ[ℤ] ℤ :=
  exteriorPower.pairingDual ℤ _ 2 (exteriorPower.ιMulti ℤ 2
    ![(coordinateDegree i).toIntLinearMap, (coordinateDegree j).toIntLinearMap])

/-- The value of the degree form of `(i, j)` on a wedge `a ∧ b`. -/
theorem wedgeDegree_ιMulti (i j : I) (a b : Additive (FractionRing (MvPolynomial I ℚ))ˣ) :
    wedgeDegree i j (exteriorPower.ιMulti ℤ 2 ![a, b]) =
      coordinateDegree i a * coordinateDegree j b - coordinateDegree j a * coordinateDegree i b := by
  rw [wedgeDegree, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
  simp

end MvPolynomial

