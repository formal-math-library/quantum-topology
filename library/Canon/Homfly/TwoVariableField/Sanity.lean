/-
Tests for the field of rational functions in `a` and `q`.
-/
import Canon.Homfly.TwoVariableField
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Tests for `ℚ(a, q)`

* `a` and `q` are algebraically independent over `ℚ` and generate the field;
* monomials in `a` and `q` differ for different exponents;
* the Adams operations and the inclusion of `ℚ(q)` have the stated values.
-/

noncomputable section

namespace Homfly.AQFieldSanity

open MvPolynomial

/-- The variables are the images of the two variables of the polynomial ring. -/
lemma aeval_eq_algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    aeval ![(AQField.a : AQField), (AQField.q : AQField)] p =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField p := by
  have h : (aeval ![(AQField.a : AQField), (AQField.q : AQField)] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AQField) =
      IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) AQField :=
    MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [AQField.a, AQField.q, AQField.var]
  exact DFunLike.congr_fun h p

/-- The two variables are algebraically independent: no relation holds between them. -/
theorem algebraicIndependent_a_q :
    AlgebraicIndependent ℚ ![(AQField.a : AQField), (AQField.q : AQField)] := by
  intro p p' h
  rw [aeval_eq_algebraMap, aeval_eq_algebraMap] at h
  exact IsFractionRing.injective _ _ h

/-- Every element is a quotient of polynomials in the two variables. -/
theorem exists_div (x : AQField) : ∃ p d : MvPolynomial (Fin 2) ℚ, d ≠ 0 ∧
    x = aeval ![(AQField.a : AQField), (AQField.q : AQField)] p /
      aeval ![(AQField.a : AQField), (AQField.q : AQField)] d := by
  obtain ⟨p, d, hd, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℚ) x
  exact ⟨p, d, nonZeroDivisors.ne_zero hd, by rw [aeval_eq_algebraMap, aeval_eq_algebraMap, h]⟩

/-- Neither variable has a positive power equal to one. -/
theorem pow_ne_one {n : ℕ} (hn : n ≠ 0) :
    (AQField.a : AQField) ^ n ≠ 1 ∧ (AQField.q : AQField) ^ n ≠ 1 := by
  constructor
  all_goals intro h
  · have := algebraicIndependent_a_q (a₁ := (X 0 : MvPolynomial (Fin 2) ℚ) ^ n) (a₂ := 1)
      (by simpa using h)
    simpa [hn] using congrArg (eval fun _ => (0 : ℚ)) this
  · have := algebraicIndependent_a_q (a₁ := (X 1 : MvPolynomial (Fin 2) ℚ) ^ n) (a₂ := 1)
      (by simpa using h)
    simpa [hn] using congrArg (eval fun _ => (0 : ℚ)) this

/-- The two variables are different, and `q - q⁻¹` is not zero. -/
theorem a_ne_q : (AQField.a : AQField) ≠ AQField.q ∧
    (AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := algebraicIndependent_a_q (a₁ := (X 0 : MvPolynomial (Fin 2) ℚ)) (a₂ := X 1)
      (by simpa using h)
    exact absurd (X_injective this) (by decide)
  · refine (pow_ne_one (n := 2) (by omega)).2 ?_
    rw [sub_eq_zero] at h
    rw [pow_two]
    nth_rw 1 [h]
    exact Units.inv_mul _

/-- The Adams operation raises both variables to the power `s`. -/
theorem adams_variables {s : ℕ} (hs : 0 < s) :
    AQField.adams s AQField.a = (AQField.a : AQField) ^ s ∧
      AQField.adams s AQField.q = (AQField.q : AQField) ^ s := by
  constructor
  all_goals
    simp only [AQField.adams, AQField.powVars, dif_pos hs, AQField.a, AQField.q, AQField.var, Units.val_mk0,
      IsFractionRing.map, IsLocalization.map_eq]
    simp

/-- The inclusion of `ℚ(q)` sends its variable to `q`. -/
theorem ofQ_X : AQField.ofQ RatFunc.X = (AQField.q : AQField) := by
  unfold AQField.ofQ
  rw [← RatFunc.algebraMap_X]
  exact (RatFunc.liftRingHom_algebraMap _ _ _).trans (Polynomial.aeval_X _)

end Homfly.AQFieldSanity

end
