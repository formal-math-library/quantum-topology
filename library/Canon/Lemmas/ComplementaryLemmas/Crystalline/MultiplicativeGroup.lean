/-
The first crystalline class of the coordinate of the multiplicative group.
-/
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Affine
import Canon.Lemmas.ComplementaryLemmas.Crystalline.DifferentialLogarithm
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finsupp.Pointwise

/-!
# The first crystalline cohomology of the multiplicative group

The coordinate `t` of the multiplicative group `Spec k[t, 1/t]` over a perfect field of
characteristic `p` has a nonzero first crystalline class, with the de Rham value `dt / t`, and the
Frobenius multiplies it by `p`.

## Main results

All names are in `ComplementaryLemmas.Crystalline`.

* `coordinateClass_ne_zero`, `frobeniusOne_coordinateClass`.
-/

universe u

open AlgebraicGeometry AbelianScheme KaehlerDifferential LaurentPolynomial

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham

section Derivation

variable {k : Type*} [CommRing k]

/-- Multiplication of the coefficients of a Laurent polynomial by their exponents. -/
def mulExponent : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] where
  toFun f := .ofCoeff ((fun n : ℤ => (n : k)) • f.coeff)
  map_add' f g := by ext n; exact mul_add _ _ _
  map_smul' a f := by ext n; exact mul_left_comm _ _ _

theorem coeff_mulExponent (f : k[T;T⁻¹]) (n : ℤ) : (mulExponent f).coeff n = n * f.coeff n := rfl

theorem mulExponent_C_mul_T (a : k) (n : ℤ) : mulExponent (C a * T n) = n • (C a * T n) := by
  ext m
  rw [coeff_mulExponent, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h, zsmul_eq_mul]
  · rw [mul_zero, smul_zero]

variable (k) in
/-- The derivation `t d/dt` of the Laurent polynomials. -/
def logDerivation : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  .mk' mulExponent fun a b => by
    induction a using LaurentPolynomial.induction_on' with
    | add a a' h h' => rw [add_mul, map_add, h, h', map_add, smul_add, add_smul]; abel
    | C_mul_T m x =>
      induction b using LaurentPolynomial.induction_on' with
      | add b b' h h' => rw [mul_add, map_add, h, h', map_add, smul_add, add_smul]; abel
      | C_mul_T n y =>
        have h : (C x * T m * (C y * T n) : k[T;T⁻¹]) = C (x * y) * T (m + n) := by
          rw [map_mul, T_add]; ring
        rw [h, mulExponent_C_mul_T, mulExponent_C_mul_T, mulExponent_C_mul_T, ← h, smul_eq_mul,
          smul_eq_mul, mul_smul_comm, mul_smul_comm, mul_comm (C y * T n), ← add_smul, add_comm n]

/-- The constant term of `t df/dt` is zero. -/
theorem coeff_zero_logDerivation (f : k[T;T⁻¹]) : (logDerivation k f).coeff 0 = 0 :=
  (coeff_mulExponent f 0).trans (by rw [Int.cast_zero, zero_mul])

end Derivation

attribute [local instance] sectionsAlgebra

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

omit [CharP k p] [PerfectRing k p] in
/-- The coordinate of the multiplicative group. -/
def coordinate : Γ((affine k k[T;T⁻¹]).left, ⊤)ˣ :=
  Units.map (affineFunctions k k[T;T⁻¹]).toMonoidHom
    ⟨T 1, T (-1), by rw [← T_add]; rfl, by rw [← T_add]; rfl⟩

/-- **The first crystalline class of the coordinate of the multiplicative group**. -/
def coordinateClass : CohomologyOne p (affine k k[T;T⁻¹]) := logClass (.ofMul (coordinate k))

/-- The Frobenius multiplies the class of the coordinate by `p`. -/
theorem frobeniusOne_coordinateClass :
    frobeniusOne p _ (coordinateClass p k) = p • coordinateClass p k :=
  frobeniusOne_logClass _

/-- The class of the coordinate is not zero. -/
theorem coordinateClass_ne_zero : coordinateClass p k ≠ 0 := by
  refine (isDeRhamValue_logCocycle (coordinate k)).mk_ne_zero (a := T (-1)) (b := T 1) ?_
    (logDerivation k) fun g hg => ?_
  · exact congrArg₂ (fun a b : Γ((affine k k[T;T⁻¹]).left, ⊤) => a • D k _ b)
      (restrictSections_self _ le_rfl _) (restrictSections_self _ le_rfl _)
  · have h : logDerivation k (T 1) = T 1 := by
      have h1 := mulExponent_C_mul_T (1 : k) 1
      rwa [map_one, one_mul, one_smul] at h1
    have h2 := coeff_zero_logDerivation g
    rw [hg, h, ← T_add] at h2
    exact one_ne_zero ((Finsupp.single_eq_same (M := k) (a := (0 : ℤ))).symm.trans h2)

end ComplementaryLemmas.Crystalline
