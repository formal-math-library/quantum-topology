import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.HomForm
import Mathlib.RingTheory.Trace.Basic

/-!
# The trace over Laurent polynomials in a unit

A unit `u` of an algebra `A` makes `A` an algebra over `k[T;T⁻¹]`, `T` going to `u`. The trace is
then an element of the dual module of multiplication by `u`; for `u⁻¹` in place of `u` it is
composed with the inversion of the variable.

## Main statements

* `ClassicalLanglands.DetCohomology.Trace.laurentTrace_inv`.
-/

open Polynomial
open scoped LaurentPolynomial

universe u

namespace ClassicalLanglands.DetCohomology.Trace

open ClassicalLanglands.DetCohomology.Lattice

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

variable (k) in
/-- Multiplication by a unit. -/
def mulUnit (u : Aˣ) : A ≃ₗ[k] A :=
  DistribMulAction.toLinearEquiv k A u

/-- Multiplication by a unit, evaluated. -/
theorem mulUnit_apply (u : Aˣ) (a : A) : mulUnit k u a = u * a :=
  rfl

/-- The inverse is multiplication by the inverse. -/
theorem mulUnit_symm (u : Aˣ) : (mulUnit k u).symm = mulUnit k u⁻¹ :=
  LinearEquiv.ext fun _ => rfl

/-- The powers are multiplication by the powers. -/
theorem mulUnit_zpow (u : Aˣ) (z : ℤ) (a : A) : (mulUnit k u ^ z) a = ↑(u ^ z) * a := by
  have : mulUnit k u ^ z = DistribMulAction.toModuleAut k A (u ^ z) :=
    ((DistribMulAction.toModuleAut k A : Aˣ →* A ≃ₗ[k] A).map_zpow u z).symm
  rw [this]
  rfl

/-- An element of the dual module is linear over Laurent polynomials in the unit. -/
theorem laurentDual_eval₂_mul {u : Aˣ} (ψ : laurentDual (mulUnit k u)) (q : k[T;T⁻¹]) (a : A) :
    ψ.1 (LaurentPolynomial.eval₂ (algebraMap k A) u q * a) = q * ψ.1 a := by
  induction q using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, add_mul]
  | C_mul_T n c =>
    rw [LaurentPolynomial.eval₂_C_mul_T, mul_assoc, ← mulUnit_zpow (k := k), ← Algebra.smul_def,
      map_smul, laurentDual_zpow, Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, mul_assoc]

/-- The trace of `A` over the Laurent polynomials in a unit. -/
noncomputable def laurentTrace (u : Aˣ) : laurentDual (mulUnit k u) :=
  let := (LaurentPolynomial.eval₂ (algebraMap k A) u).toAlgebra
  ⟨{ toFun := fun a => Algebra.trace k[T;T⁻¹] A a
     map_add' := fun a b => map_add _ a b
     map_smul' := fun c a => by
       rw [show c • a = LaurentPolynomial.C c • a by
         rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
           LaurentPolynomial.eval₂_C],
         map_smul, RingHom.id_apply, Algebra.smul_def c, ← LaurentPolynomial.C_eq_algebraMap,
         smul_eq_mul] },
    fun a => by
      show Algebra.trace k[T;T⁻¹] A (mulUnit k u a) = _ * Algebra.trace k[T;T⁻¹] A a
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        LaurentPolynomial.eval₂_T, zpow_one]
      rfl⟩

/-- The trace for the inverse unit is the trace composed with the inversion. -/
theorem laurentTrace_inv (u : Aˣ) (a : A) :
    (laurentTrace (k := k) u⁻¹).1 a = LaurentPolynomial.invert ((laurentTrace u).1 a) := by
  have h : (LaurentPolynomial.eval₂ (algebraMap k A) u).comp
      (LaurentPolynomial.invert (R := k)).toRingEquiv.toRingHom =
        LaurentPolynomial.eval₂ (algebraMap k A) u⁻¹ := by
    refine RingHom.ext fun q => ?_
    induction q using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | C_mul_T n c =>
      show LaurentPolynomial.eval₂ _ u (LaurentPolynomial.invert _) = _
      simp
  exact @Algebra.trace_eq_of_equiv_equiv k[T;T⁻¹] A k[T;T⁻¹] A _ _ _ _
    (LaurentPolynomial.eval₂ (algebraMap k A) u⁻¹).toAlgebra
    (LaurentPolynomial.eval₂ (algebraMap k A) u).toAlgebra
    LaurentPolynomial.invert.toRingEquiv (RingEquiv.refl A) h a

end ClassicalLanglands.DetCohomology.Trace
