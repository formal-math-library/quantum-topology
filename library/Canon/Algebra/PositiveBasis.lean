/-
Positive bases of algebras: bases whose structure constants are nonnegative.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Positive bases

A basis of an algebra is *positive* when the product of any two of its members expands in the
basis with nonnegative coefficients.  Over an ordered ring of scalars such as `ℤ`, nonnegative
has its usual meaning.  Over the Laurent polynomial ring `ℤ[q, q⁻¹]`, which carries no order, it
means that every coefficient of the Laurent polynomial is nonnegative.

## Main definitions

* `LaurentPolynomial.nonneg R`: the subsemiring of `R[T;T⁻¹]` of Laurent polynomials all of whose
  coefficients are nonnegative; for `R = ℤ` this is `ℕ[q, q⁻¹]`.
* `Algebra.IsPositiveBasis R x`: the family `x` is a basis of the algebra over the ordered ring
  `R`, and its structure constants are nonnegative.
* `Algebra.IsLaurentPositiveBasis R x`: the family `x` is a basis of the algebra over
  `R[T;T⁻¹]`, and its structure constants are Laurent polynomials with nonnegative coefficients.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

/-- The Laurent polynomials with nonnegative coefficients, as a subsemiring of `R[T;T⁻¹]`:
those `f` with `0 ≤ f.coeff n` for every exponent `n`.  For `R = ℤ` these are the Laurent
polynomials in `q` with coefficients in `ℕ`, written `ℤ≥0[q^±1]` in the source.

See more: thurston-positive-basis-skein p.6 -/
def nonneg (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R] : Subsemiring R[T;T⁻¹] where
  carrier := {f | ∀ n : ℤ, 0 ≤ f.coeff n}
  mul_mem' := by
    classical
    intro f g hf hg n
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    dsimp only
    split_ifs
    · exact mul_nonneg (hf a) (hg b)
    · exact le_rfl
  one_mem' := by
    classical
    intro n
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  add_mem' := by
    intro f g hf hg n
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (hf n) (hg n)
  zero_mem' := by
    intro n
    simp

end LaurentPolynomial

namespace Algebra

variable (R : Type*) {A : Type*} {ι : Type*} [CommSemiring R] [PartialOrder R] [Semiring A]

/-- A family `x : ι → A` of elements of an algebra `A` over an ordered commutative ring `R` is
a *positive basis* when it is a basis of `A` as an `R`-module, that is linearly independent and
spanning, and for all indices `i`, `j` the product `x i * x j` is a finite `R`-linear
combination `∑ k, m k • x k` of members of the family with all coefficients `m k ≥ 0`.  Because
the family is a basis, these coefficients are the structure constants of the multiplication.

See more: thurston-positive-basis-skein p.1 -/
def IsPositiveBasis [Algebra R A] (x : ι → A) : Prop :=
  LinearIndependent R x ∧ Submodule.span R (Set.range x) = ⊤ ∧
    ∀ i j, ∃ m : ι →₀ R, (∀ k, 0 ≤ m k) ∧ x i * x j = m.sum fun k c => c • x k

/-- A family `x : ι → A` of elements of an algebra `A` over the Laurent polynomials
`R[q, q⁻¹]` is a *positive basis* when it is a basis of `A` as a module over `R[q, q⁻¹]`, that is
linearly independent and spanning, and for all indices `i`, `j` the product `x i * x j` is a
finite linear combination `∑ k, m k • x k` of members of the family whose coefficients `m k` are
Laurent polynomials with nonnegative coefficients.  Because the family is a basis, the `m k` are
the structure constants of the multiplication.

See more: thurston-positive-basis-skein p.6 -/
def IsLaurentPositiveBasis [IsOrderedRing R] [Algebra R[T;T⁻¹] A] (x : ι → A) : Prop :=
  LinearIndependent R[T;T⁻¹] x ∧ Submodule.span R[T;T⁻¹] (Set.range x) = ⊤ ∧
    ∀ i j, ∃ m : ι →₀ R[T;T⁻¹], (∀ k, m k ∈ LaurentPolynomial.nonneg R) ∧
      x i * x j = m.sum fun k c => c • x k

end Algebra
