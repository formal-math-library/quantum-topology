/-
Examples and non-examples of Frobenius algebras and of separable algebras.
-/
import Canon.Lemmas.Frobenius.TensorSquare
import Canon.Frobenius.Separable
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Examples and non-examples of Frobenius and separable algebras

* Matrix algebras with the trace are separable symmetric Frobenius algebras; with a twisted trace
  they are Frobenius algebras that need not be symmetric.
* On `k × k` with the functional `fst`, the element `1 ⊗ 1` is normalised but not central.
* The dual numbers are a symmetric Frobenius algebra that is not separable.
* A quotient algebra is separable; `ZMod n` over `ℤ` is separable but not projective.

The computations are in `Canon.Lemmas.Frobenius.TensorSquare`.
-/

open scoped TensorProduct

namespace Frobenius

/-!
## Matrix algebras are separable symmetric Frobenius algebras

For a commutative ring `k` and a finite index type `n`, the algebra `Matrix n n k` with the
trace as functional and the element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is a symmetric Frobenius algebra; the
element `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` (for any fixed index `a`) is a separability idempotent.
-/

namespace MatrixWitness

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is central. -/
theorem copairing_isCentralElement : IsCentralElement (copairing k n) :=
  copairing_central

/-- The element `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is bicentral. -/
theorem copairing_isBicentralElement : IsBicentralElement (copairing k n) :=
  copairing_bicentral

/-- The matrix algebra with the trace and `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is a Frobenius algebra. -/
theorem isFrobeniusTriple_trace_copairing :
    IsFrobeniusTriple (Matrix.traceLinearMap n k k) (copairing k n) where
  central := copairing_isCentralElement
  counit_rTensor := lid_rTensor_trace_copairing
  counit_lTensor := rid_lTensor_trace_copairing

/-- The matrix algebra with the trace and `∑ᵢⱼ Eᵢⱼ ⊗ Eⱼᵢ` is a symmetric Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_trace_copairing :
    IsSymmetricFrobeniusTriple (Matrix.traceLinearMap n k k) (copairing k n) where
  frobenius := isFrobeniusTriple_trace_copairing
  symmetric := fun x y => Matrix.trace_mul_comm x y

/-- The element `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` is central. -/
theorem sepElement_isCentralElement (a : n) : IsCentralElement (sepElement k n a) :=
  sepElement_central a

/-- Matrix algebras over a commutative ring are separable. -/
theorem isSeparableAlgebra_matrix : IsSeparableAlgebra k (Matrix n n k) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨a⟩⟩
  · exact ⟨0, fun w => by simp, Subsingleton.elim _ _⟩
  · exact ⟨sepElement k n a, sepElement_isCentralElement a, mul'_sepElement a⟩

/-- Matrix algebras over a commutative ring are fully dualizable. -/
theorem isFullyDualizable_matrix : IsFullyDualizable k (Matrix n n k) where
  separable := isSeparableAlgebra_matrix
  projective := inferInstance
  finite := inferInstance

end MatrixWitness

/-!
## A Frobenius algebra that is not symmetric

For an invertible matrix `d`, the functional `x ↦ tr (d * x)` on `Matrix n n k` together with the
element `∑ᵢⱼ (Eᵢⱼ * d⁻¹) ⊗ Eⱼᵢ` is a Frobenius algebra.  For the `2 × 2` matrix
`d = !![1, 1; 0, 1]` over a nontrivial ring the functional is not trace-like, so this Frobenius
algebra is not symmetric.
-/

namespace MatrixWitness

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The element `∑ᵢⱼ (Eᵢⱼ * c) ⊗ Eⱼᵢ` is central, for every matrix `c`. -/
theorem twistedCopairing_isCentralElement (c : Matrix n n k) :
    IsCentralElement (twistedCopairing c) :=
  twistedCopairing_central c

/-- For an invertible matrix `d`, the triple `(Matrix n n k, tr (d * ·), ∑ᵢⱼ (Eᵢⱼ * d⁻¹) ⊗ Eⱼᵢ)`
is a Frobenius algebra. -/
theorem isFrobeniusTriple_twisted (d : (Matrix n n k)ˣ) :
    IsFrobeniusTriple (twistedTrace (d : Matrix n n k))
      (twistedCopairing ((d⁻¹ : (Matrix n n k)ˣ) : Matrix n n k)) where
  central := twistedCopairing_isCentralElement _
  counit_rTensor := lid_rTensor_twistedTrace_twistedCopairing d
  counit_lTensor := rid_lTensor_twistedTrace_twistedCopairing d

/-- A Frobenius algebra that is not symmetric: `2 × 2` matrices over a nontrivial ring with
the functional `x ↦ tr (!![1, 1; 0, 1] * x)`. -/
theorem isFrobeniusTriple_shear :
    IsFrobeniusTriple
      (twistedTrace ((shear k : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k))
      (twistedCopairing (((shear k)⁻¹ : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k)) :=
  isFrobeniusTriple_twisted (shear k)

/-- The Frobenius algebra of `isFrobeniusTriple_shear` is not symmetric over a nontrivial ring. -/
theorem not_isSymmetricFrobeniusTriple_shear [Nontrivial k] :
    ¬ IsSymmetricFrobeniusTriple
      (twistedTrace ((shear k : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k))
      (twistedCopairing (((shear k)⁻¹ : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k)) :=
  fun h => twistedTrace_shear_not_symmetric h.symmetric

end MatrixWitness

/-!
## A normalised element that is not central

On the product algebra `k × k` take the functional `ε = fst` and the element `e = 1 ⊗ 1`.
Both normalisations `∑ ε(xᵢ) yᵢ = 1 = ∑ xᵢ ε(yᵢ)` hold, but `e` is not `A`-central when `k` is
nontrivial: `(1, 0) ⊗ 1 ≠ 1 ⊗ (1, 0)`. So `(k × k, fst, 1 ⊗ 1)` is not a Frobenius algebra, and
centrality is not a consequence of the normalisation.
-/

namespace ProdWitness

variable (k : Type*) [CommRing k]

/-- The element `1 ⊗ 1` of `(k × k) ⊗ (k × k)` is not central when `k` is nontrivial. -/
theorem not_isCentralElement_one_tmul_one [Nontrivial k] :
    ¬ IsCentralElement ((1 : k × k) ⊗ₜ[k] (1 : k × k)) :=
  one_tmul_one_not_central k

/-- `(k × k, fst, 1 ⊗ 1)` is not a Frobenius algebra when `k` is nontrivial, although both
normalisations hold. -/
theorem not_isFrobeniusTriple_fst_one_tmul_one [Nontrivial k] :
    ¬ IsFrobeniusTriple (LinearMap.fst k k k) ((1 : k × k) ⊗ₜ[k] (1 : k × k)) :=
  fun h => not_isCentralElement_one_tmul_one k h.central

end ProdWitness

/-!
## The dual numbers are Frobenius but not separable

The algebra of dual numbers `k[ε] = k ⊕ k ε`, `ε² = 0`, with the functional `a + b ε ↦ b` and the
element `1 ⊗ ε + ε ⊗ 1`, is a symmetric Frobenius algebra.  It is free of rank two as a
`k`-module.  Over a nontrivial ring it is not separable: for a central element `∑ xᵢ ⊗ yᵢ`
the product `∑ xᵢ yᵢ` has constant coefficient `0`.
-/

/-- A criterion against separability: if a `k`-algebra `A` over a nontrivial ring has an
algebra map `π : A → k`, a functional `l` and an element `t` with `π t = 0` and
`l (t * x) = π x` for all `x`, then `A` is not separable. -/
theorem not_isSeparableAlgebra_of_augmentation {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Nontrivial k] (π : A →ₐ[k] k) (l : A →ₗ[k] k)
    (t : A) (h : ∀ x, l (t * x) = π x) (ht : π t = 0) : ¬ IsSeparableAlgebra k A := by
  rintro ⟨u, hu, h1⟩
  exact mul'_ne_one_of_augmentation π l t h ht (hu t) h1

namespace DualNumberWitness

variable {k : Type*} [CommRing k]

/-- The element `1 ⊗ ε + ε ⊗ 1` is central. -/
theorem copairing_isCentralElement : IsCentralElement (copairing k) :=
  copairing_central

/-- `(k[ε], a + b ε ↦ b, 1 ⊗ ε + ε ⊗ 1)` is a Frobenius algebra. -/
theorem isFrobeniusTriple_coeffEps_copairing : IsFrobeniusTriple (coeffEps k) (copairing k) where
  central := copairing_isCentralElement
  counit_rTensor := lid_rTensor_coeffEps_copairing
  counit_lTensor := rid_lTensor_coeffEps_copairing

/-- `(k[ε], a + b ε ↦ b, 1 ⊗ ε + ε ⊗ 1)` is a symmetric Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_coeffEps_copairing :
    IsSymmetricFrobeniusTriple (coeffEps k) (copairing k) where
  frobenius := isFrobeniusTriple_coeffEps_copairing
  symmetric := fun x y => by rw [mul_comm]

/-- The dual numbers over a nontrivial ring are not a separable algebra. -/
theorem not_isSeparableAlgebra_dualNumber [Nontrivial k] :
    ¬ IsSeparableAlgebra k (DualNumber k) := by
  rintro ⟨u, hu, h1⟩
  exact mul'_ne_one_of_eps_central (hu DualNumber.eps) h1

/-- The dual numbers over a nontrivial ring are not fully dualizable, although they are
finitely generated and projective. -/
theorem not_isFullyDualizable_dualNumber [Nontrivial k] :
    ¬ IsFullyDualizable k (DualNumber k) :=
  fun h => not_isSeparableAlgebra_dualNumber h.separable

end DualNumberWitness

/-!
## Separable algebras that are not projective

A `k`-algebra `A` whose structure map `k → A` is surjective is separable, with separability
element `1 ⊗ 1`.  In particular `ZMod n` is a separable `ℤ`-algebra.  For `n ≥ 2` it is finitely
generated but not projective as a `ℤ`-module, hence not fully dualizable: projectivity is not
a consequence of separability.
-/

namespace QuotientWitness

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- If `k → A` is surjective then `1 ⊗ 1` is a central element of `A ⊗[k] A`. -/
theorem isCentralElement_one_tmul_one (h : Function.Surjective (algebraMap k A)) :
    IsCentralElement ((1 : A) ⊗ₜ[k] (1 : A)) :=
  one_tmul_one_central h

/-- A `k`-algebra whose structure map is surjective is separable. -/
theorem isSeparableAlgebra_of_surjective (h : Function.Surjective (algebraMap k A)) :
    IsSeparableAlgebra k A :=
  ⟨(1 : A) ⊗ₜ[k] (1 : A), isCentralElement_one_tmul_one h, mul'_one_tmul_one k A⟩

/-- A commutative ring is a separable algebra over itself. -/
theorem isSeparableAlgebra_self (k : Type*) [CommRing k] : IsSeparableAlgebra k k :=
  isSeparableAlgebra_of_surjective Function.surjective_id

/-- A commutative ring is a fully dualizable algebra over itself. -/
theorem isFullyDualizable_self (k : Type*) [CommRing k] : IsFullyDualizable k k where
  separable := isSeparableAlgebra_self k
  projective := inferInstance
  finite := inferInstance

/-- `ZMod n` is a separable `ℤ`-algebra. -/
theorem isSeparableAlgebra_int_zmod (n : ℕ) : IsSeparableAlgebra ℤ (ZMod n) :=
  isSeparableAlgebra_of_surjective (algebraMap_int_zmod_surjective n)

/-- `ZMod n` is a finitely generated `ℤ`-module. -/
theorem finite_int_zmod (n : ℕ) : Module.Finite ℤ (ZMod n) :=
  finite_of_surjective (algebraMap_int_zmod_surjective n)

/-- For `n ≥ 2`, the separable `ℤ`-algebra `ZMod n` is not fully dualizable: it is not a
projective `ℤ`-module. -/
theorem not_isFullyDualizable_int_zmod {n : ℕ} (hn : 1 < n) : ¬ IsFullyDualizable ℤ (ZMod n) :=
  fun h => not_projective_int_zmod hn h.projective

end QuotientWitness

end Frobenius
