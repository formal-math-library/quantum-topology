import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Module
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Tracial λ-lattices

A tracial λ-lattice, which is what Popa calls a λ-lattice, is the abstract form of the lattice of higher relative commutants of a subfactor of
finite index: a triangular array of finite-dimensional C*-algebras `A i j` (`i ≤ j`), a trace on
their union, and a sequence of Jones projections, subject to the commuting square, Temperley-Lieb
and Markov conditions. Here the array is kept inside its union `𝔄`, a complex star-algebra.
Lattices whose conditional expectations are arbitrary faithful ones, with no trace, are another
notion and have a structure of their own, `CommutingSquareLattice`; the tests characterise the
tracial λ-lattices among them.

## Main definitions

* `LambdaLattice 𝔄`: a tracial λ-lattice whose union is the star-algebra `𝔄`.
* `LambdaLattice.IsStandard`: the standard condition, `A i j` commutes with `A k l` for
  `i ≤ j ≤ k ≤ l`.
* `LambdaLattice.Isomorphic`: isomorphism of λ-lattices.
-/

open Module

/-- A *tracial λ-lattice* of commuting squares, inside its union `𝔄`: the union carries a
faithful tracial state and all the conditional expectations are those that preserve it.

The algebras are star-subalgebras `alg i j` of `𝔄`, of finite dimension, increasing in `j` and
decreasing in `i`, and every element of `𝔄` lies in some `alg 0 n`. The functional `tr` is a
normalised trace which is strictly positive on `star x * x` for `x ≠ 0`; so each `alg i j` is a
finite-dimensional complex star-algebra with a faithful positive trace. The map `cond i j` is the
conditional expectation of `𝔄` onto `alg i j` that preserves `tr`; the two laws `cond_mem` and
`tr_cond_mul` determine it, and its restrictions are the horizontal and vertical expectations
`alg i j → alg i (j - 1)` and `alg i j → alg (i + 1) j` of the source. The commuting square
condition is the law `cond_cond`: the expectation onto `alg i j` carries `alg k l` into
`alg k j`. The elements `e 1, e 2, …` are the Jones projections and `modulus` is the number
`d > 0` with `λ = d⁻²`; the algebras and the trace determine `d`, and the Jones projections up
to an automorphism.

See more: chen-standard-lambda-lattices p.9
See more: chen-standard-lambda-lattices p.8
Convention: the source's tracial λ-lattice (traceless: `CommutingSquareLattice`); `alg i j = ℂ` for j ≤ i, `e 0 = 0` (outside its range); `tr 1 = 1`; no norm kept (C*-norm unique); (a) as cond i j ∘ cond k l = cond k j (Popa); (b1) for i ≤ j (i = j+1 contradicts (c2) unless d = 1); (c1)'s middle term for i < j. -/
structure LambdaLattice (𝔄 : Type*) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] where
  /-- The algebra `A i j`. -/
  alg : ℕ → ℕ → StarSubalgebra ℂ 𝔄
  /-- The trace on the union. -/
  tr : 𝔄 →ₗ[ℂ] ℂ
  /-- The conditional expectation onto `alg i j` that preserves the trace. -/
  cond : ℕ → ℕ → 𝔄 →ₗ[ℂ] 𝔄
  /-- The Jones projections. -/
  e : ℕ → 𝔄
  /-- The modulus `d`. -/
  modulus : ℝ
  /-- `A i j` is the scalars when `j ≤ i`; in particular `A i i = ℂ`. -/
  alg_eq_bot : ∀ i j, j ≤ i → alg i j = ⊥
  /-- `A i j ⊆ A k l` for `k ≤ i` and `j ≤ l`. -/
  alg_mono : ∀ i j k l, k ≤ i → j ≤ l → alg i j ≤ alg k l
  /-- Each `A i j` has finite dimension. -/
  alg_finite : ∀ i j, FiniteDimensional ℂ (alg i j)
  /-- The ambient algebra is the union of the `A 0 n`. -/
  exists_mem_alg : ∀ x : 𝔄, ∃ n, x ∈ alg 0 n
  /-- The trace is normalised. -/
  tr_one : tr 1 = 1
  /-- The trace property. -/
  tr_mul_comm : ∀ x y, tr (x * y) = tr (y * x)
  /-- The trace is positive and faithful. -/
  tr_star_mul_self_pos : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r
  /-- The conditional expectation takes its values in `A i j`. -/
  cond_mem : ∀ i j x, cond i j x ∈ alg i j
  /-- The conditional expectation preserves the trace against `A i j`. -/
  tr_cond_mul : ∀ i j x, ∀ y ∈ alg i j, tr (cond i j x * y) = tr (x * y)
  /-- The commuting square relations. -/
  cond_cond : ∀ i j k l, i ≤ k → k ≤ j → j ≤ l → ∀ x, cond i j (cond k l x) = cond k j x
  /-- There is no Jones projection of index `0`. -/
  e_zero : e 0 = 0
  /-- `e j` lies in `A (j - 1) (j + 1)`. -/
  e_mem : ∀ j, 1 ≤ j → e j ∈ alg (j - 1) (j + 1)
  /-- Each `e j` is a self-adjoint idempotent. -/
  e_isStarProjection : ∀ j, 1 ≤ j → IsStarProjection (e j)
  /-- Jones projections whose indices differ by at least two commute. -/
  e_mul_comm : ∀ i j, 1 ≤ i → i + 2 ≤ j → e i * e j = e j * e i
  /-- The modulus is positive. -/
  modulus_pos : 0 < modulus
  /-- `e j e (j + 1) e j = d⁻² e j`. -/
  e_mul_e_succ_mul_e : ∀ j, 1 ≤ j →
    e j * e (j + 1) * e j = ((modulus : ℂ)⁻¹ ^ 2) • e j
  /-- `e (j + 1) e j e (j + 1) = d⁻² e (j + 1)`. -/
  e_succ_mul_e_mul_e_succ : ∀ j, 1 ≤ j →
    e (j + 1) * e j * e (j + 1) = ((modulus : ℂ)⁻¹ ^ 2) • e (j + 1)
  /-- `e j` implements the conditional expectation of `A i j` onto `A i (j - 1)`. -/
  e_mul_mul_e : ∀ i j, i + 1 ≤ j → ∀ x ∈ alg i j, e j * x * e j = cond i (j - 1) x * e j
  /-- `e i` implements the conditional expectation of `A i j` onto `A (i + 1) j`. -/
  e_mul_mul_e' : ∀ i j, 1 ≤ i → i + 1 ≤ j → ∀ x ∈ alg i j,
    e i * x * e i = cond (i + 1) j x * e i
  /-- Markov condition on dimensions: `dim A i j = dim A (i + 1) (j + 1)`. -/
  finrank_alg_succ : ∀ i j, i ≤ j → finrank ℂ (alg i j) = finrank ℂ (alg (i + 1) (j + 1))
  /-- Markov condition on dimensions: `dim (A i (j + 1) * e j) = dim A i j`. -/
  finrank_alg_mul_e : ∀ i j, i + 1 ≤ j →
    finrank ℂ ((alg i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (e j)))
      = finrank ℂ (alg i j)
  /-- Markov condition: the expectation of `e j` in `A i j` is `d⁻²`. -/
  cond_e : ∀ i j, i + 1 ≤ j → cond i j (e j) = ((modulus : ℂ)⁻¹ ^ 2) • 1
  /-- Markov condition: the expectation of `e j` in `A j k` is `d⁻²`. -/
  cond_e' : ∀ j k, 1 ≤ j → j + 1 ≤ k → cond j k (e j) = ((modulus : ℂ)⁻¹ ^ 2) • 1

namespace LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- The standard condition on a tracial λ-lattice: every element of `A i j` commutes with every
element of `A k l` as soon as `i ≤ j ≤ k ≤ l`. It refers to the algebras alone.

See more: chen-standard-lambda-lattices p.9
Convention: stated for tracial λ-lattices; on λ-lattices without a trace it is `CommutingSquareLattice.IsStandard`, with the same meaning. -/
def IsStandard (L : LambdaLattice 𝔄) : Prop :=
  ∀ i j k l, j ≤ k → i ≤ j → k ≤ l → ∀ x ∈ L.alg i j, ∀ y ∈ L.alg k l, x * y = y * x

/-- Two λ-lattices are isomorphic when some star-algebra isomorphism between their unions
carries each algebra `A i j` of the first onto the algebra with the same indices of the second,
each Jones projection to the Jones projection with the same index, and the trace to the trace.
The condition on the trace follows from the other two. The condition on the Jones projections
can always be met, since the Jones projections of a λ-lattice are unique up to an automorphism
that preserves the algebras and the trace: two λ-lattices are isomorphic as soon as some
star-algebra isomorphism matches their algebras and their traces.

See more: chen-standard-lambda-lattices p.1 -/
def Isomorphic (L : LambdaLattice 𝔄) (L' : LambdaLattice 𝔅) : Prop :=
  ∃ φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅, (∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) ∧
    (∀ j, φ (L.e j) = L'.e j) ∧ ∀ x, L'.tr (φ x) = L.tr x

end LambdaLattice
