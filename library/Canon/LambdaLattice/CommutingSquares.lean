import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Module
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Bilinear

/-!
# λ-lattices of commuting squares

A λ-lattice of commuting squares is a triangular array of finite-dimensional C*-algebras `A i j`
(`i ≤ j`) with a horizontal conditional expectation `A i (j + 1) → A i j` and a vertical one
`A i j → A (i + 1) j` on each of them and a sequence of Jones projections, subject to the
commuting square, Temperley-Lieb and Markov conditions. No trace is part of the structure: the
higher relative commutants of every inclusion of factors of type II₁ of finite index form such a
lattice, and the lattice carries a trace preserved by all the expectations exactly when the
inclusion is extremal. Here the array is kept inside its union `𝔄`, a complex star-algebra.

## Main definitions

* `CommutingSquareLattice 𝔄`: a λ-lattice of commuting squares whose union is the star-algebra
  `𝔄`.
* `CommutingSquareLattice.IsStandard`: the standard condition, `A i j` commutes with `A k l` for
  `i ≤ j ≤ k ≤ l`.
* `CommutingSquareLattice.Isomorphic`: isomorphism of λ-lattices of commuting squares.
-/

open Module

/-- A λ-lattice of commuting squares, inside its union `𝔄`; no trace is asked for.

The algebras are star-subalgebras `alg i j` of `𝔄`, of finite dimension, increasing in `j` and
decreasing in `i`, the scalars (which are not zero) for `i = j`, and every element of `𝔄` lies
in some `alg 0 n`. The horizontal expectation `condR i j` maps `alg i (j + 1)` to `alg i j`, the
vertical one `condL i j` maps `alg i j` to `alg (i + 1) j`. Each is a faithful conditional
expectation: it is linear, fixes the smaller algebra, is a map of bimodules over it, takes every
`star x * x` to some `star y * y`, and takes `star x * x` to zero only for `x = 0`. In
particular `star x * x = 0` only for `x = 0`, so each `alg i j` is a finite-dimensional
C*-algebra. The commuting square condition is the law `condL_condR`. The elements
`e 1, e 2, …` are the Jones projections and `modulus` is the number `d > 0` with `λ = d⁻²`.

No norm is kept, the C*-norm being unique, and normality is automatic in finite dimension. For
`j ≤ i` the expectations are the identity of `ℂ`, and the index `0` is outside the range of the
Jones projections.

See more: chen-standard-lambda-lattices p.8
See more: chen-standard-lambda-lattices p.9
Convention: (b1) is asked for `i ≤ j` and the middle term of (c1) for `i < j`: as we read and formalise the conditions, `i = j + 1` in (b1) is compatible with (c2) only if `d = 1`, and `i = j` in (c1) gives `alg j (j + 1) = ℂ`. `alg i j = ℂ` for `j ≤ i`; `e 0 = 0`; `condR i j` is the source's `E^r_{i,j+1}` and `condL i j` its `E^l_{i,j}`. -/
structure CommutingSquareLattice (𝔄 : Type*) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] where
  /-- The algebra `A i j`. -/
  alg : ℕ → ℕ → StarSubalgebra ℂ 𝔄
  /-- The horizontal conditional expectation of `A i (j + 1)` onto `A i j`. -/
  condR : ∀ i j, alg i (j + 1) →ₗ[ℂ] alg i j
  /-- The vertical conditional expectation of `A i j` onto `A (i + 1) j`. -/
  condL : ∀ i j, alg i j →ₗ[ℂ] alg (i + 1) j
  /-- The Jones projections. -/
  e : ℕ → 𝔄
  /-- The modulus `d`. -/
  modulus : ℝ
  /-- `A i j` is the scalars when `j ≤ i`; in particular `A i i = ℂ`. -/
  alg_eq_bot : ∀ i j, j ≤ i → alg i j = ⊥
  /-- `A i j ⊆ A k l` for `k ≤ i` and `j ≤ l`. -/
  alg_mono : ∀ i j k l, k ≤ i → j ≤ l → alg i j ≤ alg k l
  /-- The scalars are not zero. -/
  nontrivial : Nontrivial 𝔄
  /-- Each `A i j` has finite dimension. -/
  alg_finite : ∀ i j, FiniteDimensional ℂ (alg i j)
  /-- The ambient algebra is the union of the `A 0 n`. -/
  exists_mem_alg : ∀ x : 𝔄, ∃ n, x ∈ alg 0 n
  /-- The horizontal expectation fixes `A i j`. -/
  condR_of_mem : ∀ i j (x : alg i (j + 1)), (x : 𝔄) ∈ alg i j → (condR i j x : 𝔄) = x
  /-- The horizontal expectation is a map of bimodules over `A i j`. -/
  condR_mul_mul : ∀ i j (a b : alg i j) (x y : alg i (j + 1)), (y : 𝔄) = a * x * b →
    (condR i j y : 𝔄) = a * condR i j x * b
  /-- The horizontal expectation is positive. -/
  condR_nonneg : ∀ i j (x : alg i (j + 1)), ∃ y : alg i j, condR i j (star x * x) = star y * y
  /-- The horizontal expectation is faithful. -/
  condR_faithful : ∀ i j (x : alg i (j + 1)), condR i j (star x * x) = 0 → x = 0
  /-- The vertical expectation fixes `A (i + 1) j`. -/
  condL_of_mem : ∀ i j (x : alg i j), (x : 𝔄) ∈ alg (i + 1) j → (condL i j x : 𝔄) = x
  /-- The vertical expectation is a map of bimodules over `A (i + 1) j`. -/
  condL_mul_mul : ∀ i j (a b : alg (i + 1) j) (x y : alg i j), (y : 𝔄) = a * x * b →
    (condL i j y : 𝔄) = a * condL i j x * b
  /-- The vertical expectation is positive. -/
  condL_nonneg : ∀ i j (x : alg i j), ∃ y : alg (i + 1) j, condL i j (star x * x) = star y * y
  /-- The vertical expectation is faithful. -/
  condL_faithful : ∀ i j (x : alg i j), condL i j (star x * x) = 0 → x = 0
  /-- The commuting square relations. -/
  condL_condR : ∀ i j, i + 1 ≤ j → ∀ x : alg i (j + 1),
    condL i j (condR i j x) = condR (i + 1) j (condL i (j + 1) x)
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
  /-- `e (j + 1)` implements the horizontal expectation of `A i (j + 1)` onto `A i j`. -/
  e_mul_mul_e : ∀ i j, i ≤ j → ∀ x : alg i (j + 1),
    e (j + 1) * x * e (j + 1) = condR i j x * e (j + 1)
  /-- `e i` implements the vertical expectation of `A i j` onto `A (i + 1) j`. -/
  e_mul_mul_e' : ∀ i j, 1 ≤ i → i + 1 ≤ j → ∀ x : alg i j, e i * x * e i = condL i j x * e i
  /-- Markov condition on dimensions: `dim A i j = dim A (i + 1) (j + 1)`. -/
  finrank_alg_succ : ∀ i j, i ≤ j → finrank ℂ (alg i j) = finrank ℂ (alg (i + 1) (j + 1))
  /-- Markov condition on dimensions: `dim (A i (j + 1) * e j) = dim A i j`. -/
  finrank_alg_mul_e : ∀ i j, i + 1 ≤ j →
    finrank ℂ ((alg i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (e j)))
      = finrank ℂ (alg i j)
  /-- Markov condition: the horizontal expectation of `e j` in `A i j` is `d⁻²`. -/
  condR_e : ∀ i j, i + 1 ≤ j → ∀ x : alg i (j + 1), (x : 𝔄) = e j →
    (condR i j x : 𝔄) = ((modulus : ℂ)⁻¹ ^ 2) • 1
  /-- Markov condition: the vertical expectation of `e (i + 1)` in `A (i + 1) j` is `d⁻²`. -/
  condL_e : ∀ i j, i + 2 ≤ j → ∀ x : alg i j, (x : 𝔄) = e (i + 1) →
    (condL i j x : 𝔄) = ((modulus : ℂ)⁻¹ ^ 2) • 1

namespace CommutingSquareLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- The standard condition on a λ-lattice of commuting squares: every element of `A i j`
commutes with every element of `A k l` as soon as `i ≤ j ≤ k ≤ l`.

See more: chen-standard-lambda-lattices p.9 -/
def IsStandard (L : CommutingSquareLattice 𝔄) : Prop :=
  ∀ i j k l, j ≤ k → i ≤ j → k ≤ l → ∀ x ∈ L.alg i j, ∀ y ∈ L.alg k l, x * y = y * x

/-- Two λ-lattices of commuting squares are isomorphic when some star-algebra isomorphism
between their unions carries each algebra `A i j` of the first onto the algebra with the same
indices of the second, each Jones projection to the Jones projection with the same index, and
each horizontal or vertical expectation of the first to the one with the same indices of the
second.

See more: chen-standard-lambda-lattices p.1 -/
def Isomorphic (L : CommutingSquareLattice 𝔄) (L' : CommutingSquareLattice 𝔅) : Prop :=
  ∃ φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅, (∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) ∧
    (∀ j, φ (L.e j) = L'.e j) ∧
    (∀ i j (x : L.alg i (j + 1)) (y : L'.alg i (j + 1)), φ x = y →
      φ (L.condR i j x) = L'.condR i j y) ∧
    ∀ i j (x : L.alg i j) (y : L'.alg i j), φ x = y → φ (L.condL i j x) = L'.condL i j y

end CommutingSquareLattice
