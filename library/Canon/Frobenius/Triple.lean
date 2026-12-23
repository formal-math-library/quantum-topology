/-
Frobenius algebras in the form of triples `(A, ε, e)`.
-/
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Frobenius algebras as triples

Over a commutative ring `k`, a Frobenius algebra structure on a `k`-algebra `A` is presented here
by a linear functional `ε : A →ₗ[k] k` (the counit) together with an element
`e = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` (the copairing), as in Schommer-Pries, *The classification of
two-dimensional extended topological field theories*, §3.8.2.

## Main definitions

* `Frobenius.IsCentralElement e`: `∑ (w xᵢ) ⊗ yᵢ = ∑ xᵢ ⊗ (yᵢ w)` for all `w`.
* `Frobenius.IsBicentralElement e`: `∑ (w xᵢ z) ⊗ yᵢ = ∑ xᵢ ⊗ (z yᵢ w)` for all `w`, `z`.
* `Frobenius.IsInverseCopairing b e`: `e` is the copairing inverse to a non-degenerate bilinear
  form `b` on `A` with `b(x * y, z) = b(x, y * z)`: `e` is `A`-central and `b` and `e` satisfy
  the snake relations `(id ⊗ b) ∘ (e ⊗ id) = id = (b ⊗ id) ∘ (id ⊗ e)`.
* `Frobenius.IsFrobeniusTriple ε e`: `e` is `A`-central and `∑ ε(xᵢ) yᵢ = ∑ xᵢ ε(yᵢ) = 1`.
* `Frobenius.IsSymmetricFrobeniusTriple ε e`: moreover `ε (x * y) = ε (y * x)`.

The products of elements of `A ⊗[k] A` below are taken in the tensor product algebra, where
`(a ⊗ b) * (c ⊗ d) = (a * c) ⊗ (b * d)`.
-/

open scoped TensorProduct

namespace Frobenius

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- An element `e = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` is `A`-central when
`∑ (w * xᵢ) ⊗ yᵢ = ∑ xᵢ ⊗ (yᵢ * w)` for every `w : A`; in the tensor product algebra this
reads `(w ⊗ 1) * e = e * (1 ⊗ w)`.

See more: schommer-pries-thesis-2d-extended-tqft p.260 -/
def IsCentralElement (e : A ⊗[k] A) : Prop :=
  ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)

/-- An element `e = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` is `A`-bicentral when
`∑ (w * xᵢ * z) ⊗ yᵢ = ∑ xᵢ ⊗ (z * yᵢ * w)` for all `w z : A`; in the tensor product algebra
this reads `(w ⊗ 1) * e * (z ⊗ 1) = (1 ⊗ z) * e * (1 ⊗ w)`.

See more: schommer-pries-thesis-2d-extended-tqft p.262 -/
def IsBicentralElement (e : A ⊗[k] A) : Prop :=
  ∀ w z : A,
    (w ⊗ₜ[k] (1 : A)) * e * (z ⊗ₜ[k] (1 : A)) = ((1 : A) ⊗ₜ[k] z) * e * ((1 : A) ⊗ₜ[k] w)

/-- The snake relations between a bilinear form `b` on a `k`-module `M` and an element
`e = ∑ xᵢ ⊗ yᵢ` of `M ⊗[k] M`: for every `a : M`,
`∑ b(yᵢ, a) • xᵢ = a` and `∑ b(a, xᵢ) • yᵢ = a`,
that is `(id ⊗ b) ∘ (e ⊗ id) = id = (b ⊗ id) ∘ (id ⊗ e)`. -/
def SnakeRelations {M : Type*} [AddCommMonoid M] [Module k M]
    (b : M →ₗ[k] M →ₗ[k] k) (e : M ⊗[k] M) : Prop :=
  (∀ a : M, TensorProduct.rid k M ((b.flip a).lTensor M e) = a) ∧
    ∀ a : M, TensorProduct.lid k M ((b a).rTensor M e) = a

/-- `IsInverseCopairing b e` says that `e = ∑ xᵢ ⊗ yᵢ` in `A ⊗[k] A` is the copairing inverse to
the bilinear form `b` on the `k`-algebra `A`: the form `b` is non-degenerate and satisfies
`b(x * y, z) = b(x, y * z)`, the element `e` is `A`-central, and `b` and `e` satisfy the snake
relations `(id ⊗ b) ∘ (e ⊗ id) = id = (b ⊗ id) ∘ (id ⊗ e)`.

See more: schommer-pries-thesis-2d-extended-tqft p.260 -/
structure IsInverseCopairing (b : A →ₗ[k] A →ₗ[k] k) (e : A ⊗[k] A) : Prop where
  /-- The form `b` is non-degenerate: `b(x, y) = 0` for all `y` forces `x = 0`, and `b(x, y) = 0`
  for all `x` forces `y = 0`. -/
  nondegenerate : b.Nondegenerate
  /-- `b(x * y, z) = b(x, y * z)`. -/
  assoc : ∀ x y z : A, b (x * y) z = b x (y * z)
  /-- The element `e` is `A`-central. -/
  central : IsCentralElement e
  /-- The form `b` and the element `e` satisfy the snake relations. -/
  snake : SnakeRelations b e

/-- `IsFrobeniusTriple ε e` says that `(A, ε, e)` is a Frobenius algebra: `ε : A →ₗ[k] k` is a
linear functional and `e = ∑ xᵢ ⊗ yᵢ` is an `A`-central element of `A ⊗[k] A` subject to the
normalisation `∑ ε(xᵢ) • yᵢ = 1 = ∑ ε(yᵢ) • xᵢ`.

See more: schommer-pries-thesis-2d-extended-tqft p.260 -/
structure IsFrobeniusTriple (ε : A →ₗ[k] k) (e : A ⊗[k] A) : Prop where
  /-- The element `e` is `A`-central. -/
  central : IsCentralElement e
  /-- `∑ ε(xᵢ) • yᵢ = 1`. -/
  counit_rTensor : TensorProduct.lid k A (ε.rTensor A e) = 1
  /-- `∑ ε(yᵢ) • xᵢ = 1`. -/
  counit_lTensor : TensorProduct.rid k A (ε.lTensor A e) = 1

/-- `IsSymmetricFrobeniusTriple ε e` says that `(A, ε, e)` is a symmetric Frobenius algebra: a
Frobenius algebra whose functional `ε` satisfies `ε (x * y) = ε (y * x)`.

See more: schommer-pries-thesis-2d-extended-tqft p.260 -/
structure IsSymmetricFrobeniusTriple (ε : A →ₗ[k] k) (e : A ⊗[k] A) : Prop where
  /-- `(A, ε, e)` is a Frobenius algebra. -/
  frobenius : IsFrobeniusTriple ε e
  /-- The functional `ε` is trace-like. -/
  symmetric : ∀ x y : A, ε (x * y) = ε (y * x)

end Frobenius
