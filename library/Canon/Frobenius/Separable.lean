/-
Separable and fully dualizable algebras over a commutative ring.
-/
import Canon.Frobenius.Triple
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Separable algebras and fully dualizable algebras

Let `k` be a commutative ring and `A` a `k`-algebra, not necessarily commutative.

## Main definitions

* `Frobenius.IsSeparableAlgebra k A`: there is an `A`-central element `∑ xᵢ ⊗ yᵢ` of
  `A ⊗[k] A` with `∑ xᵢ * yᵢ = 1` (a separability idempotent).
* `Frobenius.IsFullyDualizable k A`: `A` is separable, and finitely generated projective as a
  `k`-module.

This is the notion of separability of the Morita theory of algebras, for arbitrary rings `A`; it
is not the field-theoretic `Algebra.IsSeparable` of Mathlib.
-/

open scoped TensorProduct

namespace Frobenius

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

/-- A `k`-algebra `A` is separable when some `A`-central element `∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A`
is sent to `1` by the multiplication map, `∑ xᵢ * yᵢ = 1`.

See more: schommer-pries-thesis-2d-extended-tqft p.263 -/
def IsSeparableAlgebra : Prop :=
  ∃ e : A ⊗[k] A, IsCentralElement e ∧ LinearMap.mul' k A e = 1

/-- A `k`-algebra `A` is fully dualizable when it is separable and is finitely generated and
projective as a `k`-module.

See more: schommer-pries-thesis-2d-extended-tqft p.264 -/
structure IsFullyDualizable : Prop where
  /-- `A` is a separable `k`-algebra. -/
  separable : IsSeparableAlgebra k A
  /-- `A` is a projective `k`-module. -/
  projective : Module.Projective k A
  /-- `A` is a finitely generated `k`-module. -/
  finite : Module.Finite k A

end Frobenius
