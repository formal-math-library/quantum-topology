import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Ring.Defs

/-!
# Minimal central idempotents of a ring

A central idempotent of a ring `A` is an element `z` of the centre of `A` with `z * z = z`.  It is
minimal if it is not zero and every central idempotent `e` has `e * z = 0` or `e * z = z`.  In a
finite product of matrix algebras these are the units of the factors.

## Main definition

* `Ring.IsMinimalCentralIdempotent z`: the element `z` is a minimal central idempotent.
-/

namespace Ring

/-- The element `z` of the ring `A` is a minimal central idempotent: `z * z = z`, `z` commutes
with every element of `A`, `z ≠ 0`, and for every central idempotent `e` of `A` the product
`e * z` is `0` or `z`.

See more: standard textbooks
Convention: the source has `A` a finite-dimensional algebra over `ℂ` with unit; the definition uses only the multiplication of `A` and is stated for every ring. -/
structure IsMinimalCentralIdempotent {A : Type*} [Ring A] (z : A) : Prop where
  /-- `z * z = z`. -/
  isIdempotentElem : IsIdempotentElem z
  /-- `z` commutes with every element of the ring. -/
  mem_center : z ∈ Set.center A
  /-- `z` is not zero. -/
  ne_zero : z ≠ 0
  /-- The product of `z` with a central idempotent is `0` or `z`. -/
  mul_eq (e : A) : IsIdempotentElem e → e ∈ Set.center A → e * z = 0 ∨ e * z = z

end Ring
