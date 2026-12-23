/-
The free commutative monoid with involution on one element.
-/
import Mathlib.Algebra.Star.MonoidHom

/-!
# The free stable 0-category with duals on one object

A weak `0`-category with at least two monoidal structures and with duals is a commutative monoid with
an involution.

## Main definitions

* `StarMul.IsFreeStableOnObject x`: `x` generates such a monoid freely.
-/

universe u

/-- The element `x` makes `M` the **free stable weak 0-category with duals on one object**,
`C_{0,∞}`: for every commutative monoid with involution `N` and every `y : N`, exactly one
involution-preserving monoid map `M →⋆* N` sends `x` to `y`.  Its elements are then the
`xⁿ (x*)ᵐ`.

See more: baez-dolan-higher-dimensional-algebra-tqft p.28
See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: baez-dolan-higher-dimensional-algebra-tqft p.25
See more: baez-dolan-higher-dimensional-algebra-tqft p.28
Convention: the case `n = 0` of `C_{n,∞}` alone: the stable value is `C_{0,2}` (p.25), its objects are the elements, the dual is the involution, and there are no units or counits at level `n`. -/
def StarMul.IsFreeStableOnObject {M : Type u} [CommMonoid M] [StarMul M] (x : M) : Prop :=
  ∀ (N : Type u) [CommMonoid N] [StarMul N] (y : N), ∃! f : M →⋆* N, f x = y
