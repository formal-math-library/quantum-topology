import Mathlib.Algebra.Ring.Defs

/-!
# Rings with no zero divisors

A ring, commutative or not, has no zero divisors when a product of two of its elements is zero
only if one of the two is zero.

## Main definitions

* `Ring.HasNoZeroDivisors R`: `a * b = 0` implies `a = 0 ∨ b = 0` in the ring `R`.

It agrees with Mathlib's class `NoZeroDivisors`; the tests prove this.
-/

/-- The ring `R` (associative, with an identity, commutative or not) has no zero divisors:
whenever `a * b = 0` in `R`, one of `a`, `b` is `0`. The ring with a single element has
no zero divisors in this sense.

See more: fkl-unicity p.4
See more: frohman-kb-structure p.8 -/
def Ring.HasNoZeroDivisors (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0
