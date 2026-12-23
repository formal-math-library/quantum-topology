import Canon.Algebra.Ring.Elementary.Units
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Subring.Defs

variable {R : Type*}

/-- An element `a` of a commutative ring (more generally, of a commutative monoid with zero) is a
*zero divisor* if `a ≠ 0` and `a * b = 0` for some `b ≠ 0`. In particular, `0` is never a zero
divisor, the zero ring has none, and a unit is never a zero divisor; in a commutative ring,
`IsZeroDivisor a ↔ a ≠ 0 ∧ a ∉ nonZeroDivisors R`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.

Catalogue: nt-def-zero-divisor. -/
def IsZeroDivisor [CommMonoidWithZero R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a * b = 0
