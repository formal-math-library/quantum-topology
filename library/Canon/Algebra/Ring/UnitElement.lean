import Mathlib.Algebra.Ring.Defs

/-!
# Units of a commutative ring

An element of a commutative ring is a unit when it divides the identity.

## Main definitions

* `Ring.IsUnitElement a`: some `r` in the ring has `a * r = 1`.

It agrees with Mathlib's `IsUnit a`; the tests prove this, and that the inverse `r` is unique.
-/

/-- The element `a` of the commutative ring `R` is a unit: it divides `1`, that is, `a * r = 1`
for some `r` in `R`. Such an `r` is the inverse of `a`.

See more: shoup-computational-intro p.188 -/
def Ring.IsUnitElement {R : Type*} [CommRing R] (a : R) : Prop :=
  ∃ r : R, a * r = 1
