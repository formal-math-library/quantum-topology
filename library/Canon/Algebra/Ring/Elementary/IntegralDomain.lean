import Mathlib.Algebra.Ring.Defs

/-- A commutative ring `R` is an integral domain when `1 ≠ 0` in `R` (it is not the zero ring)
and no two non-zero elements of `R` have product `0` (it has no zero divisors).

See more: shoup-computational-intro p.189
See more: fkl-unicity p.4 -/
def IsIntegralDomain (R : Type*) [CommRing R] : Prop :=
  (1 : R) ≠ 0 ∧ ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0
