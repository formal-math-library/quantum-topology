import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Set.Defs

/-!
# The center of a ring, as a set

The elements of a ring that commute with every element, written with the defining equation.
`Sanity.lean` proves that this set is the carrier of Mathlib's `Subring.center`.
-/

/-- The center `Z(R)` of a ring `R` (associative, with an identity): the set of all `a` in `R`
such that `a * r = r * a` for each `r` in `R`.
See more: frohman-kb-structure p.8
See more: fkl-unicity p.5 -/
def Ring.centerSet (R : Type*) [Ring R] : Set R :=
  {a | ∀ r : R, a * r = r * a}
