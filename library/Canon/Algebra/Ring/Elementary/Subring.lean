import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Subrings of a commutative ring, as a condition on a subset

Mathlib bundles a subring with its closure proofs in the structure `Subring R`.  Elementary texts
state the notion as a condition on a subset `S` of the ring.  `Set.IsSubring` is that condition;
the subsets which satisfy it are exactly the carriers of the terms of `Subring R`.

## Main definitions

* `Set.IsSubring S`: the subset `S` of a commutative ring is a subring.
-/

namespace Set

variable {R : Type*} [CommRing R]

/-- A subset `S` of a commutative ring `R` is a subring of `R` when three conditions hold: `S` is
the underlying set of a subgroup of the additive group of `R`, the product of any two elements of
`S` is in `S`, and the multiplicative identity of `R` is in `S`.

See more: shoup-computational-intro p.191
See more: shoup-computational-intro p.192 -/
def IsSubring (S : Set R) : Prop :=
  (∃ H : AddSubgroup R, (H : Set R) = S) ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (1 : R) ∈ S

end Set
