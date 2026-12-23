import Mathlib.Algebra.Ring.Defs

/-!
# The opposite ring, on the same underlying set

For a ring `R`, the opposite ring is presented as a second ring structure on the type `R`: the
additive group is kept and the factors of every product are exchanged.

## Main definitions

* `Ring.opposite R`: the ring structure on `R` with product `a * b := b * a`.

The tests prove that it is isomorphic to Mathlib's `Rᵐᵒᵖ`, which lives on a copy of the type.
-/

/-- The opposite ring of a ring `R`, as a ring structure on the same type: sums, zero, negatives
and the unit are those of `R`, and the product of `a` and `b` is the product `b * a` of `R`.
Multiples by integers and powers of one element are those of `R` as well.

See more: fkl-unicity p.7
See more: webb-finite-group-rep-theory p.22 -/
@[reducible]
def Ring.opposite (R : Type*) [Ring R] : Ring R where
  add a b := a + b
  zero := 0
  neg a := -a
  sub a b := a - b
  nsmul n a := n • a
  zsmul n a := n • a
  mul a b := b * a
  one := 1
  natCast n := n
  intCast n := n
  npow n a := a ^ n
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  nsmul_zero := AddMonoid.nsmul_zero
  nsmul_succ := AddMonoid.nsmul_succ
  zsmul_zero' := SubNegMonoid.zsmul_zero'
  zsmul_succ' := SubNegMonoid.zsmul_succ'
  zsmul_neg' := SubNegMonoid.zsmul_neg'
  mul_assoc a b c := (mul_assoc c b a).symm
  one_mul := mul_one
  mul_one := one_mul
  zero_mul := mul_zero
  mul_zero := zero_mul
  left_distrib a b c := right_distrib b c a
  right_distrib a b c := left_distrib c a b
  natCast_zero := AddMonoidWithOne.natCast_zero
  natCast_succ := AddMonoidWithOne.natCast_succ
  intCast_ofNat := AddGroupWithOne.intCast_ofNat
  intCast_negSucc := AddGroupWithOne.intCast_negSucc
  npow_zero := pow_zero
  npow_succ n a := pow_succ' a n
