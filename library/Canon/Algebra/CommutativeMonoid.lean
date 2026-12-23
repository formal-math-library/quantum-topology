import Mathlib.Algebra.Group.Defs

/-!
# Commutative monoids, by three identities

A commutative monoid presented as a set with a product and a chosen element satisfying the
left unit law, commutativity and associativity. `Sanity.lean` compares it with Mathlib's
`CommMonoid`.
-/

universe u

/-- A commutative monoid: a set `carrier`, a binary operation `mul` on it and an element `one`
with `one * x = x`, `x * y = y * x` and `x * (y * z) = (x * y) * z` for all `x`, `y`, `z`.
See more: lurie-ha p.164
See more: lurie-ha p.292 -/
structure CommutativeMonoid where
  /-- The underlying set. -/
  carrier : Type u
  /-- The binary operation. -/
  mul : carrier → carrier → carrier
  /-- The distinguished element. -/
  one : carrier
  /-- The distinguished element is a left unit. -/
  one_mul : ∀ x, mul one x = x
  /-- The operation is commutative. -/
  mul_comm : ∀ x y, mul x y = mul y x
  /-- The operation is associative. -/
  mul_assoc : ∀ x y z, mul x (mul y z) = mul (mul x y) z
