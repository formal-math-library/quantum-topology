import Mathlib.Algebra.Group.Defs

/-!
# Groups, by associativity, a two-sided unit and right inverses

A group presented as a set with a product and a chosen element such that the product is
associative, the chosen element is a unit on both sides and every element has a right inverse.
`Sanity.lean` compares this presentation with Mathlib's `Group`.
-/

universe u

/-- A group: a set `carrier`, a binary operation `mul` on it and an element `one` such that
`(a * b) * c = a * (b * c)` for all `a`, `b`, `c`, such that `one * a = a` and `a * one = a` for
all `a`, and such that for every `a` some `b` satisfies `a * b = one`.
See more: stein-ent p.29 -/
structure RightInverseGroup where
  /-- The underlying set. -/
  carrier : Type u
  /-- The binary operation. -/
  mul : carrier → carrier → carrier
  /-- The distinguished element. -/
  one : carrier
  /-- The operation is associative. -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- The distinguished element is a left unit. -/
  one_mul : ∀ a, mul one a = a
  /-- The distinguished element is a right unit. -/
  mul_one : ∀ a, mul a one = a
  /-- Every element has a right inverse. -/
  exists_mul_eq_one : ∀ a, ∃ b, mul a b = one
