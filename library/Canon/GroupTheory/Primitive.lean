/-
Primitive elements of a group: elements that are not proper powers.
-/
import Mathlib.Algebra.Group.Basic

/-!
# Primitive elements of a group

An element of a group is *primitive* when it is not a proper power.  In a free abelian group of
rank two, written additively as `ℤ²`, the primitive elements are the pairs of coprime integers;
these are the classes of the essential simple closed curves of a torus in its fundamental group,
and a slope of the torus is such a class up to inversion.

## Main definition

* `Group.IsPrimitive a`: the element `a` is not a proper power.
-/

namespace Group

variable {G : Type*} [Group G]

/-- The element `a` of the group `G` is *primitive*: it is not a proper power, in the sense that
`a = b ^ n` with `b` in `G` and `n` an integer forces `n = 1` or `n = -1`.

Taking `n = 0` shows that a primitive element is not the identity, and a primitive element has
infinite order.

See more: standard textbooks
Convention: primitive means not a proper power, as for the class of a simple closed curve in the fundamental group of a torus, a free abelian group, where this is the same as being a member of a basis; in a non-abelian free group it is weaker than being a member of a basis. -/
def IsPrimitive (a : G) : Prop :=
  ∀ (b : G) (n : ℤ), b ^ n = a → n = 1 ∨ n = -1

end Group
