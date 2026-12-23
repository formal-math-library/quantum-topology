import Mathlib.Order.Defs.Unbundled
import Mathlib.Algebra.Group.Defs

/-!
# Left orderings of groups and positive cones

A left ordering of a group is a strict total order on its elements that is preserved by
multiplication on the left; a group is left-orderable when it has one. A positive cone is a
subset that is closed under products and contains, for every element `g`, exactly one of the
alternatives `g = 1`, `g ∈ P`, `g⁻¹ ∈ P`. A subset `P` gives the relation `g⁻¹ * h ∈ P`, and a
relation `r` gives the set of the elements `g` with `r 1 g`.

## Main definitions

* `Group.IsLeftOrdering r`: the relation `r` is a left ordering of the group.
* `Group.IsLeftOrderable G`: the group `G` has a left ordering.
* `Group.IsPositiveCone P`: the subset `P` is a positive cone.
* `Group.ConeOrder P`: the relation of a subset `P`.
* `Group.positiveCone r`: the set of the elements above `1` for a relation `r`.
-/

namespace Group

variable {G : Type*} [Group G]

/-- A relation `r` on a group is a left ordering when it is a strict total order, that is,
irreflexive, transitive and such that two elements that are not related either way are equal,
and it is invariant under multiplication on the left: `r g h` implies `r (f * g) (f * h)`.

See more: clay-rolfsen-ordered-groups p.8; clay-rolfsen-ordered-groups p.8 -/
def IsLeftOrdering (r : G → G → Prop) : Prop :=
  IsStrictTotalOrder G r ∧ ∀ f g h : G, r g h → r (f * g) (f * h)

/-- A group is left-orderable when some relation on it is a left ordering.

See more: clay-rolfsen-ordered-groups p.8; clay-rolfsen-ordered-groups p.8 -/
def IsLeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ r : G → G → Prop, IsLeftOrdering r

/-- A subset `P` of a group is a positive cone when it is closed under products, does not
contain `1`, does not contain both an element and its inverse, and contains `g` or `g⁻¹` for
every `g` other than `1`. No ordering enters the definition.

See more: clay-rolfsen-ordered-groups p.12; clay-rolfsen-ordered-groups p.12 -/
def IsPositiveCone (P : Set G) : Prop :=
  (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧ (1 : G) ∉ P ∧ (∀ g ∈ P, g⁻¹ ∉ P) ∧
    ∀ g : G, g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P

/-- The cone order of a subset `P` of a group: `g` is below `h` when `g⁻¹ * h` lies in `P`.
It is defined for every subset.

See more: clay-rolfsen-ordered-groups p.12; clay-rolfsen-ordered-groups p.12 -/
def ConeOrder (P : Set G) (g h : G) : Prop :=
  g⁻¹ * h ∈ P

/-- The positive cone of a relation `r` on a group: the set of the elements `g` with `r 1 g`.
It is defined for every relation.

See more: clay-rolfsen-ordered-groups p.12; clay-rolfsen-ordered-groups p.12 -/
def positiveCone (r : G → G → Prop) : Set G :=
  {g : G | r 1 g}

/-- Membership in the cone order of `P`, unfolded. -/
@[simp]
theorem coneOrder_iff (P : Set G) (g h : G) : ConeOrder P g h ↔ g⁻¹ * h ∈ P :=
  Iff.rfl

/-- Membership in the positive cone of `r`, unfolded. -/
@[simp]
theorem mem_positiveCone (r : G → G → Prop) (g : G) : g ∈ positiveCone r ↔ r 1 g :=
  Iff.rfl

end Group
