/-
Primitive elements of free groups.
-/
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Primitive elements

An element of a free group is primitive when it belongs to some free basis of the group.

## Main definitions

* `IsFreeGroup.IsPrimitiveElement g`: the element `g` is a member of a free basis of its group.
-/

universe u

namespace IsFreeGroup

/-- The element `g` of the group `G` is **primitive**: there is a free basis of `G` which has `g`
as one of its members.  A group with a primitive element is free, of rank at least one.

See more: moriah-boundary-primitive-manifolds p.7
Convention: no finiteness of the rank is asked, and freeness of `G` is part of the condition. -/
def IsPrimitiveElement {G : Type u} [Group G] (g : G) : Prop :=
  ∃ (ι : Type u) (b : FreeGroupBasis ι G) (i : ι), b i = g

end IsFreeGroup
