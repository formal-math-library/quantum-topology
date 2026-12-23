/-
Large groups.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Large groups

A group is large when one of its subgroups of finite index maps onto a free group of rank 2.

## Main definition

* `Group.IsLarge G`: some subgroup of finite index of `G` has an epimorphism onto the free group
  on two generators.
-/

namespace Group

/-- The group `G` is **large**: it has a subgroup of finite index with a surjective homomorphism
onto the free group on two generators.

See more: afw-3-manifold-groups p.33
Convention: the target is the free group of rank 2; a non-cyclic free group of any rank maps onto it, so this is the same as mapping onto some non-cyclic free group. -/
def IsLarge (G : Type*) [Group G] : Prop :=
  ∃ (H : Subgroup G) (f : H →* FreeGroup (Fin 2)), H.FiniteIndex ∧ Function.Surjective f

end Group
