/-
Separable subgroups and locally extended residually finite groups.
-/
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index

/-!
# Separable subgroups and LERF groups

A subgroup is separable when it is closed in the profinite topology of the group, that is, when
it is an intersection of subgroups of finite index. A group is LERF, or subgroup separable, when
all its finitely generated subgroups are separable.

## Main definitions

* `Subgroup.IsSeparable H`: the subgroup `H` is the intersection of the subgroups of finite index
  that contain it.
* `Group.IsLERF G`: every finitely generated subgroup of `G` is separable.
-/

/-- The subgroup `H` of `G` is **separable**: every element of `G` outside `H` lies outside some
subgroup of finite index that contains `H`. Equivalently, `H` is the intersection of the
subgroups of finite index that contain it, and equivalently it is closed in the profinite
topology of `G`.

See more: afw-3-manifold-groups p.34 -/
def Subgroup.IsSeparable {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g ∉ H, ∃ K : Subgroup G, K.FiniteIndex ∧ H ≤ K ∧ g ∉ K

namespace Group

/-- The group `G` is **LERF** (locally extended residually finite), or subgroup separable: every
finitely generated subgroup of `G` is separable.

See more: afw-3-manifold-groups p.34 -/
def IsLERF (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H.IsSeparable

end Group
