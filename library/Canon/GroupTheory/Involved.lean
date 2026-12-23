/-
Groups involved in a group, after Masbaum and Reid.
-/
import Mathlib.GroupTheory.Index

/-!
# Involved groups

A group `F` is involved in a group `G` when some subgroup of finite index of `G` has `F` as a
quotient.

## Main definition

* `Group.IsInvolved F G`: the group `F` is involved in the group `G`.
-/

namespace Group

/-- The group `F` is *involved* in the group `G`: there are a subgroup `H` of finite index in
`G` and a surjective homomorphism from `H` onto `F`.  The subgroup need not be normal and may be
all of `G`.

See more: masbaum-reid-all-finite-groups p.1 -/
def IsInvolved (F : Type*) [Group F] (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* F, Function.Surjective f

end Group
