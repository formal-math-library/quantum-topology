import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finite.Prod
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Units

/-!
# Finite supergroups

A finite supergroup is a finite group `G` with a chosen central element `ε` whose square is the
unit.  It is the same as an action of the one-form group `Bℤ/2` on the classifying groupoid `BG`,
and it is how a super fibre functor sees a symmetric fusion category.

## Main definitions

* `HigherFusion.FiniteSupergroup`: finite supergroups.
* `HigherFusion.FiniteSupergroup.IsFermionic`: the element `ε` is not the unit.
* `HigherFusion.FiniteSupergroup.Hom`: homomorphisms of groups that carry `ε` to `ε`.
* `HigherFusion.FiniteSupergroup.Iso`: isomorphisms of groups that carry `ε` to `ε`.
-/

universe u

namespace HigherFusion

/-- A finite supergroup `(G, ε)`: a finite group `G` with an element `ε` in its centre such that
`ε * ε = 1`.

See more: johnson-freyd-classification-topological-orders p.29
Convention: `ε = 1` is allowed, where the action of `Bℤ/2` on `BG` is trivial. -/
structure FiniteSupergroup where
  /-- The group `G`. -/
  carrier : Type u
  /-- The multiplication of `G`. -/
  [group : Group carrier]
  /-- The group is finite. -/
  [finite : Finite carrier]
  /-- The element `ε`. -/
  parity : carrier
  /-- The element `ε` is central. -/
  parity_mem_center : parity ∈ Subgroup.center carrier
  /-- The element `ε` squares to the unit. -/
  parity_mul_self : parity * parity = 1

namespace FiniteSupergroup

instance (S : FiniteSupergroup.{u}) : Group S.carrier := S.group

instance (S : FiniteSupergroup.{u}) : Finite S.carrier := S.finite

/-- A finite supergroup `(G, ε)` is fermionic, the case of emergent fermions, when `ε` is not the
unit of `G`.

See more: johnson-freyd-classification-topological-orders p.29 -/
def IsFermionic (S : FiniteSupergroup.{u}) : Prop :=
  S.parity ≠ 1

/-- A homomorphism of finite supergroups: a homomorphism of groups carrying `ε` to `ε`. -/
abbrev Hom (S T : FiniteSupergroup.{u}) : Type u :=
  {f : S.carrier →* T.carrier // f S.parity = T.parity}

/-- An isomorphism of finite supergroups: an isomorphism of groups carrying `ε` to `ε`.

See more: johnson-freyd-classification-topological-orders p.29 -/
abbrev Iso (S T : FiniteSupergroup.{u}) : Type u :=
  {e : S.carrier ≃* T.carrier // e S.parity = T.parity}

/-- The homomorphism underlying an isomorphism of finite supergroups. -/
def Iso.toHom {S T : FiniteSupergroup.{u}} (e : Iso S T) : Hom S T :=
  ⟨e.1.toMonoidHom, e.2⟩

/-- The supergroup with one element, whose action of `Bℤ/2` is that on a point. -/
abbrev point : FiniteSupergroup.{0} where
  carrier := Unit
  parity := 1
  parity_mem_center := Subgroup.one_mem _
  parity_mul_self := one_mul 1

/-- The supergroup `(ℤ/2, 1)` of fermion parity alone, written on `{1, -1}`. -/
abbrev fermionParity : FiniteSupergroup.{0} where
  carrier := ℤˣ
  parity := -1
  parity_mem_center := Subgroup.mem_center_iff.2 fun g => mul_comm g _
  parity_mul_self := by rw [neg_mul_neg, one_mul]

/-- The only homomorphism to the supergroup with one element. -/
def toPoint (S : FiniteSupergroup.{0}) : Hom S point :=
  ⟨(1 : S.carrier →* Unit), Subsingleton.elim (α := Unit) _ _⟩

/-- The group homomorphism from `{1, -1}` that picks out `ε`. -/
def parityHom (S : FiniteSupergroup.{0}) : ℤˣ →* S.carrier where
  toFun u := if u = 1 then 1 else S.parity
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [S.parity_mul_self, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The homomorphism from fermion parity alone that picks out `ε`. -/
def ofFermionParity (S : FiniteSupergroup.{0}) : Hom fermionParity S :=
  ⟨S.parityHom, if_neg (t := (1 : S.carrier)) (e := S.parity) (show (-1 : ℤˣ) ≠ 1 by decide)⟩

end FiniteSupergroup

end HigherFusion
