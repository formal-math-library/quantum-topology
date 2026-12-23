import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Homomorphisms invariant under conjugation

For a subgroup `K` of a group `G`, normal in the applications, `G` acts on the homomorphisms from
`K` to a commutative group by conjugation; the fixed homomorphisms form a subgroup, the invariant
first cohomology `H¹(K; A)^G`.

## Main definitions

* `Subgroup.conjInvariantHoms K A`: the subgroup of those homomorphisms.
-/

namespace Subgroup

variable {G : Type*} [Group G] (K : Subgroup G) (A : Type*) [CommGroup A]

/-- The group `H¹(K; A)^G` of the **homomorphisms from `K` to `A` invariant under conjugation** by
`G`: those with `f (φ a φ⁻¹) = f a` whenever `a` and `φ a φ⁻¹` lie in `K`.

See more: mss-torelli-group-johnson p.2
Convention: written multiplicatively, for trivial coefficients A, where H¹ is the group of homomorphisms; meant for normal K, and for other subgroups only conjugates inside K are compared. -/
def conjInvariantHoms : Subgroup (K →* A) where
  carrier := {f | ∀ (φ : G) (a b : K), (b : G) = φ * a * φ⁻¹ → f b = f a}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' := fun hf hf' φ a b h => by
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, hf φ a b h, hf' φ a b h]
  inv_mem' := fun hf φ a b h => by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hf φ a b h]

end Subgroup
