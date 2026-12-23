/-
Virtual retracts.
-/
import Mathlib.GroupTheory.Index

/-!
# Virtual retracts

## Main definition

* `Subgroup.IsVirtualRetract A`: the subgroup `A` is a retract of a subgroup of finite index.
-/

namespace Subgroup

/-- The subgroup `A` is a **virtual retract** of `G`, or `G` virtually retracts onto `A`: some
subgroup `K` of finite index contains `A` and has a homomorphism onto `A` which fixes every
element of `A`.

See more: afw-3-manifold-groups p.66 -/
def IsVirtualRetract {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  ∃ (K : Subgroup G) (hA : A ≤ K) (r : K →* A),
    K.FiniteIndex ∧ ∀ a : A, r (Subgroup.inclusion hA a) = a

end Subgroup
