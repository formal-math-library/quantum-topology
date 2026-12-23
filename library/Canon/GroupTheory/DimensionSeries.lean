import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.NoncommRing

/-!
# The dimension series of a group over a ring

For a group `G` and a ring `R`, not necessarily commutative, the augmentation ideal of the group
ring `R[G]` is the kernel of the ring homomorphism `R[G] → R` that sends every element of `G` to
`1`. The `k`th dimension subgroup of `G` over `R` consists of the `g` for which `g - 1` lies in the
`k`th power of the augmentation ideal; these subgroups form the dimension series of `G` over `R`.

## Main definitions

* `Group.augmentation R G`: the augmentation `R[G] →+* R`.
* `Group.augmentationIdeal R G`: its kernel.
* `Group.dimensionSeries R G k`: the `k`th dimension subgroup of `G` over `R`.
-/

namespace Group

variable (R : Type*) [Ring R] (G : Type*) [Group G]

/-- The augmentation of the group ring `R[G]`: the ring homomorphism `R[G] → R` that sends every
element of `G` to `1`, so that a finite sum `∑ aᵢ gᵢ` goes to the sum `∑ aᵢ` of its coefficients. -/
noncomputable def augmentation : MonoidAlgebra R G →+* R :=
  MonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : G →* R) fun _ _ => Commute.one_right _

/-- The augmentation ideal of the group ring `R[G]`: the kernel of the augmentation. -/
noncomputable abbrev augmentationIdeal : Ideal (MonoidAlgebra R G) :=
  RingHom.ker (augmentation R G)

/-- The dimension series of a group `G` over a ring `R`: its `k`th term is the `k`th dimension
subgroup `D_k(G, R)`, the subgroup of those `g` for which the element `g - 1` of the group ring
`R[G]` lies in the `k`th power of the augmentation ideal.

See more: cdm-vassiliev-book p.351
See more: cdm-vassiliev-book p.350
Convention: the series is indexed by all natural numbers, where the source starts at `k = 1`; the
`0`th power of the augmentation ideal is the whole group ring, so the term of index `0` is `G`,
as is the term of index `1`. -/
noncomputable def dimensionSeries (k : ℕ) : Subgroup G where
  carrier := {g | MonoidAlgebra.of R G g - 1 ∈ augmentationIdeal R G ^ k}
  one_mem' := by
    rw [Set.mem_ofPred_eq, map_one, sub_self]
    exact zero_mem _
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, map_mul, show MonoidAlgebra.of R G g * MonoidAlgebra.of R G h - 1 =
      (MonoidAlgebra.of R G g - 1) * MonoidAlgebra.of R G h + (MonoidAlgebra.of R G h - 1) by
      noncomm_ring]
    exact add_mem (Ideal.mul_mem_right _ _ hg) hh
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, show MonoidAlgebra.of R G g⁻¹ - 1 =
      -(MonoidAlgebra.of R G g⁻¹ * (MonoidAlgebra.of R G g - 1)) by
      rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]]
    exact neg_mem (Ideal.mul_mem_left _ _ hg)

end Group
