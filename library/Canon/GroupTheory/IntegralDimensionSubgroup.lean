import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.NoncommRing

/-!
# Dimension subgroups of a group

The dimension subgroups of a group, defined by the powers of the augmentation ideal of its
integral group ring. `Sanity.lean` compares them with `dimensionSeries`, the integral case of
the dimension subgroups over a coefficient ring in `Canon.GroupTheory.DimensionSubgroup`.
-/

/-- The augmentation ideal `JG` of the integral group ring `ℤG` of a group `G`: the kernel of
the ring homomorphism `ℤG → ℤ` that sends every element of `G` to `1`. -/
noncomputable abbrev Group.integralAugmentationIdeal (G : Type*) [Group G] :
    Ideal (MonoidAlgebra ℤ G) :=
  RingHom.ker (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ))

/-- The `k`th dimension subgroup `D_k(G)` of a group `G`: the subgroup of those `g` for which
the element `g - 1` of the integral group ring `ℤG` lies in the `k`th power of the
augmentation ideal. The source takes `k ≥ 1`; for `k = 0` the power is the whole ring, so that
the subgroup is `G`.
See more: cdm-vassiliev-book p.350 -/
noncomputable def Group.dimensionSubgroupInt (G : Type*) [Group G] (k : ℕ) : Subgroup G where
  carrier := {g | MonoidAlgebra.of ℤ G g - 1 ∈ Group.integralAugmentationIdeal G ^ k}
  one_mem' := by
    rw [Set.mem_ofPred_eq, map_one, sub_self]
    exact zero_mem _
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, map_mul, show MonoidAlgebra.of ℤ G g * MonoidAlgebra.of ℤ G h - 1 =
      (MonoidAlgebra.of ℤ G g - 1) * MonoidAlgebra.of ℤ G h + (MonoidAlgebra.of ℤ G h - 1) by
      noncomm_ring]
    exact add_mem (Ideal.mul_mem_right _ _ hg) hh
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, show MonoidAlgebra.of ℤ G g⁻¹ - 1 =
      -(MonoidAlgebra.of ℤ G g⁻¹ * (MonoidAlgebra.of ℤ G g - 1)) by
      rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]]
    exact neg_mem (Ideal.mul_mem_left _ _ hg)
