import Canon.GroupTheory.DimensionSubgroup

namespace DimensionSubgroupAugmentationSum

theorem mem_augmentationIdeal_int_iff_sum_coeff_eq_zero {G : Type*} [Group G]
    (x : MonoidAlgebra ℤ G) :
    x ∈ MonoidAlgebra.augmentationIdeal ℤ G ↔ ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
  rw [RingHom.mem_ker, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum]

end DimensionSubgroupAugmentationSum
