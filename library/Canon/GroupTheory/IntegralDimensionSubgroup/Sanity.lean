import Canon.GroupTheory.IntegralDimensionSubgroup
import Canon.GroupTheory.DimensionSubgroup
import Mathlib.Algebra.DualNumber

/-!
# Tests for `Group.dimensionSubgroupInt`
-/

namespace Group.dimensionSubgroupInt

open DualNumber

variable {G : Type*} [Group G]

/-- The subgroup agrees with `dimensionSeries`, the integral case of the dimension subgroups
over a coefficient ring. -/
theorem eq_dimensionSeries (k : ℕ) : Group.dimensionSubgroupInt G k = dimensionSeries G k :=
  Subgroup.ext fun _ => Iff.rfl

/-- Every `g - 1` lies in the augmentation ideal. -/
theorem of_sub_one_mem (g : G) :
    MonoidAlgebra.of ℤ G g - 1 ∈ Group.integralAugmentationIdeal G := by
  rw [RingHom.mem_ker]
  simp

/-- The first dimension subgroup is the whole group. -/
theorem one_eq_top : Group.dimensionSubgroupInt G 1 = ⊤ :=
  eq_top_iff.2 fun g _ => by
    show MonoidAlgebra.of ℤ G g - 1 ∈ Group.integralAugmentationIdeal G ^ 1
    rw [Submodule.pow_one]
    exact of_sub_one_mem g

/-- For `k = 0` the subgroup is the whole group. -/
theorem zero_eq_top : Group.dimensionSubgroupInt G 0 = ⊤ :=
  eq_top_iff.2 fun g _ => by
    show MonoidAlgebra.of ℤ G g - 1 ∈ Group.integralAugmentationIdeal G ^ 0
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    trivial

/-- The dimension subgroups decrease: `D_{k+1}(G) ≤ D_k(G)`. -/
theorem succ_le (k : ℕ) : Group.dimensionSubgroupInt G (k + 1) ≤ Group.dimensionSubgroupInt G k :=
  fun _ hg => Ideal.pow_le_pow_right k.le_succ hg

/-- Each dimension subgroup is normal. -/
theorem conj_mem (k : ℕ) (g n : G) (hn : n ∈ Group.dimensionSubgroupInt G k) :
    g * n * g⁻¹ ∈ Group.dimensionSubgroupInt G k := by
  show MonoidAlgebra.of ℤ G (g * n * g⁻¹) - 1 ∈ Group.integralAugmentationIdeal G ^ k
  rw [show MonoidAlgebra.of ℤ G (g * n * g⁻¹) - 1 =
    MonoidAlgebra.of ℤ G g * (MonoidAlgebra.of ℤ G n - 1) * MonoidAlgebra.of ℤ G g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hn)

/-- Every commutator lies in the second dimension subgroup. -/
theorem commutator_mem_two (g h : G) : g * h * g⁻¹ * h⁻¹ ∈ Group.dimensionSubgroupInt G 2 := by
  show MonoidAlgebra.of ℤ G (g * h * g⁻¹ * h⁻¹) - 1 ∈ Group.integralAugmentationIdeal G ^ 2
  have e : MonoidAlgebra.of ℤ G (g * h * g⁻¹ * h⁻¹) - 1 =
      ((MonoidAlgebra.of ℤ G g - 1) * (MonoidAlgebra.of ℤ G h - 1) -
        (MonoidAlgebra.of ℤ G h - 1) * (MonoidAlgebra.of ℤ G g - 1)) *
        MonoidAlgebra.of ℤ G (g⁻¹ * h⁻¹) := by
    rw [show MonoidAlgebra.of ℤ G (g * h * g⁻¹ * h⁻¹) - 1 =
      MonoidAlgebra.of ℤ G g * MonoidAlgebra.of ℤ G h * MonoidAlgebra.of ℤ G (g⁻¹ * h⁻¹) -
        MonoidAlgebra.of ℤ G h * MonoidAlgebra.of ℤ G g * MonoidAlgebra.of ℤ G (g⁻¹ * h⁻¹) by
      simp only [← map_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, map_one]]
    noncomm_ring
  rw [e, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
  exact Ideal.mul_mem_right _ _
    (sub_mem (Ideal.mul_mem_mul (of_sub_one_mem g) (of_sub_one_mem h))
      (Ideal.mul_mem_mul (of_sub_one_mem h) (of_sub_one_mem g)))

/-- The character `n ↦ 1 + n ε` of the infinite cyclic group with values in the dual numbers
over the integers. -/
def dualChar : Multiplicative ℤ →* DualNumber ℤ where
  toFun n := 1 + (Multiplicative.toAdd n) • ε
  map_one' := by simp
  map_mul' a b := by ext <;> simp [add_comm]

/-- The ring homomorphism from the integral group ring of the infinite cyclic group to the
dual numbers that extends `dualChar`. -/
noncomputable def dualHom : MonoidAlgebra ℤ (Multiplicative ℤ) →ₐ[ℤ] DualNumber ℤ :=
  MonoidAlgebra.lift ℤ _ _ dualChar

/-- The first component of `dualHom` is the augmentation. -/
theorem fst_dualHom (p : MonoidAlgebra ℤ (Multiplicative ℤ)) :
    (dualHom p).fst = MonoidAlgebra.lift ℤ ℤ (Multiplicative ℤ) 1 p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m r => simp [dualHom, dualChar]

/-- `dualHom` vanishes on the square of the augmentation ideal. -/
theorem dualHom_eq_zero {p : MonoidAlgebra ℤ (Multiplicative ℤ)}
    (hp : p ∈ Group.integralAugmentationIdeal (Multiplicative ℤ) ^ 2) : dualHom p = 0 := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one] at hp
  refine RingHom.mem_ker.1 (Ideal.mul_le.2 (fun a ha b hb => ?_) hp)
  have ha' : (dualHom a).fst = 0 := (fst_dualHom a).trans (RingHom.mem_ker.1 ha)
  have hb' : (dualHom b).fst = 0 := (fst_dualHom b).trans (RingHom.mem_ker.1 hb)
  rw [RingHom.mem_ker, map_mul]
  ext <;> simp [ha', hb']

/-- The generator of the infinite cyclic group lies in its first dimension subgroup. -/
theorem int_generator_mem_one :
    Multiplicative.ofAdd (1 : ℤ) ∈ Group.dimensionSubgroupInt (Multiplicative ℤ) 1 := by
  rw [one_eq_top]
  trivial

/-- The generator of the infinite cyclic group does not lie in its second dimension
subgroup. -/
theorem int_generator_not_mem_two :
    Multiplicative.ofAdd (1 : ℤ) ∉ Group.dimensionSubgroupInt (Multiplicative ℤ) 2 := by
  intro h
  have h0 := congrArg TrivSqZeroExt.snd (dualHom_eq_zero h)
  simp [dualHom, dualChar] at h0

/-- The second dimension subgroup of the infinite cyclic group is trivial. -/
theorem int_two_eq_bot : Group.dimensionSubgroupInt (Multiplicative ℤ) 2 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have h0 := congrArg TrivSqZeroExt.snd (dualHom_eq_zero hg)
  simp [dualHom, dualChar] at h0
  exact h0

end Group.dimensionSubgroupInt
