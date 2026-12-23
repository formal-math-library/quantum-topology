import Canon.Algebra.Ring.CenterSet
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

/-!
# Tests for `Ring.centerSet`
-/

namespace Ring.centerSet

variable {R : Type*} [Ring R]

/-- Membership, unfolded. -/
theorem mem_iff (a : R) : a ∈ Ring.centerSet R ↔ ∀ r : R, a * r = r * a :=
  Iff.rfl

/-- The set is the carrier of Mathlib's `Subring.center`. -/
theorem eq_subring_center : Ring.centerSet R = (Subring.center R : Set R) := by
  ext a
  rw [SetLike.mem_coe, Subring.mem_center_iff]
  exact ⟨fun h g => (h g).symm, fun h r => (h r).symm⟩

/-- The set is Mathlib's `Set.center` of the multiplicative structure. -/
theorem eq_set_center : Ring.centerSet R = Set.center R := by
  rw [eq_subring_center, Subring.coe_center]

/-- In a commutative ring every element is central. -/
theorem eq_univ_of_comm (S : Type*) [CommRing S] : Ring.centerSet S = Set.univ :=
  Set.eq_univ_of_forall fun a r => mul_comm a r

/-- The center of the rational `2 × 2` matrices is the set of scalar matrices. -/
theorem matrix_two_rat :
    Ring.centerSet (Matrix (Fin 2) (Fin 2) ℚ) = Set.range (Matrix.scalar (Fin 2)) := by
  rw [eq_set_center, Matrix.center_eq_range]

/-- The matrix unit `E₁₂` is not central in the rational `2 × 2` matrices: it does not commute
with `E₂₁`. -/
theorem single_not_mem :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∉ Ring.centerSet (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have h1 := congrFun (congrFun (h !![0, 0; 1, 0]) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The identity of the integers is central. -/
theorem one_mem_int : (1 : ℤ) ∈ Ring.centerSet ℤ :=
  fun r => by rw [one_mul, mul_one]

/-- The quaternion `i` is not central over the reals: `i * j = k` and `j * i = -k`. -/
theorem quaternion_i_not_mem :
    (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ∉ Ring.centerSet (Quaternion ℝ) := by
  intro h
  have h1 := congrArg QuaternionAlgebra.imK (h ⟨0, 0, 1, 0⟩)
  erw [Quaternion.imK_mul, Quaternion.imK_mul] at h1
  norm_num at h1

/-- Real scalars are central in the quaternions. -/
theorem quaternion_coe_mem (x : ℝ) : (x : Quaternion ℝ) ∈ Ring.centerSet (Quaternion ℝ) :=
  fun r => by ext <;> simp [mul_comm]

/-- Zero and one are central. -/
theorem zero_one_mem : (0 : R) ∈ Ring.centerSet R ∧ (1 : R) ∈ Ring.centerSet R :=
  ⟨fun r => by rw [zero_mul, mul_zero], fun r => by rw [one_mul, mul_one]⟩

/-- Sums, products and negatives of central elements are central. -/
theorem add_mul_neg_mem {a b : R} (ha : a ∈ Ring.centerSet R) (hb : b ∈ Ring.centerSet R) :
    a + b ∈ Ring.centerSet R ∧ a * b ∈ Ring.centerSet R ∧ -a ∈ Ring.centerSet R := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · rw [add_mul, mul_add, ha r, hb r]
  · rw [mul_assoc, hb r, ← mul_assoc, ha r, mul_assoc]
  · rw [neg_mul, mul_neg, ha r]

/-- Two central elements commute with each other. -/
theorem mul_comm_of_mem {a b : R} (ha : a ∈ Ring.centerSet R) : a * b = b * a :=
  ha b

end Ring.centerSet
