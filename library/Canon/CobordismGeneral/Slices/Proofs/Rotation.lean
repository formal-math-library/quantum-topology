import Canon.CobordismGeneral.Slices.Proofs.Setting
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix

/-!
# Rotations between directions

The product of two reflections takes a unit vector to any unit vector that is not opposite to it,
continuously in both.  Nonzero vectors give directions by scaling.

## Main definitions

* `CobordismGeneral.Slices.LastTimes.toDirections`: the unit vector on the ray of a nonzero vector.
* `CobordismGeneral.Slices.turn a b`: the product of two reflections that takes `a` to `b`.

## Main results

* `CobordismGeneral.Slices.vecMul_turn`: `turn a b` takes `a` to `b`.
* `CobordismGeneral.Slices.exists_vecMul_eq`: orthogonal matrices are transitive on directions.
-/

open Matrix

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

/-- A nonzero vector has positive square. -/
theorem dotProduct_self_pos_of_ne_zero {v : Fin n → ℝ} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    fun h' ↦ h (dotProduct_self_eq_zero.1 h'.symm)

/-- The unit vector on the ray of a nonzero vector. -/
def LastTimes.toDirections : C(LastTimes n, Directions n) where
  toFun b := ⟨(Real.sqrt (b.1 ⬝ᵥ b.1))⁻¹ • b.1, by
    have h := dotProduct_self_pos_of_ne_zero b.2
    have hs := Real.mul_self_sqrt h.le
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hs,
      inv_mul_cancel₀ h.ne']⟩
  continuous_toFun := by
    have hv : Continuous fun b : LastTimes n ↦ b.1 := continuous_subtype_val
    have hs : Continuous fun b : LastTimes n ↦ Real.sqrt (b.1 ⬝ᵥ b.1) :=
      Real.continuous_sqrt.comp (hv.dotProduct hv)
    exact ((hs.inv₀ fun b ↦
      (Real.sqrt_pos.2 (dotProduct_self_pos_of_ne_zero b.2)).ne').smul hv).subtype_mk _

/-- The unit vector on the ray of a unit vector is that vector. -/
theorem toDirections_toLastTimes (b : Directions n) :
    LastTimes.toDirections b.toLastTimes = b :=
  Subtype.ext (by
    change (Real.sqrt (b.1 ⬝ᵥ b.1))⁻¹ • b.1 = b.1
    rw [b.2, Real.sqrt_one, inv_one, one_smul])

/-- The matrix of the reflection along a vector; the identity along zero. -/
def reflectionMatrix (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

/-- A reflection is symmetric. -/
theorem transpose_reflectionMatrix (v : Fin n → ℝ) :
    (reflectionMatrix v)ᵀ = reflectionMatrix v := by
  simp [reflectionMatrix, transpose_sub, transpose_smul, transpose_vecMulVec]

/-- A reflection on a vector. -/
theorem vecMul_reflectionMatrix (x v : Fin n → ℝ) :
    x ᵥ* reflectionMatrix v = x - (2 / (v ⬝ᵥ v) * (x ⬝ᵥ v)) • v := by
  rw [reflectionMatrix, vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_smul]

/-- On rows, the reflection along `v` is Mathlib's reflection of Euclidean space in the hyperplane
orthogonal to `v`. -/
theorem toLp_vecMul_reflectionMatrix (x v : Fin n → ℝ) :
    WithLp.toLp 2 (x ᵥ* reflectionMatrix v) =
      (ℝ ∙ WithLp.toLp 2 v)ᗮ.reflection (WithLp.toLp 2 x) := by
  rw [vecMul_reflectionMatrix, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp,
    star_trivial, WithLp.toLp_sub, WithLp.toLp_smul]
  module

/-- A reflection is an orthogonal matrix. -/
theorem reflectionMatrix_mem (v : Fin n → ℝ) :
    reflectionMatrix v ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_reflectionMatrix]
  ext i j
  have h := congrFun (vecMul_reflectionMatrix (reflectionMatrix v i) v) j
  rw [show (reflectionMatrix v * reflectionMatrix v) i j =
    (reflectionMatrix v i ᵥ* reflectionMatrix v) j from rfl, h]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [reflectionMatrix]
  · have hd := (dotProduct_self_pos_of_ne_zero hv).ne'
    have hi : reflectionMatrix v i ⬝ᵥ v = -v i := by
      rw [show reflectionMatrix v i ⬝ᵥ v = (reflectionMatrix v *ᵥ v) i from rfl,
        ← vecMul_transpose, transpose_reflectionMatrix, vecMul_reflectionMatrix]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hi]
    simp only [reflectionMatrix, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The reflection along a vector. -/
def reflection (v : Fin n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨reflectionMatrix v, reflectionMatrix_mem v⟩

/-- A reflection depends continuously on a nonzero vector. -/
theorem continuous_reflection {α : Type*} [TopologicalSpace α] {f : α → Fin n → ℝ}
    (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) : Continuous fun a ↦ reflection (f a) :=
  (continuous_const.sub ((continuous_const.div₀ (hf.dotProduct hf)
    fun a ↦ (dotProduct_self_pos_of_ne_zero (h0 a)).ne').smul
      (hf.matrix_vecMulVec hf))).subtype_mk _

/-- The product of the reflections along `a + b` and along `b`. -/
def turn (a b : Directions n) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  reflection (a.1 + b.1) * reflection b.1

/-- Unit vectors are sent to their negatives by their reflections. -/
theorem vecMul_reflectionMatrix_self (a : Directions n) :
    a.1 ᵥ* reflectionMatrix a.1 = -a.1 := by
  rw [vecMul_reflectionMatrix, a.2]
  norm_num
  module

/-- **The turn takes the first direction to the second**, when they are not opposite. -/
theorem vecMul_turn {a b : Directions n} (h : a.1 + b.1 ≠ 0) :
    a.1 ᵥ* (turn a b).1 = b.1 := by
  change a.1 ᵥ* (reflectionMatrix (a.1 + b.1) * reflectionMatrix b.1) = b.1
  have h1 : a.1 ᵥ* reflectionMatrix (a.1 + b.1) = -b.1 := by
    rw [vecMul_reflectionMatrix]
    have hd := (dotProduct_self_pos_of_ne_zero h).ne'
    have e : 2 / ((a.1 + b.1) ⬝ᵥ (a.1 + b.1)) * (a.1 ⬝ᵥ (a.1 + b.1)) = 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hd]
      simp only [dotProduct_add, add_dotProduct, a.2, b.2, dotProduct_comm b.1 a.1]
      ring
    rw [e, one_smul]
    abel
  rw [← vecMul_vecMul, h1, neg_vecMul, vecMul_reflectionMatrix_self, neg_neg]

/-- Turns depend continuously on two directions that are not opposite. -/
theorem continuous_turn {α : Type*} [TopologicalSpace α] {f g : α → Directions n}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, (f x).1 + (g x).1 ≠ 0) :
    Continuous fun x ↦ turn (f x) (g x) :=
  (continuous_reflection ((continuous_subtype_val.comp hf).add (continuous_subtype_val.comp hg))
    h).mul (continuous_reflection (continuous_subtype_val.comp hg) fun x ↦ (g x).toLastTimes.2)

/-- Orthogonal matrices act transitively on the directions. -/
theorem exists_vecMul_eq (a b : Directions n) :
    ∃ M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ, a.1 ᵥ* M.1 = b.1 := by
  by_cases h : a.1 + b.1 = 0
  · exact ⟨reflection a.1,
      (vecMul_reflectionMatrix_self a).trans (neg_eq_iff_add_eq_zero.2 h)⟩
  · exact ⟨turn a b, vecMul_turn h⟩

end CobordismGeneral.Slices
