import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RepresentationTheory.Character

/-!
# Characters over ordered fields

* `ComplementaryLemmas.character_inv`: over an ordered field the characters of a finite group take the same
  value at an element and at its inverse.
-/

namespace ComplementaryLemmas

open Matrix

universe u v

/-- Over an ordered field, a character of a finite group takes the same value at an element and at
its inverse: an invariant positive definite form makes the transpose of `ρ(g)` similar to
`ρ(g⁻¹)`. -/
theorem character_inv {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G : Type v}
    [Group G] [Finite G] (V : FDRep K G) (g : G) : V.character g⁻¹ = V.character g := by
  classical
  have := Fintype.ofFinite G
  let b := Module.finBasis K V
  let M : G → Matrix _ _ K := fun g => LinearMap.toMatrix b b (V.ρ g)
  have hM : ∀ g h, M (g * h) = M g * M h := fun g h => by
    simp only [M, map_mul, ← LinearMap.toMatrix_mul]
  have hM1 : M 1 = 1 := by simp only [M, map_one, LinearMap.toMatrix_one]
  let S := ∑ g, (M g)ᵀ * M g
  have hS : (M g)ᵀ * S * M g = S := by
    simp only [S, Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by
      simp only [Equiv.coe_mulRight, hM, transpose_mul, Matrix.mul_assoc]
  have hdet : IsUnit S.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨x, hx, hSx⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : ∑ g, M g *ᵥ x ⬝ᵥ M g *ᵥ x = 0 := by
      have h2 := congrArg (x ⬝ᵥ ·) hSx
      simp only [S, sum_mulVec, dotProduct_sum, dotProduct_zero, ← mulVec_mulVec] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun g _ => by
        rw [dotProduct_mulVec x (M g)ᵀ, vecMul_transpose]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => Finset.sum_nonneg fun i _ =>
      mul_self_nonneg _).1 h1 1 (Finset.mem_univ _)
    rw [hM1, one_mulVec] at h2
    exact hx (dotProduct_self_eq_zero.1 h2)
  have h1 : (M g)ᵀ = S * M g⁻¹ * S⁻¹ := by
    have h2 : M g * M g⁻¹ = 1 := by rw [← hM, mul_inv_cancel, hM1]
    calc (M g)ᵀ = (M g)ᵀ * S * (M g * M g⁻¹) * S⁻¹ := by
          rw [h2, Matrix.mul_one, mul_nonsing_inv_cancel_right S _ hdet]
      _ = (M g)ᵀ * S * M g * M g⁻¹ * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * M g⁻¹ * S⁻¹ := by rw [hS]
  have h2 : ∀ g, V.character g = (M g).trace := fun g => LinearMap.trace_eq_matrix_trace K b (V.ρ g)
  rw [h2, h2, ← trace_transpose (M g), h1, trace_mul_comm, ← Matrix.mul_assoc,
    nonsing_inv_mul S hdet, Matrix.one_mul]

end ComplementaryLemmas
