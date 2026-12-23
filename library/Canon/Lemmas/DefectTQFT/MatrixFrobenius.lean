import Canon.RingTheory.Frobenius.Separable
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrix algebras as Δ-separable symmetric Frobenius algebras

The `n × n` matrices over a field in which `n` is invertible, with the counit `n • tr`.
-/

noncomputable section

namespace DefectTQFT.MatrixModel

open scoped TensorProduct Matrix
open Matrix

theorem inv_smul_sum_single {k : Type} [Field k] {n : ℕ} {c : k} (hc : c ≠ 0) :
    c⁻¹ • ∑ i : Fin n, single i i c = (1 : Matrix (Fin n) (Fin n) k) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.sum_apply, single_apply, inv_mul_cancel₀ hc]
  · rw [Matrix.smul_apply, Matrix.sum_apply, one_apply_ne h, Finset.sum_eq_zero, smul_zero]
    intro a _
    exact single_apply_of_ne _ _ _ _ _ fun ⟨ha, hb⟩ => h (ha.symm.trans hb)

/-- The symmetric Frobenius structure of the matrices with the counit `n • tr`. -/
def matrixFrobenius (k : Type) [Field k] (n : ℕ) (hn : (n : k) ≠ 0) :
    Algebra.SymmetricFrobeniusStructure k (Matrix (Fin n) (Fin n) k) :=
    { counit := (n : k) • traceLinearMap (Fin n) k k
      copairing := (n : k)⁻¹ • ∑ i : Fin n, ∑ j : Fin n, single i j (1 : k) ⊗ₜ single j i 1
      isBimoduleCentral := fun w => by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        congr 1
        induction w using Matrix.induction_on' with
        | h_zero => simp
        | h_add p q hp hq =>
          simp only [TensorProduct.add_tmul, add_mul, TensorProduct.tmul_add, mul_add, hp, hq]
        | h_std_basis a b x =>
          simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one]
          have hL : ∀ i j : Fin n, (single a b x * single i j (1 : k)) ⊗ₜ[k] single j i (1 : k) =
              if i = b then single a j x ⊗ₜ[k] single j b (1 : k) else 0 := fun i j => by
            by_cases h : i = b
            · subst h; rw [if_pos rfl, single_mul_single_same, mul_one]
            · rw [if_neg h, single_mul_single_of_ne (h := Ne.symm h), TensorProduct.zero_tmul]
          have hR : ∀ i j : Fin n, single i j (1 : k) ⊗ₜ[k] (single j i (1 : k) * single a b x) =
              if i = a then single a j (1 : k) ⊗ₜ[k] single j b x else 0 := fun i j => by
            by_cases h : i = a
            · subst h; rw [if_pos rfl, single_mul_single_same, one_mul]
            · rw [if_neg h, single_mul_single_of_ne (h := h), TensorProduct.tmul_zero]
          simp only [hL, hR]
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have h : ∀ p q : Fin n, single p q x = x • single p q (1 : k) := fun p q => by
            rw [smul_single, smul_eq_mul, mul_one]
          rw [h a j, h j b, TensorProduct.smul_tmul]
      lid_rTensor_copairing := by
        simp only [map_smul, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          LinearMap.smul_apply, traceLinearMap_apply, smul_eq_mul]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i (fun j _ hj => by
          rw [trace_single_eq_of_ne _ _ _ hj.symm, mul_zero, zero_smul]) (by simp)]
        simp only [trace_single_eq_same, mul_one, smul_single, smul_eq_mul]
        exact inv_smul_sum_single hn
      rid_lTensor_copairing := by
        simp only [map_smul, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          LinearMap.smul_apply, traceLinearMap_apply, smul_eq_mul]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i (fun j _ hj => by
          rw [trace_single_eq_of_ne _ _ _ hj, mul_zero, zero_smul]) (by simp)]
        simp only [trace_single_eq_same, mul_one, smul_single, smul_eq_mul]
        exact inv_smul_sum_single hn
      counit_mul_comm := fun x y => by simp [trace_mul_comm x y] }

/-- Its window is one. -/
theorem mul_matrixFrobenius_copairing (k : Type) [Field k] (n : ℕ) (hn : (n : k) ≠ 0) :
    LinearMap.mul' k (Matrix (Fin n) (Fin n) k) (matrixFrobenius k n hn).copairing = 1 := by
  simp only [matrixFrobenius]
  simp only [map_smul, map_sum, LinearMap.mul'_apply, single_mul_single_same, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k,
    smul_single, smul_eq_mul, mul_one]
  exact inv_smul_sum_single hn

end DefectTQFT.MatrixModel
