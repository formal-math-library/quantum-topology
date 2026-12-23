/-
Sums over indices and pullbacks of 2-tensors in dimension four.
-/
import Mathlib.Analysis.Matrix.Order
import Canon.InstantonFloer.ConeSobolev

/-!
# Linear changes of coordinates of 2-tensors

## Main results

* `InstantonFloer.sum_smul_pull`: a contraction of the pullback of a 2-tensor.
* `InstantonFloer.exists_det_pos`: a metric is the standard one in some oriented coordinates.
-/

open Matrix

noncomputable section

namespace InstantonFloer

/-- A sum over pairs of indices. -/
theorem sum_pair {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 4) → M) :
    ∑ idx, f idx = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over quadruples of indices. -/
theorem sum_quadruple {M : Type*} [AddCommMonoid M] (f : (Fin 4 → Fin 4) → M) :
    ∑ idx, f idx = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_pair]
  rfl

/-- The innermost of four sums may be taken first. -/
theorem sum_rotate {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ b, ∑ c, ∑ d, ∑ a, f a b c d = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d :=
  ((Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    Finset.sum_comm).trans Finset.sum_comm)

/-- A contraction of the pullback of a 2-tensor. -/
theorem sum_smul_pull (J M : Matrix (Fin 4) (Fin 4) ℝ) {ω ω' : (Fin 2 → Fin 4) → Fin 3 → ℝ}
    (h : ∀ idx, ω idx = ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • ω' idx') :
    ∑ κ, ∑ l, M κ l • ω ![κ, l] = ∑ ρ, ∑ σ, (J * M * Jᵀ) ρ σ • ω' ![ρ, σ] := by
  simp only [h, sum_pair, Fin.prod_univ_two, cons_val_zero, cons_val_one, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul]
  rw [sum_rotate, sum_rotate]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by congr 1; ring

/-- The inverse of the Gram matrix under a change of coordinates. -/
theorem mul_inv_mul_transpose {J G G' : Matrix (Fin 4) (Fin 4) ℝ} (hJ : 0 < J.det)
    (hG : Jᵀ * G' * J = G) : J * G⁻¹ * Jᵀ = G'⁻¹ := by
  have hJu : IsUnit J.det := hJ.ne'.isUnit
  have hJt : IsUnit Jᵀ.det := by rwa [det_transpose]
  rw [← hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc J * (J⁻¹ * (G'⁻¹ * Jᵀ⁻¹)) * Jᵀ = (J * J⁻¹) * G'⁻¹ * (Jᵀ⁻¹ * Jᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hJu, nonsing_inv_mul _ hJt, one_mul, mul_one]

/-- The pullback of a 2-tensor by a linear map. -/
def pullTwo (J : Matrix (Fin 4) (Fin 4) ℝ) (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ)
    (idx : Fin 2 → Fin 4) : Fin 3 → ℝ :=
  ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • ω idx'

/-- Pullbacks compose. -/
theorem pullTwo_pullTwo (J K : Matrix (Fin 4) (Fin 4) ℝ) (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ) :
    pullTwo J (pullTwo K ω) = pullTwo (K * J) ω := by
  funext idx
  simp only [pullTwo, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun s i => J i (idx s) * K (k s) i]
  exact Finset.prod_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The identity pulls a tensor back to itself. -/
theorem pullTwo_one (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ) : pullTwo 1 ω = ω := by
  funext idx
  have h : ∀ idx' : Fin 2 → Fin 4, ∏ s, (1 : Matrix (Fin 4) (Fin 4) ℝ) (idx' s) (idx s) =
      if idx' = idx then 1 else 0 := fun idx' => by
    simp only [Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
  simp [pullTwo, h]

/-- The pullback of an alternating 2-tensor is alternating. -/
theorem pullTwo_swap (J : Matrix (Fin 4) (Fin 4) ℝ) {ω : (Fin 2 → Fin 4) → Fin 3 → ℝ}
    (hω : ∀ a b, ω ![b, a] = -ω ![a, b]) (a b : Fin 4) :
    pullTwo J ω ![b, a] = -pullTwo J ω ![a, b] := by
  simp only [pullTwo, sum_pair, Fin.prod_univ_two, cons_val_zero, cons_val_one]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hω k l, smul_neg, mul_comm]

open scoped MatrixOrder in
/-- A positive metric is the standard one in some oriented linear coordinates. -/
theorem exists_det_pos {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) :
    ∃ J : Matrix (Fin 4) (Fin 4) ℝ, 0 < J.det ∧ Jᵀ * 1 * J = G := by
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hM
  have h0 : M.det ≠ 0 := fun h0 => hG.det_pos.ne' (by simp [hM, h0])
  rcases lt_or_gt_of_ne h0 with h | h
  · let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
    have hR : Rᵀ * R = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext s
      fin_cases s <;> simp
    refine ⟨R * M, ?_, ?_⟩
    · rw [det_mul, det_diagonal, Fin.prod_univ_four]
      simpa using h
    · rw [mul_one, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, one_mul, hM]
  · exact ⟨M, h, by rw [mul_one, hM]⟩

end InstantonFloer
