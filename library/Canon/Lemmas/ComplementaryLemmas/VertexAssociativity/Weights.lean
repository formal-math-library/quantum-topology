/-
Weights of the modes of the fields on a module over a vertex operator algebra.
-/
import Canon.Algebra.Vertex.OperatorAlgebra.Basic

/-!
# Weights of the modes of the fields on a module

On a module over a vertex operator algebra the mode `a_(n)` of a vector `a` of weight `α` raises the
weight by `α - n - 1`.

## Main results

* `ComplementaryLemmas.VertexAssociativity.ncoeff_mem_eigenspace`: the weights.
-/

open Set VertexOperator

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V} (M : A.ModuleCat)

/-- **Commutators of modes.** -/
theorem ncoeff_comm (a b : V) (x : M.carrier) (m n : ℤ) :
    ncoeff (M.Y a) m (ncoeff (M.Y b) n x) - ncoeff (M.Y b) n (ncoeff (M.Y a) m x) =
      ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j • ncoeff (M.Y (ncoeff (A.Y a) j b)) (m + n - j) x := by
  have h := M.jacobi a b x m 0 n
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose ((0 : ℤ) : ℂ) j) • _) 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul] ] at h
  simpa using h.symm

/-- The translation of a vector is its mode `-2` on the vacuum. -/
theorem stressCoeff_neg_one (a : V) :
    (A.Y A.conformalVector).stressCoeff (-1) a = ncoeff (A.Y a) (-2) A.vacuum := by
  have h := LinearMap.congr_fun (A.translation a (-1)) A.vacuum
  have h1 : (A.Y A.conformalVector).stressCoeff (-1) A.vacuum = 0 :=
    A.ncoeff_vacuum_of_nonneg _ _ le_rfl
  simpa [h1, A.ncoeff_neg_one_vacuum] using h

/-- The binomial coefficients of `-2`. -/
theorem neg_one_pow_mul_choose (j : ℕ) :
    (-1 : ℂ) ^ j * Ring.choose (((-2 : ℤ) : ℤ) : ℂ) j = j + 1 := by
  rw [Int.cast_neg, Ring.choose_neg', Int.cast_ofNat, Ring.multichoose_two, Units.smul_def,
    Int.coe_negOnePow_natCast, zsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  simp

/-- The field of the translation of a vector on a module is the derivative of its field. -/
theorem ncoeff_stressCoeff_neg_one (a : V) (n : ℤ) (x : M.carrier) :
    ncoeff (M.Y ((A.Y A.conformalVector).stressCoeff (-1) a)) n x =
      -(n : ℂ) • ncoeff (M.Y a) (n - 1) x := by
  have h := M.jacobi a A.vacuum x 0 (-2) n
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul] ] at h
  simp only [M.ncoeff_Y_vacuum, neg_one_pow_mul_choose] at h
  rw [stressCoeff_neg_one]
  rw [Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, sub_zero, Int.cast_zero,
    zero_add] at h
  rw [h]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [finsum_eq_single _ k fun j hj => by
      rw [if_neg (by omega), if_neg (by simp; omega)]
      simp, if_pos (by omega), if_neg (by simp; omega), Module.End.one_apply, LinearMap.zero_apply,
      smul_zero, sub_zero, show (0 : ℤ) + -2 - k = -k - 1 - 1 by ring]
    congr 1
    push_cast
    ring
  · rw [finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [if_neg (by omega), if_neg (by simp; omega)]
      simp]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [finsum_eq_single _ k fun j hj => by
      rw [if_neg (by omega), if_neg (by simp; omega)]
      simp, if_neg (by omega), if_pos (by simp; omega), Module.End.one_apply, LinearMap.zero_apply,
      map_zero, zero_sub, zero_add, add_sub_cancel_right, smul_neg, smul_smul, ← neg_smul]
    congr 1
    push_cast
    norm_num

/-- **The weights of the modes.** -/
theorem ncoeff_mem_eigenspace {a : V} {x : M.carrier} {α ξ : ℂ} (n : ℤ)
    (ha : a ∈ ((A.Y A.conformalVector).stressCoeff 0).eigenspace α)
    (hx : x ∈ ((M.Y A.conformalVector).stressCoeff 0).eigenspace ξ) :
    ncoeff (M.Y a) n x ∈ ((M.Y A.conformalVector).stressCoeff 0).eigenspace (α + ξ - n - 1) := by
  rw [Module.End.mem_eigenspace_iff] at ha hx ⊢
  have h := ncoeff_comm M A.conformalVector a x 1 n
  rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range 2) _ fun j hj => ?_,
    Finset.sum_range_succ, Finset.sum_range_one, Int.cast_one, Ring.choose_zero_right,
    Ring.choose_one_right, one_smul, one_smul] at h
  · have h1 := ncoeff_stressCoeff_neg_one M a (n + 1) x
    simp only [stressCoeff, neg_add_cancel, zero_add] at h1 ha hx ⊢
    rw [Nat.cast_zero, Nat.cast_one, sub_zero, add_comm 1 n, h1, add_sub_cancel_right, ha, hx,
      map_smul, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, sub_eq_iff_eq_add] at h
    rw [h]
    push_cast
    module
  · rw [Finset.coe_range, mem_Iio]
    by_contra h1
    refine hj ?_
    dsimp only
    rw [← Nat.cast_one, Int.cast_natCast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_smul]

end ComplementaryLemmas.VertexAssociativity
