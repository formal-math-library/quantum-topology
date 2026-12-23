/-
Dual flags by annihilators and by complementary wedge products.
-/
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Dual flags

The members of the dual flag are the annihilators of the members of the flag.  In terms of wedge
products: for `k + l = m` the wedge of the first `l` vectors of a frame of the dual flag is, up to
a factor, the wedge `u` of the first `k` vectors of a frame of the flag, read as the functional
`v ↦ det (u ∧ v)` on `l`-fold wedge products.

## Main results

* `Checks.DualFlag.isDualFlag_iff_annihilator`: duality by annihilators.
* `Checks.DualFlag.isDualFlag_iff_det`: duality by wedge products.
-/

open Matrix

namespace Checks.DualFlag

open FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The frame of a flag is a basis. -/
theorem isUnit_det_flagFrame (F : Flag K m) : IsUnit (Matrix.of (flagFrame F)).det := by
  show IsUnit (((Quotient.out F : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ).det
  rw [det_transpose]
  exact isUnits_det_units _

/-- The first `k` vectors of a frame span a space of dimension `k`. -/
theorem finrank_span_flagFrame (F : Flag K m) {k : ℕ} (hk : k ≤ m) :
    Module.finrank K (Submodule.span K (flagFrame F '' {i | (i : ℕ) < k})) = k := by
  have hli : LinearIndependent K (flagFrame F) :=
    Matrix.linearIndependent_rows_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_flagFrame F))
  have hrange : flagFrame F '' {i | (i : ℕ) < k} =
      Set.range (flagFrame F ∘ Fin.castLE hk) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, i.2, rfl⟩
  rw [hrange, finrank_span_eq_card (hli.comp _ (Fin.castLE_injective hk)), Fintype.card_fin]

/-- **The members of the dual flag are the annihilators of those of the flag.** -/
theorem isDualFlag_iff_annihilator (F F' : Flag K m) : IsDualFlag F F' ↔
    ∀ k l, k + l = m → ∀ φ : Fin m → K,
      φ ∈ Submodule.span K (flagFrame F' '' {j | (j : ℕ) < l}) ↔
        ∀ v ∈ Submodule.span K (flagFrame F '' {i | (i : ℕ) < k}), v ⬝ᵥ φ = 0 := by
  constructor
  · intro h k l hkl φ
    let B := (1 : Matrix (Fin m) (Fin m) K).toBilin'
    have hB (v w : Fin m → K) : B v w = v ⬝ᵥ w := by
      rw [toBilin'_apply', one_mulVec]
    have hle : Submodule.span K (flagFrame F' '' {j | (j : ℕ) < l}) ≤
        B.orthogonal (Submodule.span K (flagFrame F '' {i | (i : ℕ) < k})) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩ v hv
      show B v _ = 0
      rw [hB]
      refine Submodule.span_induction (p := fun v _ => v ⬝ᵥ flagFrame F' j = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, hi, rfl⟩
        have hi' : (i : ℕ) < k := hi
        have hj' : (j : ℕ) < l := hj
        exact h i j (by omega)
      · exact zero_dotProduct _
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro a x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.BilinForm.finrank_orthogonal
          (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 (by simp)),
        finrank_span_flagFrame F (by omega), finrank_span_flagFrame F' (by omega),
        Module.finrank_fin_fun, ← hkl, Nat.add_sub_cancel_left])
    rw [heq]
    exact forall₂_congr fun v _ => by rw [← hB]
  · intro h i j hij
    exact (h (m - (j + 1)) (j + 1) (by omega) _).1
      (Submodule.subset_span ⟨j, Nat.lt_succ_self _, rfl⟩) _
      (Submodule.subset_span ⟨i, show (i : ℕ) < m - (j + 1) by omega, rfl⟩)

/-- **Duality by wedge products**: `F'` is the dual flag of `F` exactly when for `k + l = m` the
determinant of the first `k` vectors of a frame of `F` and `l` further vectors is a fixed multiple
of the determinant of the values of the first `l` vectors of a frame of `F'` on those. -/
theorem isDualFlag_iff_det (F F' : Flag K m) : IsDualFlag F F' ↔
    ∀ k l, (h : k + l = m) → ∃ c : K, c ≠ 0 ∧ ∀ v : Fin l → Fin m → K,
      (Matrix.of fun i : Fin m => if hi : (i : ℕ) < k then flagFrame F i else
          v ⟨i - k, by omega⟩).det =
        c * (Matrix.of fun i j : Fin l => v i ⬝ᵥ flagFrame F' (j.castLE (by omega))).det := by
  constructor
  · rintro h k l rfl
    have hg : IsUnit (Matrix.of (flagFrame F)).det := isUnit_det_flagFrame F
    let N : Matrix (Fin l) (Fin l) K := Matrix.of fun p j =>
      flagFrame F (Fin.natAdd k p) ⬝ᵥ flagFrame F' (j.castLE (by omega))
    have hzero (i : Fin k) (j : Fin l) :
        flagFrame F (Fin.castAdd l i) ⬝ᵥ flagFrame F' (j.castLE (by omega)) = 0 :=
      h _ _ (by simp only [Fin.val_castAdd, Fin.val_castLE]; omega)
    have hN : N.det ≠ 0 := by
      intro h0
      obtain ⟨x, hx, hNx⟩ := exists_mulVec_eq_zero_iff.2 h0
      have hφ : Matrix.of (flagFrame F) *ᵥ
          ∑ j, x j • flagFrame F' (j.castLE (by omega)) = 0 := by
        ext i
        show flagFrame F i ⬝ᵥ _ = 0
        rw [dotProduct_sum]
        simp only [dotProduct_smul, smul_eq_mul]
        induction i using Fin.addCases with
        | left i => exact Finset.sum_eq_zero fun j _ => by rw [hzero, mul_zero]
        | right p =>
          refine Eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _) (congrFun hNx p)
      have hli := (linearIndependent_rows_of_isUnit ((isUnit_iff_isUnit_det _).2
        (isUnit_det_flagFrame F'))).comp (Fin.castLE (show l ≤ k + l by omega))
          (Fin.castLE_injective _)
      refine hx (funext (Fintype.linearIndependent_iff.1 hli x ?_))
      exact eq_zero_of_mulVec_eq_zero hg.ne_zero hφ
    refine ⟨(Matrix.of (flagFrame F)).det / N.det, div_ne_zero hg.ne_zero hN, fun v => ?_⟩
    let a : Matrix (Fin l) (Fin (k + l)) K := Matrix.of v * (Matrix.of (flagFrame F))⁻¹
    have ha : a * Matrix.of (flagFrame F) = Matrix.of v := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.mul_one]
    have h₁ : (Matrix.of fun i : Fin (k + l) => if hi : (i : ℕ) < k then flagFrame F i else
        v ⟨i - k, by omega⟩).det =
          (a.submatrix id (Fin.natAdd k)).det * (Matrix.of (flagFrame F)).det := by
      let A : Matrix (Fin (k + l)) (Fin (k + l)) K := Matrix.of fun i =>
        if hi : (i : ℕ) < k then Pi.single i 1 else a ⟨i - k, by omega⟩
      have hA : A.submatrix finSumFinEquiv finSumFinEquiv =
          fromBlocks 1 0 (a.submatrix id (Fin.castAdd l)) (a.submatrix id (Fin.natAdd k)) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [A, Pi.single_apply, one_apply, Fin.ext_iff, eq_comm]
        · omega
      have hdet : A.det = (a.submatrix id (Fin.natAdd k)).det := by
        rw [← det_submatrix_equiv_self finSumFinEquiv, hA, det_fromBlocks_zero₁₂, det_one,
          one_mul]
      rw [← hdet, ← det_mul]
      congr 1
      refine funext fun i => ?_
      show (if hi : (i : ℕ) < k then flagFrame F i else v ⟨i - k, by omega⟩) =
        (if hi : (i : ℕ) < k then Pi.single i 1 else a ⟨i - k, by omega⟩) ᵥ*
          Matrix.of (flagFrame F)
      split_ifs with hi
      · exact (single_one_vecMul i _).symm
      · exact (congrFun ha _).symm
    have h₂ : (Matrix.of fun i j : Fin l => v i ⬝ᵥ flagFrame F' (j.castLE (by omega))).det =
        (a.submatrix id (Fin.natAdd k)).det * N.det := by
      rw [← det_mul]
      congr 1
      ext i j
      have hv : v i = a i ᵥ* Matrix.of (flagFrame F) := (congrFun ha i).symm
      rw [of_apply, hv, ← dotProduct_mulVec, dotProduct, Fin.sum_univ_add,
        Finset.sum_eq_zero, zero_add]
      · rfl
      · exact fun p _ => mul_eq_zero_of_right _ (hzero p j)
    rw [h₁, h₂]
    field_simp
  · intro h i j hij
    obtain ⟨c, hc, hv⟩ := h (m - (j + 1)) (j + 1) (by omega)
    let d : Matrix (Fin m) (Fin m) K := ((Matrix.of (flagFrame F'))⁻¹)ᵀ
    have hd (a b : Fin m) : d a ⬝ᵥ flagFrame F' b = (1 : Matrix (Fin m) (Fin m) K) a b := by
      have : d * (Matrix.of (flagFrame F'))ᵀ = 1 := by
        rw [← transpose_mul, mul_nonsing_inv _ (isUnit_det_flagFrame F'), transpose_one]
      rw [← this]
      rfl
    have hj : (j : ℕ) + 1 ≤ m := j.2
    let w : Fin (j + 1) → Fin m → K := fun a =>
      if (a : ℕ) = j then flagFrame F i else d (a.castLE hj)
    have hleft : (Matrix.of fun p : Fin m => if hp : (p : ℕ) < m - (j + 1) then flagFrame F p else
        w ⟨p - (m - (j + 1)), by omega⟩).det = 0 := by
      refine det_zero_of_row_eq (i := i) (j := ⟨m - 1, by omega⟩)
        (fun e => by have : (i : ℕ) = m - 1 := congrArg Fin.val e; omega) ?_
      show (if hi : (i : ℕ) < m - (j + 1) then flagFrame F i else w _) =
        if hi : m - 1 < m - ((j : ℕ) + 1) then flagFrame F _ else w _
      rw [dif_pos (by omega), dif_neg (by omega)]
      exact (if_pos (show m - 1 - (m - ((j : ℕ) + 1)) = j by omega)).symm
    have hright : (Matrix.of fun a b : Fin (j + 1) =>
        w a ⬝ᵥ flagFrame F' (b.castLE hj)).det = flagFrame F i ⬝ᵥ flagFrame F' j := by
      have hwd (a : Fin (j + 1)) (ha : (a : ℕ) ≠ j) (b : Fin (j + 1)) :
          w a ⬝ᵥ flagFrame F' (b.castLE hj) = if a = b then 1 else 0 := by
        rw [show w a = d (a.castLE hj) from if_neg ha, hd, one_apply]
        simp only [Fin.castLE_inj]
      rw [det_of_isLowerTriangular, Fin.prod_univ_castSucc, Finset.prod_eq_one, one_mul]
      · rw [of_apply, show w (Fin.last j) = flagFrame F i from if_pos rfl]
        rfl
      · exact fun a _ => (hwd _ a.2.ne _).trans (if_pos rfl)
      · intro a b hab
        have hab : a < b := hab
        exact (hwd a (by omega) b).trans (if_neg hab.ne)
    have := hv w
    rw [hleft, hright] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hc

end Checks.DualFlag
