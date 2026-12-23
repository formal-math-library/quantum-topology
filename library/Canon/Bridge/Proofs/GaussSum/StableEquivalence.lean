/-
Stable equivalence of symmetric integer matrices with isometric discriminant forms.
-/
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Congruence
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Stable equivalence of symmetric integer matrices

Two nonsingular symmetric integer matrices `A` and `A'` with isometric discriminant pairings
become congruent after a unimodular block is added to each of them.  An isometry, lifted to an
integer matrix `P` with `P A = A' Q`, gives a symmetric integer `S` with `Qᵀ P + A S = 1`; then
`[[A', P], [Pᵀ, -S]]` is unimodular, and its sum with `A` splits off `A'`.

## Main results

* `Matrix.matrixCongruent_fromBlocks_of_mul_eq`: the splitting.
* `Matrix.exists_unimodular_congruent_of_dualPairing`: stable equivalence.
-/

open scoped Matrix
open Canon

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- If `P A = A' Q` and `Qᵀ P + A S = 1`, the block sum of `A` and `[[A', P], [Pᵀ, -S]]` is
congruent to the block sum of `A'` and `[[A + Qᵀ A' Q, Qᵀ P], [Pᵀ Q, -S]]`. -/
theorem matrixCongruent_fromBlocks_of_mul_eq {R : Type*} [CommRing R] {A : Matrix m m R}
    {A' : Matrix n n R} {S : Matrix m m R} {P Q : Matrix n m R} (hA : A.IsSymm) (hA' : A'.IsSymm)
    (hS : S.IsSymm) (hPA : P * A = A' * Q) (hQS : Qᵀ * P + A * S = 1) :
    MatrixCongruent (fromBlocks A 0 0 (fromBlocks A' P Pᵀ (-S)))
      (fromBlocks A' 0 0 (fromBlocks (A + Qᵀ * A' * Q) (Qᵀ * P) (Pᵀ * Q) (-S))) := by
  have hAP : A * Pᵀ = Qᵀ * A' := by
    rw [← hA.eq, ← transpose_mul, hPA, transpose_mul, hA'.eq]
  have hSA : S * A = 1 - Pᵀ * Q := by
    rw [eq_sub_iff_add_eq', ← transpose_one, ← hQS]
    simp [transpose_mul, hA.eq, hS.eq]
  have hPQA : P * Qᵀ * A' = P * A * Pᵀ := by rw [Matrix.mul_assoc, ← hAP, Matrix.mul_assoc]
  have h1 : A' * (1 - Q * Pᵀ) + P * (A * Pᵀ) = A' := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc A', ← hPA, Matrix.mul_assoc,
      sub_add_cancel]
  have h2 : Pᵀ * (1 - Q * Pᵀ) + -S * (A * Pᵀ) = 0 := by
    rw [Matrix.neg_mul, ← Matrix.mul_assoc S, hSA, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_neg_eq_zero]
  -- the columns of the new basis: the image of `A'`, then its orthogonal complement
  let T : Matrix (m ⊕ (n ⊕ m)) (n ⊕ (m ⊕ m)) R :=
    fromBlocks (-Pᵀ) (fromCols 1 0) (fromRows (1 - Q * Pᵀ) (A * Pᵀ)) (fromBlocks Q 0 0 1)
  let T' : Matrix (n ⊕ (m ⊕ m)) (m ⊕ (n ⊕ m)) R :=
    fromBlocks (-Q) (fromCols 1 0) (fromRows (1 - Pᵀ * Q) (A * Pᵀ * Q))
      (fromBlocks Pᵀ 0 (-(A * Pᵀ)) 1)
  have hl : T * T' = 1 := by
    simp only [T, T', fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows,
      fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add]
    ext (i | i | i) (j | j | j) <;>
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_apply, fromBlocks]
  have hr : T' * T = 1 := by
    simp only [T, T', fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows,
      fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add]
    ext (i | i | i) (j | j | j) <;>
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_apply, fromBlocks]
  refine ⟨T, T', hl, hr, ?_⟩
  have hBT : fromBlocks A 0 0 (fromBlocks A' P Pᵀ (-S)) * T =
      fromBlocks (-(A * Pᵀ)) (fromCols A 0) (fromRows A' 0)
        (fromBlocks (A' * Q) P (Pᵀ * Q) (-S)) := by
    simp only [T, fromBlocks_multiply, mul_fromCols, fromBlocks_mul_fromRows, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add, neg_zero, h1, h2]
  rw [Matrix.mul_assoc, hBT]
  simp only [T, fromBlocks_transpose, transpose_fromCols, transpose_fromRows, transpose_neg,
    transpose_transpose, transpose_one, transpose_zero, transpose_sub, transpose_mul, hA.eq,
    fromBlocks_multiply, fromCols_mul_fromRows, fromRows_mul, mul_fromCols, fromCols_mul_fromBlocks,
    fromBlocks_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.sub_mul]
  congr 1
  · rw [hPQA, Matrix.mul_assoc P A]
    abel
  · have e1 : P * Qᵀ * (A' * Q) = P * A * (Pᵀ * Q) := by
      rw [← Matrix.mul_assoc, hPQA]
      simp only [Matrix.mul_assoc]
    have e2 : P * Qᵀ * P + P * A * S = P := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hQS, Matrix.mul_one]
    rw [e1, sub_add_cancel, show P - P * Qᵀ * P + -(P * A * S) = 0 by
      rw [← sub_eq_add_neg, sub_sub, e2, sub_self], hPA]
    ext i (j | j) <;> simp
  · rw [hAP]
    exact neg_add_cancel _
  · ext (i | i) (j | j) <;> simp [Matrix.mul_assoc, fromBlocks]

omit [DecidableEq m] in
/-- The rational matrix of a product of integer matrices. -/
theorem map_intCast_mul_rat {l p : Type*} (M : Matrix l m ℤ) (N : Matrix m p ℤ) :
    (M * N).map (Int.cast : ℤ → ℚ) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

/-- Congruent integer matrices are congruent by a square matrix with determinant `±1`, after
relabelling. -/
theorem exists_isUnit_submatrix_eq_of_matrixCongruent {A : Matrix m m ℤ} {B : Matrix n n ℤ}
    (h : MatrixCongruent A B) :
    ∃ (e : m ≃ n) (M : Matrix m m ℤ), IsUnit M.det ∧ B.submatrix e e = M * A * Mᵀ := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  let e : m ≃ n := Fintype.equivOfCardEq <| by
    simpa using (Matrix.toLin'OfInv hQP hPQ).finrank_eq.symm
  refine ⟨e, (P.submatrix id e)ᵀ, ?_, ?_⟩
  · rw [det_transpose]
    refine IsUnit.of_mul_eq_one (Q.submatrix e id).det ?_
    rw [← det_mul, submatrix_mul_equiv, hPQ, submatrix_id_id, det_one]
  · rw [transpose_transpose, submatrix_mul _ _ e id e Function.bijective_id,
      submatrix_mul _ _ e id id Function.bijective_id, ← transpose_submatrix, submatrix_id_id]

/-- Congruent integer matrices have determinants with the same absolute value. -/
theorem natAbs_det_eq_of_matrixCongruent {A : Matrix m m ℤ} {B : Matrix n n ℤ}
    (h : MatrixCongruent A B) : B.det.natAbs = A.det.natAbs := by
  obtain ⟨e, M, hM, he⟩ := exists_isUnit_submatrix_eq_of_matrixCongruent h
  rw [← det_submatrix_equiv_self e, he, det_mul, det_mul, det_transpose, Int.natAbs_mul,
    Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hM, one_mul, mul_one]

/-- **Stable equivalence.**  Let `A` and `A'` be nonsingular symmetric integer matrices with
determinants of the same absolute value, and let the integer matrix `P` induce an isometry of
their discriminant pairings: it carries the image of `A` into that of `A'`, and `A⁻¹ - Pᵀ A'⁻¹ P`
is integral.  Then `A` and `A'` become congruent after adding unimodular blocks. -/
theorem exists_unimodular_congruent_of_dualPairing {A : Matrix m m ℤ} {A' : Matrix n n ℤ}
    {P : Matrix n m ℤ} (hA : A.IsSymm) (hA' : A'.IsSymm) (hA0 : A.det ≠ 0) (hA'0 : A'.det ≠ 0)
    (hdet : A.det.natAbs = A'.det.natAbs)
    (hP : ∀ j, ∃ q, A' *ᵥ q = P *ᵥ fun i => A i j)
    (hform : ∀ i j, ∃ s : ℤ, dualPairing A (Pi.single i 1) (Pi.single j 1) -
      dualPairing A' (fun k => P k i) (fun k => P k j) = s) :
    ∃ (U : Matrix (n ⊕ m) (n ⊕ m) ℤ) (W : Matrix (m ⊕ m) (m ⊕ m) ℤ),
      U.IsSymm ∧ W.IsSymm ∧ IsUnit U.det ∧ IsUnit W.det ∧
        MatrixCongruent (fromBlocks A 0 0 U) (fromBlocks A' 0 0 W) := by
  choose q hq using hP
  choose s hs using hform
  set Q : Matrix n m ℤ := of fun k j => q j k
  set S : Matrix m m ℤ := of s
  have hPA : P * A = A' * Q := by
    ext k j
    exact (congrFun (hq j) k).symm
  have hS : S.IsSymm := IsSymm.ext fun i j => Int.cast_injective (α := ℚ) <| by
    show ((s j i : ℤ) : ℚ) = s i j
    rw [← hs, ← hs, dualPairing_comm hA, dualPairing_comm hA']
  have hSq : S.map (Int.cast : ℤ → ℚ) = (A.map (Int.cast : ℤ → ℚ))⁻¹ -
      (P.map (Int.cast : ℤ → ℚ))ᵀ * (A'.map (Int.cast : ℤ → ℚ))⁻¹ * P.map Int.cast := by
    ext i j
    show ((s i j : ℤ) : ℚ) = _
    rw [← hs, Matrix.sub_apply, Matrix.mul_assoc]
    simp only [dualPairing, ratVec, mul_apply, dotProduct, mulVec, transpose_apply, map_apply,
      Finset.mul_sum, Pi.single_apply]
    simp
  have hQS : Qᵀ * P + A * S = 1 := by
    refine map_injective (Int.cast_injective (α := ℚ)) ?_
    have hu := isUnit_det_map hA0
    have hu' := isUnit_det_map hA'0
    have hQ : (Qᵀ).map (Int.cast : ℤ → ℚ) = A.map Int.cast * (P.map Int.cast)ᵀ *
        (A'.map (Int.cast : ℤ → ℚ))⁻¹ := by
      have h := congrArg (fun M => (Matrix.map M (Int.cast : ℤ → ℚ))ᵀ) hPA
      rw [map_intCast_mul_rat, map_intCast_mul_rat, transpose_mul, transpose_mul,
        (hA.map (Int.cast : ℤ → ℚ)).eq,
        (hA'.map (Int.cast : ℤ → ℚ)).eq] at h
      rw [h, mul_nonsing_inv_cancel_right _ _ hu', transpose_map]
    show (Qᵀ * P + A * S).map (Int.cast : ℤ → ℚ) = (1 : Matrix m m ℤ).map (Int.cast : ℤ → ℚ)
    rw [Matrix.map_add _ Int.cast_add, map_intCast_mul_rat, map_intCast_mul_rat, hQ, hSq,
      Matrix.mul_sub, mul_nonsing_inv _ hu,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
    simp only [Matrix.mul_assoc]
    abel
  have hU : IsUnit (fromBlocks A' P Pᵀ (-S)).det := by
    have h : fromBlocks A' P Pᵀ (-S) * fromBlocks 1 Q 0 (-A) = fromBlocks A' 0 Pᵀ 1 := by
      rw [fromBlocks_multiply]
      congr 1
      · simp
      · rw [Matrix.mul_neg, hPA, add_neg_cancel]
      · simp
      · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← transpose_one, ← hQS]
        simp [transpose_mul, hA.eq, hS.eq]
    have h := congrArg (fun M => Int.natAbs (det M)) h
    simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul, mul_one,
      det_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow] at h
    rw [Int.isUnit_iff_natAbs_eq]
    exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.2 hA0) (by rw [one_mul, h, hdet])
  have hc := matrixCongruent_fromBlocks_of_mul_eq hA hA' hS hPA hQS
  refine ⟨_, _, IsSymm.fromBlocks hA' rfl hS.neg, IsSymm.fromBlocks ?_ ?_ hS.neg, hU, ?_, hc⟩
  · exact hA.add (by
      show (Qᵀ * A' * Q)ᵀ = _
      rw [transpose_mul, transpose_mul, transpose_transpose, hA'.eq, Matrix.mul_assoc])
  · rw [transpose_mul, transpose_transpose]
  · have h := natAbs_det_eq_of_matrixCongruent hc
    rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, Int.natAbs_mul, Int.natAbs_mul,
      Int.isUnit_iff_natAbs_eq.1 hU, mul_one, hdet] at h
    rw [Int.isUnit_iff_natAbs_eq]
    exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.2 hA'0) (by rw [h, mul_one])

end Matrix
