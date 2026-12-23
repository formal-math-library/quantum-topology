import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integer forms that are standard symplectic on a generating family

Let `A = S - Sᵀ` be the antisymmetrisation of a square integer matrix `S` of size `r`, and let
`2 g` vectors of `ℤ ^ r` generate `ℤ ^ r`. If the form `A` takes on these vectors the values of
the standard symplectic form, up to a sign `ε k` on the `k`-th hyperbolic pair, then `r = 2 g`
and `det A = 1`.

## Main results

* `Matrix.det_fromBlocks_zero_diagonal_neg_diagonal_zero`: the block matrix `(0, E; -E, 0)` with
  `E` diagonal of square one has determinant `1`.
* `Matrix.det_sub_transpose_eq_one_of_symplectic`: the statement above.
-/

namespace Matrix

/-- The block matrix `(0, E; -E, 0)`, for a diagonal matrix `E` whose entries have square `1`,
has determinant `1`. -/
theorem det_fromBlocks_zero_diagonal_neg_diagonal_zero {l R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] (ε : l → R) (hε : ∀ k, ε k * ε k = 1) :
    (fromBlocks 0 (diagonal ε) (-diagonal ε) 0 : Matrix (l ⊕ l) (l ⊕ l) R).det = 1 := by
  have h : (fromBlocks 0 (diagonal ε) (-diagonal ε) 0 : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (diagonal ε) 0 0 (diagonal ε) * -(J l R) := by
    rw [J, fromBlocks_neg, fromBlocks_multiply]
    simp
  rw [h, det_mul, SymplecticGroup.det_eq_one (SymplecticGroup.neg_mem (SymplecticGroup.J_mem l R)),
    mul_one, det_fromBlocks_zero₁₂, det_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => hε k

/-- Let `S` be a square integer matrix of size `r` and let the `2 g` columns of `P` generate
`ℤ ^ r`. If the antisymmetric form `S - Sᵀ` takes on these columns the values of the standard
symplectic form, with a sign `ε k` on the `k`-th hyperbolic pair, then `r = 2 g` and
`S - Sᵀ` has determinant `1`. -/
theorem det_sub_transpose_eq_one_of_symplectic {r g : ℕ} (S : Matrix (Fin r) (Fin r) ℤ)
    (P : Matrix (Fin r) (Fin g ⊕ Fin g) ℤ) (hP : Function.Surjective P.mulVec)
    (ε : Fin g → ℤ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (hJ : P.transpose * (S - S.transpose) * P =
      Matrix.fromBlocks 0 (Matrix.diagonal ε) (-Matrix.diagonal ε) 0) :
    r = 2 * g ∧ (S - S.transpose).det = 1 := by
  have hε' : ∀ k, ε k * ε k = 1 := fun k => by rcases hε k with h | h <;> simp [h]
  have hdet := det_fromBlocks_zero_diagonal_neg_diagonal_zero ε hε'
  -- the generating family is free, because the form is nondegenerate on it
  have hinj : Function.Injective P.mulVec := by
    intro v w hvw
    have h1 : (fromBlocks 0 (diagonal ε) (-diagonal ε) 0 : Matrix _ _ ℤ).mulVec v =
        (fromBlocks 0 (diagonal ε) (-diagonal ε) 0 : Matrix _ _ ℤ).mulVec w := by
      simp only [← hJ, ← mulVec_mulVec, hvw]
    refine mulVec_injective_of_isUnit ?_ h1
    rw [isUnit_iff_isUnit_det, hdet]
    exact isUnit_one
  -- hence the ranks agree
  have hr : r = 2 * g := by
    have e : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
      LinearEquiv.ofBijective P.mulVecLin ⟨hinj, hP⟩
    have h2 := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at h2
    omega
  refine ⟨hr, ?_⟩
  -- reindex the family to a square matrix and take determinants
  have hc : Fintype.card (Fin g ⊕ Fin g) = Fintype.card (Fin r) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let e : Fin g ⊕ Fin g ≃ Fin r := Fintype.equivOfCardEq hc
  have hQ : (P.submatrix id e.symm).transpose * (S - S.transpose) * P.submatrix id e.symm =
      (fromBlocks 0 (diagonal ε) (-diagonal ε) 0 : Matrix _ _ ℤ).submatrix e.symm e.symm := by
    rw [← hJ]
    ext i j
    simp [Matrix.mul_apply]
  have h3 := congrArg det hQ
  rw [det_mul, det_mul, det_transpose, det_submatrix_equiv_self, hdet] at h3
  have h4 : (P.submatrix id e.symm).det * (P.submatrix id e.symm).det *
      (S - S.transpose).det = 1 := by
    rw [← h3]
    ring
  have h5 : 0 ≤ (P.submatrix id e.symm).det * (P.submatrix id e.symm).det := mul_self_nonneg _
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with h6 | h6
  · rw [h6, one_mul] at h4
    exact h4
  · rw [h6] at h5
    omega

end Matrix
