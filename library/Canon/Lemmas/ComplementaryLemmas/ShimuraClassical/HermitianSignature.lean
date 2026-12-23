import Mathlib.Analysis.Matrix.Spectrum

/-!
# The signature of an invertible hermitian matrix

An invertible hermitian matrix is `Sᴴ I_{r,s} S` for an invertible `S`, where `I_{r,s}` is the
diagonal matrix with `r` entries `1` and `s` entries `-1`.
-/

open Matrix

namespace ComplementaryLemmas.ShimuraClassical

/-- An invertible hermitian matrix is `Sᴴ I_{r,s} S` for an invertible matrix `S`. -/
theorem exists_signature {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : P.IsHermitian) (hu : IsUnit P) :
    ∃ (r s : ℕ) (S : Matrix (Fin r ⊕ Fin s) n ℂ) (T : Matrix n (Fin r ⊕ Fin s) ℂ),
      S * T = 1 ∧ T * S = 1 ∧ P = Sᴴ * diagonal (Sum.elim 1 (-1)) * S := by
  classical
  let l := hP.eigenvalues
  have hl : ∀ i, l i ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [hP.det_eq_prod_eigenvalues, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at h
    exact fun i h0 => h i (Finset.mem_univ i) (by simp [l] at h0; simp [h0])
  let e : Fin (Fintype.card {i // 0 < l i}) ⊕ Fin (Fintype.card {i // ¬ 0 < l i}) ≃ n :=
    (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans (Equiv.sumCompl _)
  let w : n → ℂ := fun i => (Real.sqrt |l i| : ℝ)
  have hw : ∀ i, w i ≠ 0 := fun i => by simp [w, hl i]
  let U : Matrix n n ℂ := hP.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hP.eigenvectorUnitary.2
  have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.2
  have hd : diagonal w * diagonal w⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => mul_inv_cancel₀ (hw i))
  have hd' : diagonal w⁻¹ * diagonal w = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => inv_mul_cancel₀ (hw i))
  refine ⟨_, _, (diagonal w * Uᴴ).submatrix e id, (U * diagonal w⁻¹).submatrix id e, ?_, ?_, ?_⟩
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul, hd, submatrix_one_equiv]
  · rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Uᴴ,
      hd', Matrix.one_mul, hU, submatrix_id_id]
  · let σ : n → ℂ := fun i => if 0 < l i then 1 else -1
    have hσ : diagonal (Sum.elim 1 (-1)) = (diagonal σ).submatrix e e := by
      rw [submatrix_diagonal_equiv]
      congr 1
      funext i
      rcases i with i | i
      · exact (if_pos ((Fintype.equivFin {i // 0 < l i}).symm i).2).symm
      · exact (if_neg ((Fintype.equivFin {i // ¬ 0 < l i}).symm i).2).symm
    have h1 : (diagonal w)ᴴ = diagonal w := by
      rw [diagonal_conjTranspose]
      exact congrArg _ (funext fun i => Complex.conj_ofReal _)
    have h2 : diagonal w * diagonal σ * diagonal w = diagonal (RCLike.ofReal ∘ l) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      have h3 : w i * w i = (|l i| : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
      rw [mul_right_comm, h3]
      rcases lt_or_ge 0 (l i) with h | h
      · simp [σ, h, abs_of_pos h]
      · simp [σ, h.not_gt, abs_of_nonpos h]
    rw [hσ, conjTranspose_submatrix, conjTranspose_mul, conjTranspose_conjTranspose, h1,
      ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective,
      submatrix_id_id]
    have h4 : P = U * diagonal (RCLike.ofReal ∘ l) * Uᴴ := hP.spectral_theorem
    rw [h4, ← h2]
    simp only [Matrix.mul_assoc]

end ComplementaryLemmas.ShimuraClassical
