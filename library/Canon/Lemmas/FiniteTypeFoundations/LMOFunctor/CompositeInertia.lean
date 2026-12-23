import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CompositeSignature
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeValue
import Canon.Lemmas.Inertia.Reindex

/-!
# The signature factor of a composite

The linking matrix of the link of a composite has the inertia of the two parts and one positive
and one negative eigenvalue for each clasp, so its signature factor is the product of those of the
parts and the normalising factor of the clasps.

## Main results

* `CompositeKernel.signatureFactor_composite`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix StrandChord

namespace CompositeKernel

variable {g k l : ℕ}

/-- The link of a composite: the links of the parts, then the new circles of one and of the other
part. -/
def sortLink (g k l : ℕ) :
    (Fin l ⊕ Fin k) ⊕ (Fin g ⊕ Fin g) ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l) where
  toFun := Sum.elim (Sum.inr ∘ Sum.swap) (Sum.elim (fun i => Sum.inl (0, i)) fun i => Sum.inl (1, i))
  invFun := Sum.elim (fun p => if p.1 = 0 then Sum.inr (Sum.inl p.2) else Sum.inr (Sum.inr p.2))
    (Sum.inl ∘ Sum.swap)
  left_inv := by rintro ((b | a) | (i | i)) <;> simp
  right_inv := by
    rintro (⟨r, i⟩ | (a | b))
    · fin_cases r <;> simp
    · rfl
    · rfl

/-- The matrix along the link in this order. -/
theorem linkMatrix_submatrix_sortLink (LK : Matrix (Fin k) (Fin k) ℚ)
    (BK : Matrix (Fin k) (Fin g) ℚ) (UM : Matrix (Fin g) (Fin g) ℚ)
    (LJ : Matrix (Fin l) (Fin l) ℚ) (BJ : Matrix (Fin l) (Fin g) ℚ)
    (UN : Matrix (Fin g) (Fin g) ℚ) :
    (linkMatrix LK BK UM LJ BJ UN).submatrix (sortLink g k l) (sortLink g k l) =
      fromBlocks (fromBlocks LJ 0 0 LK) (fromBlocks BJ 0 0 BK) (fromBlocks BJ 0 0 BK)ᵀ
        (fromBlocks UN (-1) (-1) UM) := by
  ext x y
  rcases x with (b | a) | (i | i) <;> rcases y with (b' | a') | (j | j) <;>
    simp [sortLink, CompositeIntegral.matrix, pairBothMatrix, TKernel.genusClasp,
      TKernel.genusMinus, TKernel.genusPlus, TKernel.claspMatrix, blockDiagonal_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm] <;>
    split_ifs <;> simp_all

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {LkM : Matrix (Fin k) (Fin k) ℤ}
  {LkN : Matrix (Fin l) (Fin l) ℤ}

/-- **The signature factor of a composite.** -/
theorem signatureFactor_composite {n : ℕ} (Lk : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l))
    {BK : Matrix (Fin k) (Fin g) ℚ} {UM : Matrix (Fin g) (Fin g) ℚ}
    {BJ : Matrix (Fin l) (Fin g) ℚ} {UN : Matrix (Fin g) (Fin g) ℚ}
    (hLk : Lk.map ((↑) : ℤ → ℚ) = (linkMatrix (LkM.map (↑)) BK UM (LkN.map (↑)) BJ UN).submatrix
      e e)
    (hM : LkM.IsSymm) (hN : LkN.IsSymm) (hUN : UN.IsSymm)
    (hMdet : (LkM.map ((↑) : ℤ → ℚ)).det ≠ 0) (hNdet : (LkN.map ((↑) : ℤ → ℚ)).det ≠ 0)
    (hUM : UM - BKᵀ * (LkM.map ((↑) : ℤ → ℚ))⁻¹ * BK = 0) :
    signatureFactor Φ Lk = signatureFactor Φ LkM * signatureFactor Φ LkN *
      (Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1))) ^ g := by
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  have hcast : ∀ {m : ℕ} (L : Matrix (Fin m) (Fin m) ℤ),
      L.map ((↑) : ℤ → ℝ) = (L.map ((↑) : ℤ → ℚ)).map φ := fun L => by
    ext; simp [φ]
  have hherm : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}, A.IsSymm → (A.map φ).IsHermitian :=
    fun {m A} h => by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, h.eq]
  have hdet : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}, A.det ≠ 0 → IsUnit (A.map φ).det :=
    fun {m A} h => by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (isUnit_iff_ne_zero.mpr h).map φ
  have hG : UM.map φ = (BK.map φ)ᵀ * ((LkM.map ((↑) : ℤ → ℚ)).map φ)⁻¹ * BK.map φ := by
    have hinv : ((LkM.map ((↑) : ℤ → ℚ)).map φ)⁻¹ = (LkM.map ((↑) : ℤ → ℚ))⁻¹.map φ :=
      inv_eq_right_inv (by
        rw [← Matrix.map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet),
          Matrix.map_one _ (map_zero φ) (map_one φ)])
    rw [hinv, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← sub_eq_zero.mp hUM]
  have hMq : (LkM.map ((↑) : ℤ → ℚ)).IsSymm := by rw [IsSymm, ← transpose_map, hM.eq]
  have hNq : (LkN.map ((↑) : ℤ → ℚ)).IsSymm := by rw [IsSymm, ← transpose_map, hN.eq]
  obtain ⟨hp, hn⟩ := inertia_composite (hherm hNq) (hherm hMq) (hdet hNdet) (hdet hMdet)
    (BJ.map φ) (BK.map φ) (hherm hUN) hG
  have hB : (Lk.map ((↑) : ℤ → ℝ)).submatrix ((sortLink g k l).trans e.symm)
      ((sortLink g k l).trans e.symm) =
      fromBlocks (fromBlocks ((LkN.map ((↑) : ℤ → ℚ)).map φ) 0 0 ((LkM.map ((↑) : ℤ → ℚ)).map φ))
        (fromBlocks (BJ.map φ) 0 0 (BK.map φ)) (fromBlocks (BJ.map φ) 0 0 (BK.map φ))ᵀ
        (fromBlocks (UN.map φ) (-1) (-1) (UM.map φ)) := by
    rw [hcast, hLk, submatrix_map, submatrix_submatrix]
    have : (e ∘ ((sortLink g k l).trans e.symm)) = sortLink g k l := funext fun x => by simp
    rw [this, linkMatrix_submatrix_sortLink, fromBlocks_map, fromBlocks_map, fromBlocks_map,
      fromBlocks_map, transpose_map, fromBlocks_map]
    simp [Matrix.map_neg, Matrix.map_one, map_zero, Matrix.map_zero]
  have hp' := Matrix.posInertia_submatrix_equiv ((sortLink g k l).trans e.symm)
    (Lk.map ((↑) : ℤ → ℝ))
  have hn' := Matrix.negInertia_submatrix_equiv ((sortLink g k l).trans e.symm)
    (Lk.map ((↑) : ℤ → ℝ))
  rw [hB, hp] at hp'
  rw [hB, hn] at hn'
  rw [signatureFactor, signatureFactor, signatureFactor, ← hp', ← hn', hcast LkM, hcast LkN,
    Fintype.card_fin, mul_pow]
  ring

end CompositeKernel

end FiniteTypeFoundations

end
