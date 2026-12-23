import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Comp
import Mathlib.Algebra.Ring.Parity

/-!
# The transposed map of two-term free complexes

The transpose of a complex `R^n₀ → R^n₁`, again placed in degrees `0` and `1`, is `R^n₁ → R^n₀`,
and its determinant line is that of the complex. Accordingly the transpose of a quasi-isomorphism
has the inverse determinant.

## Main statements

* `DetCohomology.TwoTerm.Hom.IsQuis.transpose`.
* `DetCohomology.TwoTerm.Hom.det_transpose_mul`.
-/

open Matrix Equiv

namespace DetCohomology

universe u

variable {R : Type u} [CommRing R]

/-- The exchange of two adjacent blocks has sign `(-1) ^ (a * b)`. -/
theorem numberedDet_sumComm {a b c d N : ℕ} (h : a + b = N) (h' : b + a = N) (k : c + d = N)
    (k' : d + c = N) (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) R) :
    numberedDet (numbering₂ h') (numbering₂ k') (M.submatrix (sumComm _ _) (sumComm _ _)) =
      (-1) ^ (a * b) * (-1) ^ (c * d) * numberedDet (numbering₂ h) (numbering₂ k) M := by
  have key : ∀ {a b : ℕ} (h : a + b = N) (h' : b + a = N),
      ∃ π : Perm (Fin N), (sumComm (Fin b) (Fin a)).trans (numbering₂ h) =
        (numbering₂ h').trans π ∧ Perm.sign π = (-1) ^ (a * b) := by
    intro a b h h'
    refine ⟨swapBlocks (a := 0) (b := b) (c := a) (by omega) (by omega),
      Equiv.ext fun x => ?_, by rw [sign_swapBlocks, Nat.mul_comm]⟩
    obtain x | x := x
    · have hx : numbering₂ h' (.inl x) = numbering₃ (a := 0) (b := b) (c := a) (N := N) (by omega)
          (.inl (.inr x)) := by
        ext
        simp [numbering₂, numbering₃]
      rw [Equiv.trans_apply, Equiv.trans_apply, hx, swapBlocks, Equiv.trans_apply,
        Equiv.symm_apply_apply]
      ext
      simp [numbering₂, numbering₃, swap₂₃]
    · have hx : numbering₂ h' (.inr x) = numbering₃ (a := 0) (b := b) (c := a) (N := N) (by omega)
          (.inr x) := by
        ext
        simp [numbering₂, numbering₃]
      rw [Equiv.trans_apply, Equiv.trans_apply, hx, swapBlocks, Equiv.trans_apply,
        Equiv.symm_apply_apply]
      ext
      simp [numbering₂, numbering₃, swap₂₃]
  obtain ⟨π, hπ, hs⟩ := key h h'
  obtain ⟨ρ, hρ, hs'⟩ := key k k'
  have e := numberedDet_submatrix (numbering₂ h) (numbering₂ k) (sumComm (Fin b) (Fin a))
    (sumComm (Fin d) (Fin c)) M
  rw [hπ, hρ, numberedDet_trans_left, numberedDet_trans_right, hs, hs'] at e
  rw [← e]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← mul_assoc]
  rw [show (-1 : R) ^ (a * b) * (-1) ^ (c * d) * (-1) ^ (a * b) * (-1) ^ (c * d) =
    ((-1) * (-1)) ^ (a * b) * ((-1) * (-1)) ^ (c * d) by rw [mul_pow, mul_pow]; ring]
  simp

/-- The numbered determinant of the transpose. -/
theorem numberedDet_transpose {ι κ : Type*} {N : ℕ} (e : ι ≃ Fin N) (e' : κ ≃ Fin N)
    (M : Matrix ι κ R) : numberedDet e' e Mᵀ = numberedDet e e' M := by
  rw [numberedDet, numberedDet, ← det_transpose (M.submatrix e.symm e'.symm), transpose_submatrix]

/-- Changing the sign of the second block is an involution. -/
theorem fromBlocks_signs_mul_self (a b : ℕ) :
    fromBlocks (1 : Matrix (Fin a) (Fin a) R) 0 0 (-1 : Matrix (Fin b) (Fin b) R) *
      fromBlocks 1 0 0 (-1) = 1 := by
  rw [fromBlocks_multiply]
  simp

namespace TwoTerm

/-- The transposed complex. -/
abbrev transpose (C : TwoTerm R) : TwoTerm R := ⟨C.rk₁, C.rk₀, C.dᵀ⟩

namespace Hom

variable {C D : TwoTerm R}

/-- The transposed map. -/
abbrev transpose (f : Hom C D) : Hom D.transpose C.transpose :=
  ⟨f.f₁ᵀ, f.f₀ᵀ, by rw [← transpose_mul, ← transpose_mul, f.comm]⟩

/-- The splitting of the transposed map read from the inverse block matrix. -/
theorem exists_splitting_transpose {f : Hom C D} (s : Splitting f) :
    ∃ w : Splitting f.transpose, f.transpose.block w.u w.v =
      fromBlocks 1 0 0 (-1) * (s.invᵀ.submatrix (sumComm _ _) (sumComm _ _)) *
        fromBlocks 1 0 0 (-1) := by
  obtain ⟨r, t, p, q, hN⟩ : ∃ r t p q, s.inv = fromBlocks r t p q :=
    ⟨_, _, _, _, (fromBlocks_toBlocks s.inv).symm⟩
  have h₁ := congrArg (f.coneMap * ·) s.block_mul_inv
  simp only [← Matrix.mul_assoc, coneMap_mul_block, s.section_eq, hN, fromCols_mul_fromBlocks,
    Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_one] at h₁
  rw [coneMap, fromCols_ext_iff] at h₁
  obtain ⟨hp, hq⟩ := h₁
  have h₂ := s.inv_mul_block
  rw [hN, block, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h₂
  have e : f.transpose.block (-tᵀ) rᵀ =
      fromBlocks 1 0 0 (-1) * (s.invᵀ.submatrix (sumComm _ _) (sumComm _ _)) *
        fromBlocks 1 0 0 (-1) := by
    rw [hN, fromBlocks_transpose, show (fromBlocks rᵀ pᵀ tᵀ qᵀ).submatrix
      (sumComm (Fin C.rk₁) (Fin D.rk₀)) (sumComm (Fin D.rk₁) (Fin C.rk₀)) =
        fromBlocks qᵀ tᵀ pᵀ rᵀ by ext (i | i) (j | j) <;> simp,
      fromBlocks_multiply, fromBlocks_multiply, hp, hq]
    simp [block]
  refine ⟨⟨-tᵀ, rᵀ, fromBlocks 1 0 0 (-1) * ((f.block s.u s.v)ᵀ.submatrix (sumComm _ _)
    (sumComm _ _)) * fromBlocks 1 0 0 (-1), ?_, ?_, ?_⟩, e⟩
  · simp only [Matrix.mul_neg, sub_neg_eq_add, ← transpose_mul, ← transpose_add, h₂.1,
      transpose_one]
  · rw [e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fromBlocks 1 0 0 (-1)) (fromBlocks 1 0 0 (-1)),
      fromBlocks_signs_mul_self, Matrix.one_mul, ← Matrix.mul_assoc (submatrix _ _ _),
      submatrix_mul_equiv, ← transpose_mul, s.block_mul_inv, transpose_one, submatrix_one_equiv,
      Matrix.one_mul, fromBlocks_signs_mul_self]
  · rw [e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fromBlocks 1 0 0 (-1)) (fromBlocks 1 0 0 (-1)),
      fromBlocks_signs_mul_self, Matrix.one_mul, ← Matrix.mul_assoc (submatrix _ _ _),
      submatrix_mul_equiv, ← transpose_mul, s.inv_mul_block, transpose_one, submatrix_one_equiv,
      Matrix.one_mul, fromBlocks_signs_mul_self]

/-- The transpose of a quasi-isomorphism is one. -/
theorem IsQuis.transpose {f : Hom C D} (hf : f.IsQuis) : f.transpose.IsQuis := by
  obtain ⟨s⟩ := hf
  obtain ⟨w, -⟩ := exists_splitting_transpose s
  exact ⟨w⟩

/-- The transpose of a quasi-isomorphism has the inverse determinant. -/
theorem det_transpose_mul {f : Hom C D} (hf : f.IsQuis) : f.transpose.det * f.det = 1 := by
  nontriviality R
  obtain ⟨s⟩ := hf
  obtain ⟨w, hw⟩ := exists_splitting_transpose s
  have h := s.rank_eq
  have h' : C.rk₁ + D.rk₀ = D.rk₁ + C.rk₀ := by omega
  have hN : C.rk₀ + D.rk₁ = D.rk₁ + C.rk₀ := Nat.add_comm _ _
  rw [det_eq s, det_eq w, blockDet, blockDet, dif_pos h, dif_pos h', hw,
    numberedDet_mul _ (numbering₂ rfl), numberedDet_mul _ (numbering₂ h'), numberedDet_self,
    numberedDet_self,
    numberedDet_sumComm (h.trans hN) h' hN rfl, numberedDet_transpose,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_neg, det_neg, det_one,
    Fintype.card_fin, Fintype.card_fin, det_one]
  have hinv : numberedDet (numbering₂ hN) (numbering₂ (h.trans hN)) s.inv *
      numberedDet (numbering₂ h) (numbering₂ rfl) (f.block s.u s.v) = 1 := by
    have e : numberedDet (numbering₂ hN) (numbering₂ (h.trans hN)) s.inv =
        numberedDet (numbering₂ rfl) (numbering₂ h) s.inv := by
      rw [numberedDet, numberedDet, ← det_submatrix_equiv_self (finCongr hN)
        (s.inv.submatrix (numbering₂ hN).symm (numbering₂ (h.trans hN)).symm)]
      rfl
    rw [e, ← numberedDet_mul, s.inv_mul_block, numberedDet_self, det_one]
  simp only [sign, Matrix.det_one, mul_one, one_mul]
  have hev : Even (D.rk₀ * (C.rk₀ + 1) + D.rk₀ + D.rk₀ * C.rk₁ + C.rk₀ * D.rk₁ + C.rk₀ +
      C.rk₁ * (D.rk₁ + 1)) := by
    have hp : (Even D.rk₀ ↔ Even C.rk₁) ↔ (Even C.rk₀ ↔ Even D.rk₁) := by
      rw [← Nat.even_add, ← Nat.even_add, h]
    simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, iff_false]
    tauto
  calc _ = (-1 : R) ^ (D.rk₀ * (C.rk₀ + 1) + D.rk₀ + D.rk₀ * C.rk₁ + C.rk₀ * D.rk₁ + C.rk₀ +
          C.rk₁ * (D.rk₁ + 1)) * (numberedDet (numbering₂ hN) (numbering₂ (h.trans hN)) s.inv *
            numberedDet (numbering₂ h) (numbering₂ rfl) (f.block s.u s.v)) := by
        simp only [pow_add]
        ring
    _ = 1 := by rw [hev.neg_one_pow, hinv, one_mul]

end Hom

end TwoTerm

end DetCohomology
