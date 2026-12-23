import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairingLeft
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingSum

/-!
# Iterated integration of a pairing with further colours on both sides

A Gaussian along `R ⊕ U` without struts in `U`, paired along `U` with a Gaussian along `T ⊕ U`,
is Gaussian along `R ⊕ T`. Its integral is found by integrating along `T` in the second series,
pairing, and integrating along `R`.

## Main definitions and results

* `FiniteTypeFoundations.pairBothMatrix`: the matrix of the pairing along `R ⊕ T`.
* `FiniteTypeFoundations.gaussianIntegralAlong_pairing_both`: the iteration.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {C C' R T U : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype U]
  [DecidableEq U]

/-- The matrix along `R ⊕ T` of a pairing of two Gaussians with further colours `R` and `T`. -/
def pairBothMatrix (L : Matrix R R ℚ) (B : Matrix R U ℚ) (M : Matrix T T ℚ) (N : Matrix T U ℚ)
    (Q : Matrix U U ℚ) : Matrix (R ⊕ T) (R ⊕ T) ℚ :=
  fromBlocks (L + B * Q * Bᵀ) (B * Nᵀ) (B * Nᵀ)ᵀ M

/-- The integrand of a pairing whose two series have further colours. -/
def pairBothGaussian (x : JacobiSeries ℚ (C ⊕ (R ⊕ U))) (y : JacobiSeries ℚ (C' ⊕ (T ⊕ U))) :
    JacobiSeries ℚ ((C ⊕ C') ⊕ ((R ⊕ T) ⊕ (U ⊕ U))) :=
  JacobiSeries.recolour ℚ (Sum.inr ∘ Sum.inr)
      (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • pairMatrix 0)) *
    (JacobiSeries.recolour ℚ (Sum.map Sum.inl (Sum.map Sum.inl Sum.inl)) x *
      JacobiSeries.recolour ℚ (Sum.map Sum.inr (Sum.map Sum.inr Sum.inr)) y)

/-- The colours kept in the pairing. -/
def bothColours : (C ⊕ R) ⊕ (C' ⊕ T) → (C ⊕ C') ⊕ (R ⊕ T) :=
  Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr)

/-- The pairing of two series with further colours. -/
def pairBoth (x : JacobiSeries ℚ (C ⊕ (R ⊕ U))) (y : JacobiSeries ℚ (C' ⊕ (T ⊕ U))) :
    JacobiSeries ℚ ((C ⊕ C') ⊕ (R ⊕ T)) :=
  JacobiSeries.recolour ℚ bothColours (JacobiSeries.pairing ℚ (C ⊕ R) (C' ⊕ T) U
    (JacobiSeries.recolour ℚ (Equiv.sumAssoc C R U).symm x)
    (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y))

variable {L : Matrix R R ℚ} {B : Matrix R U ℚ} {M : Matrix T T ℚ} {N : Matrix T U ℚ}
  {Q : Matrix U U ℚ} {x : JacobiSeries ℚ (C ⊕ (R ⊕ U))} {y : JacobiSeries ℚ (C' ⊕ (T ⊕ U))}
variable (hx : IsGaussianAlong (fromBlocks L B Bᵀ 0) x)
  (hy : IsGaussianAlong (fromBlocks M N Nᵀ Q) y)
include hx hy

omit [DecidableEq R] [DecidableEq T] in
/-- The integrand is Gaussian along all colours to be integrated. -/
theorem isGaussianAlong_pairBothGaussian :
    IsGaussianAlong (fromBlocks (fromBlocks L 0 0 M) (fromBlocks B 0 0 N)
      (fromBlocks B 0 0 N)ᵀ (pairMatrix Q)) (pairBothGaussian x y) := by
  obtain ⟨hLs, -⟩ := isSymm_blocks hx
  obtain ⟨hMs, hQs⟩ := isSymm_blocks hy
  refine ⟨Matrix.IsSymm.fromBlocks (hLs.fromBlocks (by rw [transpose_zero]) hMs) rfl ?_, ?_⟩
  · rw [pairMatrix]
    exact Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) hQs
  let ι : R ⊕ U → (R ⊕ T) ⊕ (U ⊕ U) := Sum.map Sum.inl Sum.inl
  let κ : T ⊕ U → (R ⊕ T) ⊕ (U ⊕ U) := Sum.map Sum.inr Sum.inr
  have hsplit : ∀ c : ℚ, JacobiSeries.expStruts ℚ (c • fromBlocks (fromBlocks L 0 0 M)
        (fromBlocks B 0 0 N) (fromBlocks B 0 0 N)ᵀ (pairMatrix Q)) =
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (c • pairMatrix 0)) *
        (JacobiSeries.recolour ℚ ι (JacobiSeries.expStruts ℚ (c • fromBlocks L B Bᵀ 0)) *
          JacobiSeries.recolour ℚ κ (JacobiSeries.expStruts ℚ (c • fromBlocks M N Nᵀ Q))) := by
    intro c
    rw [JacobiSeries.expStruts, JacobiSeries.expStruts, JacobiSeries.expStruts,
      JacobiSeries.expStruts, JacobiSeries.recolour_exp_ofHomogeneous,
      JacobiSeries.recolour_exp_ofHomogeneous, JacobiSeries.recolour_exp_ofHomogeneous,
      ← JacobiSeries.exp_ofHomogeneous_add _ _ (_ + _) rfl]
    refine JacobiSeries.exp_ofHomogeneous_add _ _ _ ?_
    simp [DiagramSpace.strutsOfMatrix, Fintype.sum_sum_type, DiagramSpace.recolour_strut, ι, κ,
      pairMatrix, fromBlocks, Finset.sum_add_distrib, mul_neg]
    abel
  rw [show gaussianRemainder _ (pairBothGaussian x y) =
      JacobiSeries.recolour ℚ (Sum.map Sum.inl ι) (gaussianRemainder (fromBlocks L B Bᵀ 0) x) *
        JacobiSeries.recolour ℚ (Sum.map Sum.inr κ)
          (gaussianRemainder (fromBlocks M N Nᵀ Q) y) by
    rw [gaussianRemainder, hsplit, map_mul, map_mul, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply,
      pairBothGaussian, gaussianRemainder, gaussianRemainder, map_mul, map_mul,
      JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply,
      mul_mul_mul_comm, recolour_expStruts_half_mul, one_mul, mul_mul_mul_comm]
    rfl]
  refine JacobiSeries.mul_mem_substantial (JacobiSeries.recolour_mem_substantial _ ?_ hx.2)
    (JacobiSeries.recolour_mem_substantial _ ?_ hy.2) <;>
  · rintro (c | s) ⟨a, ha⟩ <;> simp at ha ⊢

variable [Fintype C] [Fintype C']

/-- The pairing is Gaussian along the further colours of both series. -/
theorem isGaussianAlong_pairBoth :
    IsGaussianAlong (pairBothMatrix L B M N Q) (pairBoth x y) := by
  have hN := isGaussianAlong_pairBothGaussian hx hy
  have hx' : JacobiSeries.recolour ℚ (Equiv.sumAssoc C R U).symm x ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    isGaussianAlong_zero_iff.mp (isGaussianAlong_block hx)
  have hy' := isGaussianAlong_block hy
  have hσ : fromBlocks L 0 0 M - fromBlocks B 0 0 N * (pairMatrix Q)⁻¹ *
      (fromBlocks B 0 0 N)ᵀ = pairBothMatrix L B M N Q := by
    rw [inv_eq_right_inv (pairMatrix_mul Q), fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, pairBothMatrix]
    simp [Matrix.mul_assoc, transpose_mul]
  have hFU : JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') (R ⊕ T) (U ⊕ U)).symm
      (pairBothGaussian x y) = JacobiSeries.recolour ℚ
        (Sum.map bothColours (Equiv.refl (U ⊕ U)))
        (pairGaussian (JacobiSeries.recolour ℚ (Equiv.sumAssoc C R U).symm x)
          (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y)) := by
    rw [pairBothGaussian, pairGaussian]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply]
    congr 2 <;> first
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z <;> rfl)
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z | z <;> rfl)
  have hg : IsGaussianAlong ((pairMatrix Q).submatrix (Equiv.refl _) (Equiv.refl _))
      (pairGaussian (JacobiSeries.recolour ℚ (Equiv.sumAssoc C R U).symm x)
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y)) :=
    isGaussianAlong_pairGaussian hx' hy'
  have h := isGaussianAlong_schur hN
  rw [hσ, hFU, gaussianIntegralAlong_recolour bothColours (Equiv.refl _) hg, Equiv.coe_refl,
    submatrix_id_id, ← pairing_eq_gaussianIntegralAlong hx' hy'] at h
  exact h

/-- **Integration along the further colours of both series**: first along those of the second. -/
theorem gaussianIntegralAlong_pairing_both (hM : M.det ≠ 0)
    (hR : (L + B * (Q - Nᵀ * M⁻¹ * N) * Bᵀ).det ≠ 0) :
    (pairBothMatrix L B M N Q).det ≠ 0 ∧
      gaussianIntegralAlong (pairBothMatrix L B M N Q) (pairBoth x y) =
        gaussianIntegralAlong (L + B * (Q - Nᵀ * M⁻¹ * N) * Bᵀ)
          (JacobiSeries.recolour ℚ
            (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr))
            (JacobiSeries.pairing ℚ (C ⊕ R) C' U
              (JacobiSeries.recolour ℚ (Equiv.sumAssoc C R U).symm x)
              (gaussianIntegralAlong M (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
                (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) y)))) := by
  have hG := isGaussianAlong_pairBoth hx hy
  have hx' : JacobiSeries.recolour ℚ (Equiv.sumAssoc C R U).symm x ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    isGaussianAlong_zero_iff.mp (isGaussianAlong_block hx)
  obtain ⟨hgT, hint⟩ := gaussianIntegralAlong_pairing hM hx' hy
  have hσ : (L + B * Q * Bᵀ) - B * Nᵀ * M⁻¹ * (B * Nᵀ)ᵀ =
      L + B * (Q - Nᵀ * M⁻¹ * N) * Bᵀ := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, ← add_sub_assoc]
    simp [Matrix.mul_assoc]
  have hdet : (pairBothMatrix L B M N Q).det ≠ 0 := by
    let := invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hM)
    rw [pairBothMatrix, det_fromBlocks₂₂, invOf_eq_nonsing_inv, hσ]
    exact mul_ne_zero hM hR
  refine ⟨hdet, ?_⟩
  have h := gaussianIntegralAlong_iterate hG hdet hM
  rw [hσ] at h
  rw [pairBothMatrix, ← h]
  refine congrArg (gaussianIntegralAlong _) ?_
  rw [← hint]
  have hrec := gaussianIntegralAlong_recolour (L := M)
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr) :
      (C ⊕ R) ⊕ C' → (C ⊕ C') ⊕ R) (Equiv.refl T) hgT
  rw [Equiv.coe_refl, submatrix_id_id] at hrec
  rw [← hrec, pairBoth, JacobiSeries.recolour_recolour_apply,
    JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun f => gaussianIntegralAlong M (JacobiSeries.recolour ℚ f _))
    (funext fun z => ?_)
  rcases z with (z | z) | z | z <;> rfl

end FiniteTypeFoundations

end
