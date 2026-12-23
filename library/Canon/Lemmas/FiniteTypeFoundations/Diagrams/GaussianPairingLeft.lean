import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairing

/-!
# Integration of colours of the substantial side of a pairing

A Gaussian along `T ⊕ U` without struts in `U` whose Schur complement in `U` vanishes keeps
`U`-substantiality when integrated along `T`. Integrating `T` in its pairing with a Gaussian
along `U` of matrix `Q` uses the matrix `L + B * Q * Bᵀ` and gives the pairing with the integral.

## Main results

* `FiniteTypeFoundations.gaussianIntegralAlong_pairing_left`.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {C C' T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
variable {L : Matrix T T ℚ} {B : Matrix T U ℚ} {Q : Matrix U U ℚ}

omit [DecidableEq U] in
/-- Gaussian with the zero matrix means substantial. -/
theorem isGaussianAlong_zero_iff {G : JacobiSeries ℚ (C ⊕ U)} :
    IsGaussianAlong (0 : Matrix U U ℚ) G ↔
      G ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  have h0 : JacobiSeries.expStruts ℚ (0 : Matrix U U ℚ) = 1 := by
    rw [JacobiSeries.expStruts, show (⟨DiagramSpace.strutsOfMatrix ℚ (0 : Matrix U U ℚ), _⟩ :
      DiagramSpace.degreePart ℚ U 1) = 0 from Subtype.ext (by simp [DiagramSpace.strutsOfMatrix]),
      map_zero, GradedCompletion.exp_zero]
  have h : gaussianRemainder (0 : Matrix U U ℚ) G = G := by
    rw [gaussianRemainder, smul_zero, h0, map_one, one_mul]
  rw [IsGaussianAlong, h]
  exact ⟨fun h => h.2, fun h => ⟨Matrix.isSymm_zero, h⟩⟩

/-- The integrand of a pairing whose first series has the further colours `T`. -/
def pairLeftGaussian (x : JacobiSeries ℚ (C ⊕ (T ⊕ U))) (y : JacobiSeries ℚ (C' ⊕ U)) :
    JacobiSeries ℚ ((C ⊕ C') ⊕ (T ⊕ (U ⊕ U))) :=
  JacobiSeries.recolour ℚ (Sum.inr ∘ Sum.inr)
      (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • pairMatrix 0)) *
    (JacobiSeries.recolour ℚ (Sum.map Sum.inl (Sum.map id Sum.inl)) x *
      JacobiSeries.recolour ℚ (Sum.map Sum.inr (Sum.inr ∘ Sum.inr)) y)

variable {x : JacobiSeries ℚ (C ⊕ (T ⊕ U))} {y : JacobiSeries ℚ (C' ⊕ U)}
variable (hx : IsGaussianAlong (fromBlocks L B Bᵀ 0) x) (hy : IsGaussianAlong Q y)
include hx hy

omit [DecidableEq T] in
/-- The integrand is Gaussian along all colours to be integrated. -/
theorem isGaussianAlong_pairLeftGaussian :
    IsGaussianAlong (fromBlocks L (fromCols B (0 : Matrix T U ℚ))
      (fromCols B (0 : Matrix T U ℚ))ᵀ (pairMatrix Q)) (pairLeftGaussian x y) := by
  obtain ⟨hLs, -⟩ := isSymm_blocks hx
  refine ⟨Matrix.IsSymm.fromBlocks hLs rfl ?_, ?_⟩
  · rw [pairMatrix]
    exact Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) hy.1
  let ι : T ⊕ U → T ⊕ (U ⊕ U) := Sum.map id Sum.inl
  let κ : U → T ⊕ (U ⊕ U) := Sum.inr ∘ Sum.inr
  have hsplit : ∀ c : ℚ, JacobiSeries.expStruts ℚ (c • fromBlocks L (fromCols B (0 : Matrix T U ℚ))
        (fromCols B (0 : Matrix T U ℚ))ᵀ (pairMatrix Q)) =
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (c • pairMatrix 0)) *
        (JacobiSeries.recolour ℚ ι (JacobiSeries.expStruts ℚ (c • fromBlocks L B Bᵀ 0)) *
          JacobiSeries.recolour ℚ κ (JacobiSeries.expStruts ℚ (c • Q))) := by
    intro c
    rw [JacobiSeries.expStruts, JacobiSeries.expStruts, JacobiSeries.expStruts,
      JacobiSeries.expStruts, JacobiSeries.recolour_exp_ofHomogeneous,
      JacobiSeries.recolour_exp_ofHomogeneous, JacobiSeries.recolour_exp_ofHomogeneous,
      ← JacobiSeries.exp_ofHomogeneous_add _ _ (_ + _) rfl]
    refine JacobiSeries.exp_ofHomogeneous_add _ _ _ ?_
    simp [DiagramSpace.strutsOfMatrix, Fintype.sum_sum_type, DiagramSpace.recolour_strut, ι, κ,
      pairMatrix, fromBlocks, fromCols, Finset.sum_add_distrib, mul_neg]
    abel
  rw [show gaussianRemainder _ (pairLeftGaussian x y) =
      JacobiSeries.recolour ℚ (Sum.map Sum.inl ι) (gaussianRemainder (fromBlocks L B Bᵀ 0) x) *
        JacobiSeries.recolour ℚ (Sum.map Sum.inr κ) (gaussianRemainder Q y) by
    rw [gaussianRemainder, hsplit, map_mul, map_mul, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply,
      pairLeftGaussian, gaussianRemainder, gaussianRemainder, map_mul, map_mul,
      JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply,
      mul_mul_mul_comm, recolour_expStruts_half_mul, one_mul, mul_mul_mul_comm]
    rfl]
  refine JacobiSeries.mul_mem_substantial (JacobiSeries.recolour_mem_substantial _ ?_ hx.2)
    (JacobiSeries.recolour_mem_substantial _ ?_ hy.2) <;>
  · rintro (c | s) ⟨a, ha⟩ <;> simp at ha ⊢

omit hy [DecidableEq T] [DecidableEq U] in
/-- The first series is substantial in the glued colours. -/
theorem sumAssoc_mem_substantial :
    JacobiSeries.recolour ℚ (Equiv.sumAssoc C T U).symm x ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
  isGaussianAlong_zero_iff.mp (isGaussianAlong_block hx)

variable [Fintype C] [Fintype C']

omit hy [Fintype C'] in
/-- The integral along `T` of the first series is substantial in the glued colours. -/
theorem integral_mem_substantial (hB : Bᵀ * L⁻¹ * B = 0) :
    gaussianIntegralAlong L (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
      (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) x) ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  rw [← recolour_sumAssoc_sumComm]
  have h := isGaussianAlong_schur hx.swap
  rw [transpose_transpose, hB, sub_zero] at h
  exact isGaussianAlong_zero_iff.mp h

omit [DecidableEq T] in
/-- Integrating the glued colours first gives the pairing with the further colours kept. -/
theorem gaussianIntegralAlong_pairLeftGaussian :
    gaussianIntegralAlong (pairMatrix Q)
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') T (U ⊕ U)).symm
          (pairLeftGaussian x y)) =
      JacobiSeries.recolour ℚ (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
          (Sum.inl ∘ Sum.inr))
        (JacobiSeries.pairing ℚ (C ⊕ T) C' U
          (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T U).symm x) y) := by
  have hx' := sumAssoc_mem_substantial hx
  set x' := JacobiSeries.recolour ℚ (Equiv.sumAssoc C T U).symm x with hx'def
  let eC : (C ⊕ T) ⊕ C' → (C ⊕ C') ⊕ T :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  have hFU : JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') T (U ⊕ U)).symm (pairLeftGaussian x y) =
      JacobiSeries.recolour ℚ (Sum.map eC (Equiv.refl (U ⊕ U))) (pairGaussian x' y) := by
    rw [pairLeftGaussian, pairGaussian, hx'def]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply]
    congr 2 <;> first
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z <;> rfl)
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z | z <;> rfl)
  have hg : IsGaussianAlong ((pairMatrix Q).submatrix (Equiv.refl _) (Equiv.refl _))
      (pairGaussian x' y) := isGaussianAlong_pairGaussian hx' hy
  rw [hFU, gaussianIntegralAlong_recolour eC (Equiv.refl _) hg]
  exact congrArg _ (pairing_eq_gaussianIntegralAlong hx' hy).symm

/-- The pairing is Gaussian along the further colours, with the matrix `L + B * Q * Bᵀ`. -/
theorem isGaussianAlong_pairing_left :
    IsGaussianAlong (L + B * Q * Bᵀ)
      (JacobiSeries.recolour ℚ (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
          (Sum.inl ∘ Sum.inr))
        (JacobiSeries.pairing ℚ (C ⊕ T) C' U
          (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T U).symm x) y)) := by
  have h := isGaussianAlong_schur (isGaussianAlong_pairLeftGaussian hx hy)
  have hσ : L - fromCols B (0 : Matrix T U ℚ) * (pairMatrix Q)⁻¹ *
      (fromCols B (0 : Matrix T U ℚ))ᵀ = L + B * Q * Bᵀ := by
    rw [inv_eq_right_inv (pairMatrix_mul Q), transpose_fromCols, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp [Matrix.mul_assoc]
  rwa [hσ, gaussianIntegralAlong_pairLeftGaussian hx hy] at h

/-- **Integration passes through the substantial side of a pairing.** -/
theorem gaussianIntegralAlong_pairing_left (hL : L.det ≠ 0) (hB : Bᵀ * L⁻¹ * B = 0) :
    IsGaussianAlong (L + B * Q * Bᵀ)
        (JacobiSeries.recolour ℚ (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
            (Sum.inl ∘ Sum.inr))
          (JacobiSeries.pairing ℚ (C ⊕ T) C' U
            (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T U).symm x) y)) ∧
      (L + B * Q * Bᵀ).det ≠ 0 ∧
      gaussianIntegralAlong (L + B * Q * Bᵀ)
        (JacobiSeries.recolour ℚ (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
            (Sum.inl ∘ Sum.inr))
          (JacobiSeries.pairing ℚ (C ⊕ T) C' U
            (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T U).symm x) y)) =
      JacobiSeries.pairing ℚ C C' U (gaussianIntegralAlong L
        (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) x)) y := by
  have hx' := sumAssoc_mem_substantial hx
  have hz := integral_mem_substantial hx hB
  set x' := JacobiSeries.recolour ℚ (Equiv.sumAssoc C T U).symm x with hx'def
  set B₁ := fromCols B (0 : Matrix T U ℚ) with hB₁
  set F := pairLeftGaussian x y with hF
  have hN : IsGaussianAlong (fromBlocks L B₁ B₁ᵀ (pairMatrix Q)) F :=
    isGaussianAlong_pairLeftGaussian hx hy
  have hdP : (pairMatrix Q).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (pairMatrix_mul Q)).ne_zero
  have hσT : L - B₁ * (pairMatrix Q)⁻¹ * B₁ᵀ = L + B * Q * Bᵀ := by
    rw [inv_eq_right_inv (pairMatrix_mul Q), hB₁, transpose_fromCols, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp [Matrix.mul_assoc]
  have hσU : pairMatrix Q - B₁ᵀ * L⁻¹ * B₁ᵀᵀ = pairMatrix Q := by
    rw [transpose_transpose, hB₁, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, hB]
    simp
  let sw : (U ⊕ U) ⊕ T ≃ T ⊕ (U ⊕ U) := Equiv.sumComm _ T
  set F₁ := JacobiSeries.recolour ℚ (Sum.map id sw.symm) F with hF₁
  have hN₁ : IsGaussianAlong (fromBlocks (pairMatrix Q) B₁ᵀ B₁ᵀᵀ L) F₁ := hN.swap
  have hsw : (fromBlocks (pairMatrix Q) B₁ᵀ B₁ᵀᵀ L).submatrix sw.symm sw.symm =
      fromBlocks L B₁ B₁ᵀ (pairMatrix Q) := by
    simp [sw]
  have hdN₁ : (fromBlocks (pairMatrix Q) B₁ᵀ B₁ᵀᵀ L).det ≠ 0 := by
    let := invertibleOfIsUnitDet L (isUnit_iff_ne_zero.mpr hL)
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, hσU]
    exact mul_ne_zero hL hdP
  have hdN : (fromBlocks L B₁ B₁ᵀ (pairMatrix Q)).det ≠ 0 := by
    rwa [← hsw, Matrix.det_submatrix_equiv_self]
  have hdet : (L + B * Q * Bᵀ).det ≠ 0 := by
    let := invertibleOfIsUnitDet (pairMatrix Q) (isUnit_iff_ne_zero.mpr hdP)
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, hσT] at hdN
    exact right_ne_zero_of_mul hdN
  have hA := gaussianIntegralAlong_pairLeftGaussian hx hy
  let eT : (C ⊕ U) ⊕ T → ((C ⊕ C') ⊕ (U ⊕ U)) ⊕ T :=
    Sum.map DiagramSpace.pairingInl (Equiv.refl T)
  have hxT : IsGaussianAlong (L.submatrix (Equiv.refl T) (Equiv.refl T))
      (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
        (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) x) := by
    rw [← recolour_sumAssoc_sumComm]
    exact isGaussianAlong_block hx.swap
  have hF₁T : JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') (U ⊕ U) T).symm F₁ =
      JacobiSeries.recolour ℚ Sum.inl
          (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • pairMatrix 0)) *
            JacobiSeries.recolour ℚ DiagramSpace.pairingInr y) *
        JacobiSeries.recolour ℚ eT (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) x) := by
    rw [hF₁, hF, pairLeftGaussian]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply]
    rw [mul_assoc, mul_comm (JacobiSeries.recolour ℚ _ y)]
    congr 2 <;> first
      | rfl
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z <;> rfl)
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z | z <;> rfl)
  have hB' : gaussianIntegralAlong L
      (JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') (U ⊕ U) T).symm F₁) =
      pairGaussian (gaussianIntegralAlong L (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
        (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) x)) y := by
    rw [hF₁T, gaussianIntegralAlong_recolour_inl_mul _ (hxT.recolour _ (Equiv.refl T)),
      gaussianIntegralAlong_recolour _ (Equiv.refl T) hxT,
      show L.submatrix (Equiv.refl T) (Equiv.refl T) = L from rfl, pairGaussian, mul_assoc,
      mul_comm (JacobiSeries.recolour ℚ DiagramSpace.pairingInr y)]
  refine ⟨isGaussianAlong_pairing_left hx hy, hdet, ?_⟩
  have h₂ := gaussianIntegralAlong_iterate hN hdN hdP
  rw [hσT, hA] at h₂
  have h₃ := gaussianIntegralAlong_iterate hN₁ hdN₁ hL
  rw [hσU, hB', ← pairing_eq_gaussianIntegralAlong hz hy] at h₃
  rw [h₂, h₃, hF₁, gaussianIntegralAlong_recolour id sw.symm (by rw [hsw]; exact hN), hsw,
    JacobiSeries.recolour_id_apply]

end FiniteTypeFoundations

end
