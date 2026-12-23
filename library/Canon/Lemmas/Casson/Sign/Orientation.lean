import Canon.Lemmas.Casson.Sign.PfaffianPath

/-!
# The orientation of a frame of tangents, orbit and normals on the relation

At a tuple on the relation, a symplectic frame of the kernel of the differential of the relator,
for the reversed pairing, followed by the reversed orbit directions and by vectors with positive
image under that differential, is a positive frame of the tuples.

## Main results

* `Casson.HeegaardSign.det_frame_pos`
-/

noncomputable section

open Matrix SU2Rep Casson.IsCassonOrientation

namespace Casson.HeegaardSign

variable {g n : ℕ}

/-- The slots listed by handles, the three places of each letter together. -/
def slotOrder (g : ℕ) : Fin (g * 2 * 3) ≃ Slot g :=
  finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr (Equiv.refl _))

/-- The place of a slot in the list by handles. -/
def position (p : Slot g) : ℕ :=
  (p.2 : ℕ) + 3 * (p.1.2 + 2 * p.1.1)

/-- The value of the place. -/
theorem val_slotOrder_symm (p : Slot g) : ((slotOrder g).symm p : ℕ) = position p := by
  simp [slotOrder, position, finProdFinEquiv]

/-- The columns of a frame: tangents, then orbit directions, then normals. -/
def frameColumns (hn : n + 6 = 6 * g) : Fin n ⊕ (Fin 3 ⊕ Fin 3) ≃ Slot g :=
  (((Equiv.refl _).sumCongr finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))).trans (slotOrder g)

/-- The place of a tangent. -/
theorem position_frameColumns_inl (hn : n + 6 = 6 * g) (j : Fin n) :
    position (frameColumns hn (Sum.inl j)) = j := by
  simp [← val_slotOrder_symm, frameColumns]

/-- The place of an orbit direction. -/
theorem position_frameColumns_inr_inl (hn : n + 6 = 6 * g) (l : Fin 3) :
    position (frameColumns hn (Sum.inr (Sum.inl l))) = n + l := by
  simp [← val_slotOrder_symm, frameColumns]
  rfl

/-- The place of a normal. -/
theorem position_frameColumns_inr_inr (hn : n + 6 = 6 * g) (l : Fin 3) :
    position (frameColumns hn (Sum.inr (Sum.inr l))) = n + 3 + l := by
  simp [← val_slotOrder_symm, frameColumns, add_assoc]
  rfl

/-- The frame as a square matrix. -/
def frame (hn : n + 6 = 6 * g) (T : Matrix (Slot g) (Fin n) ℝ) (J N : Matrix (Slot g) (Fin 3) ℝ) :
    Matrix (Slot g) (Slot g) ℝ :=
  (fromCols T (fromCols J N)).submatrix id (frameColumns hn).symm

/-- The image of a slot when its list by pairs is read as the list by handles, at all handles but
the last. -/
def regroupFun (p : Slot g) : Slot g :=
  if (p.1.1 : ℕ) + 1 < g then
    ((p.1.1, ⟨(2 * (p.2 : ℕ) + (1 - p.1.2)) / 3, by omega⟩),
      ⟨(2 * (p.2 : ℕ) + (1 - p.1.2)) % 3, by omega⟩)
  else p

/-- Regrouping three times changes nothing. -/
theorem regroupFun_three (p : Slot g) : regroupFun (regroupFun (regroupFun p)) = p := by
  obtain ⟨⟨i, c⟩, l⟩ := p
  by_cases h : (i : ℕ) + 1 < g <;> fin_cases c <;> fin_cases l <;> simp [regroupFun, h]

/-- Regrouping of the slots. -/
def regroup (g : ℕ) : Equiv.Perm (Slot g) where
  toFun := regroupFun
  invFun p := regroupFun (regroupFun p)
  left_inv := regroupFun_three
  right_inv := regroupFun_three

/-- Regrouping is an even permutation. -/
theorem sign_regroup : Equiv.Perm.sign (regroup g) = 1 := by
  have h : regroup g ^ 3 = 1 := Equiv.ext fun p => regroupFun_three p
  have h' := congrArg Equiv.Perm.sign h
  rw [map_pow, map_one] at h'
  rcases Int.units_eq_one_or (Equiv.Perm.sign (regroup g)) with h1 | h1
  · exact h1
  · rw [h1] at h'
    exact absurd h' (by decide)

/-- The place of a regrouped slot. -/
theorem position_regroup (p : Slot g) : position (regroup g p) =
    if (p.1.1 : ℕ) + 1 < g then ((pairSlot g).symm p : ℕ) else position p := by
  rw [regroup, Equiv.coe_fn_mk, regroupFun, val_pairSlot_symm]
  split_ifs with h
  · simp only [position]
    omega
  · rfl

/-- The matrix of consecutive pairs squares to minus one. -/
theorem symplecticMatrix_mul_self (hn : Even n) :
    symplecticMatrix n * symplecticMatrix n = -1 := by
  obtain ⟨m, rfl⟩ := hn.two_dvd
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single
    (⟨if (i : ℕ) % 2 = 0 then i + 1 else i - 1, by split_ifs <;> omega⟩ : Fin (2 * m))
    (fun k _ hk => ?_) (by simp)]
  · simp only [symplecticMatrix, of_apply, Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  · replace hk : (k : ℕ) ≠ if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else i - 1 :=
      fun h => hk (Fin.ext h)
    simp only [symplecticMatrix, of_apply]
    split_ifs at hk ⊢ <;> first | omega | simp

/-- The skew matrix sends the reversed orbit directions to twice the rows of the differential of
the relator. -/
theorem skewMatrix_mul_neg_orbitDirections {x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)}
    (hx : FreeGroup.lift x (relator g) = 1) :
    skewMatrix x * -orbitDirections x = (2 : ℝ) • (relatorMatrix x)ᵀ := by
  rw [skewMatrix, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc,
    relatorMatrix_mul_orbitDirections, foxMatrix_mul_orbitDirections, hx, adMatrix_one, sub_self,
    Matrix.mul_zero, zero_sub, neg_neg, Matrix.mul_one]

/-- The columns met by the slots listed in pairs. -/
theorem regroup_cases (hn : n + 6 = 6 * g) (p : Slot g) :
    (∃ j : Fin n, regroup g p = frameColumns hn (Sum.inl j) ∧
        ((pairSlot g).symm p : ℕ) = j) ∨
      (∃ l : Fin 3, regroup g p = frameColumns hn (Sum.inr (Sum.inl l)) ∧
        ((pairSlot g).symm p : ℕ) = n + 2 * l + 1) ∨
      ∃ l : Fin 3, regroup g p = frameColumns hn (Sum.inr (Sum.inr l)) ∧
        ((pairSlot g).symm p : ℕ) = n + 2 * l := by
  obtain ⟨u, hu⟩ : ∃ u, regroup g p = frameColumns hn u :=
    ⟨_, ((frameColumns hn).apply_symm_apply _).symm⟩
  have h := position_regroup p
  have hv := val_pairSlot_symm p
  have := p.1.1.isLt
  have := p.1.2.isLt
  have := p.2.isLt
  rw [hu] at h
  rcases u with j | l | l
  · rw [position_frameColumns_inl] at h
    refine Or.inl ⟨j, hu, ?_⟩
    unfold position at h
    split_ifs at h <;> omega
  · rw [position_frameColumns_inr_inl] at h
    refine Or.inr (Or.inl ⟨l, hu, ?_⟩)
    unfold position at h
    split_ifs at h <;> omega
  · rw [position_frameColumns_inr_inr] at h
    refine Or.inr (Or.inr ⟨l, hu, ?_⟩)
    unfold position at h
    split_ifs at h <;> omega

/-- A normalised frame pairs each tangent with the next and each normal with its orbit
direction, so its determinant is positive. -/
theorem det_frame_pos_of_blocks {x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)}
    (hx : FreeGroup.lift x (relator g) = 1) (hn : n + 6 = 6 * g)
    {T : Matrix (Slot g) (Fin n) ℝ} {J N : Matrix (Slot g) (Fin 3) ℝ}
    (hTT : Tᵀ * skewMatrix x * T = symplecticMatrix n) (hTJ : Tᵀ * skewMatrix x * J = 0)
    (hJT : Jᵀ * skewMatrix x * T = 0) (hTN : Tᵀ * skewMatrix x * N = 0)
    (hNT : Nᵀ * skewMatrix x * T = 0) (hJJ : Jᵀ * skewMatrix x * J = 0)
    (hNN : Nᵀ * skewMatrix x * N = 0) (hJN : Jᵀ * skewMatrix x * N = -1)
    (hNJ : Nᵀ * skewMatrix x * J = 1) : 0 < (frame hn T J N).det := by
  set Ω := skewMatrix x
  set B := fromCols T (fromCols J N)
  have hB : Bᵀ * Ω * B = fromBlocks (symplecticMatrix n) 0 0 (fromBlocks 0 (-1) 1 0) := by
    simp only [B, transpose_fromCols, fromRows_mul, mul_fromCols, hTT, hTJ, hJT, hTN, hNT, hJJ,
      hNN, hJN, hNJ]
    ext (i | i | i) (j | j | j) <;> rfl
  set M := (frame hn T J N).submatrix id (regroup g) with hM
  have hK : (Mᵀ * Ω * M).submatrix (pairSlot g) (pairSlot g) =
      symplecticMatrix (g * 3 * 2) := by
    have e : Mᵀ * Ω * M = (Bᵀ * Ω * B).submatrix ((frameColumns hn).symm ∘ regroup g)
        ((frameColumns hn).symm ∘ regroup g) := by
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ id id Function.bijective_id, submatrix_id_id,
        ← transpose_submatrix]
      rfl
    rw [e, hB]
    ext a b
    obtain ⟨p, rfl⟩ := (pairSlot g).symm.surjective a
    obtain ⟨q, rfl⟩ := (pairSlot g).symm.surjective b
    simp only [submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rcases regroup_cases hn p with ⟨j, hu, hp⟩ | ⟨j, hu, hp⟩ | ⟨j, hu, hp⟩ <;>
      rcases regroup_cases hn q with ⟨k, hv, hq⟩ | ⟨k, hv, hq⟩ | ⟨k, hv, hq⟩ <;>
      rw [hu, hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
      simp only [symplecticMatrix, of_apply, hp, hq, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
        Matrix.one_apply, Fin.ext_iff] <;>
      split_ifs <;> first | rfl | omega | norm_num
  clear_value M
  have h : (symplecticMatrix (g * 3 * 2)).pairSum =
      (M.submatrix (pairSlot g) (pairSlot g)).det * pfaffian x := by
    rw [← hK, pfaffian, ← pairSum_transpose_mul_mul (even_two.mul_left _), transpose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv]
  rw [det_submatrix_equiv_self, hM, det_permute', sign_regroup] at h
  simp only [Units.val_one, Int.cast_one, one_mul] at h
  exact pos_of_mul_pos_left (h ▸ pairSum_symplecticMatrix_pos (even_two.mul_left _))
    (pairSum_skewMatrix_pos hx).le

/-- A symplectic frame of the kernel of the differential of the relator for the reversed pairing,
then the reversed orbit directions, then vectors with positive image: a positive frame. -/
theorem det_frame_pos {x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)}
    (hx : FreeGroup.lift x (relator g) = 1) (hn : n + 6 = 6 * g)
    (T : Matrix (Slot g) (Fin n) ℝ) (hT : relatorMatrix x * T = 0)
    (hω : (Matrix.of fun i j => foxForm x (Tᵀ j) (Tᵀ i)) = symplecticMatrix n)
    (N : Matrix (Slot g) (Fin 3) ℝ) (hN : 0 < (relatorMatrix x * N).det) :
    0 < (frame hn T (-orbitDirections x) N).det := by
  set Ω := skewMatrix x with hΩ
  set R := relatorMatrix x with hR
  set J := -orbitDirections x with hJ
  set W := R * N with hW
  have hΩt : Ωᵀ = -Ω := transpose_skewMatrix x
  have hΩJ : Ω * J = (2 : ℝ) • Rᵀ := skewMatrix_mul_neg_orbitDirections hx
  have hJΩ : Jᵀ * Ω = -((2 : ℝ) • R) := by
    have h := congrArg transpose hΩJ
    rw [transpose_mul, hΩt, Matrix.mul_neg, transpose_smul, transpose_transpose] at h
    rw [← h, neg_neg]
  have hRJ : R * J = 0 := by
    rw [hJ, Matrix.mul_neg, hR, relatorMatrix_mul_orbitDirections, hx, adMatrix_one, sub_self,
      neg_zero]
  have hTT : Tᵀ * Ω * T = symplecticMatrix n := by
    have hF : Tᵀ * Ω * T = -(Tᵀ * foxMatrix x * T) := by
      rw [hΩ, skewMatrix, Matrix.mul_sub, Matrix.sub_mul, ← hR]
      simp [Matrix.mul_assoc, hT]
    have hS : (Tᵀ * Ω * T)ᵀ = -(Tᵀ * Ω * T) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hΩt]
      simp [Matrix.mul_assoc]
    have hF' : Tᵀ * Ω * T = (Tᵀ * foxMatrix x * T)ᵀ := by
      rw [← neg_eq_iff_eq_neg.2 hF, transpose_neg, hS, neg_neg]
    rw [hF', ← hω]
    ext i j
    rw [transpose_apply, of_apply, foxMatrix, ← Matrix.toLinearMap₂'_toMatrix' (R := ℝ) (foxForm x),
      Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
    simp [Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hTJ : Tᵀ * Ω * J = 0 := by
    rw [Matrix.mul_assoc, hΩJ, Matrix.mul_smul, ← transpose_mul, hT, transpose_zero, smul_zero]
  have hJT : Jᵀ * Ω * T = 0 := by rw [hJΩ, Matrix.neg_mul, Matrix.smul_mul, hT, smul_zero, neg_zero]
  have hJJ : Jᵀ * Ω * J = 0 := by
    rw [hJΩ, Matrix.neg_mul, Matrix.smul_mul, hRJ, smul_zero, neg_zero]
  set X := Tᵀ * Ω * N with hX
  set β := symplecticMatrix n * X with hβ
  set Y := (N + T * β)ᵀ * Ω * (N + T * β) with hY
  have hdet : IsUnit Wᵀ.det := by rw [det_transpose]; exact hN.ne'.isUnit
  set α := (-(1 / 4) : ℝ) • ((Wᵀ)⁻¹ * Y) with hα
  set N₁ := N + T * β + J * α with hN₁
  set c : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • W⁻¹ with hc
  have hn2 : Even n := ⟨3 * g - 3, by omega⟩
  have hT1 : Tᵀ * Ω * N₁ = 0 := by
    rw [hN₁, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ J, hTT, hTJ,
      Matrix.zero_mul, add_zero, ← hX, hβ, ← Matrix.mul_assoc, symplecticMatrix_mul_self hn2,
      Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]
  have h1T : N₁ᵀ * Ω * T = 0 := by
    have h := congrArg transpose hT1
    rw [transpose_mul, transpose_mul, transpose_transpose, hΩt, transpose_zero] at h
    simpa [Matrix.mul_assoc] using h
  have hR1 : R * N₁ = W := by
    rw [hN₁, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ J, hT, hRJ,
      Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
  have hJ1 : Jᵀ * Ω * N₁ = -((2 : ℝ) • W) := by rw [hJΩ, Matrix.neg_mul, Matrix.smul_mul, hR1]
  have h1J : N₁ᵀ * Ω * J = (2 : ℝ) • Wᵀ := by
    rw [Matrix.mul_assoc, hΩJ, Matrix.mul_smul, ← transpose_mul, hR1]
  have hWα : Wᵀ * α = (-(1 / 4) : ℝ) • Y := by
    rw [hα, Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hYt : Yᵀ = -Y := by
    rw [hY, transpose_mul, transpose_mul, transpose_transpose, hΩt]
    simp [Matrix.mul_assoc]
  clear_value α
  have h11 : N₁ᵀ * Ω * N₁ = 0 := by
    have e1 : N₁ᵀ * Ω * (N + T * β) = Y + (-2 : ℝ) • (αᵀ * W) := by
      have hR0 : R * (N + T * β) = W := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hT, Matrix.zero_mul, add_zero]
      rw [hN₁, transpose_add, Matrix.add_mul, Matrix.add_mul, ← hY, transpose_mul,
        Matrix.mul_assoc αᵀ, hJΩ, Matrix.mul_assoc, Matrix.neg_mul, Matrix.smul_mul, hR0,
        Matrix.mul_neg, Matrix.mul_smul, neg_smul]
    have e2 : N₁ᵀ * Ω * N₁ = N₁ᵀ * Ω * (N + T * β) + N₁ᵀ * Ω * J * α := by
      rw [Matrix.mul_assoc _ J, ← Matrix.mul_add, ← hN₁]
    have e3 : αᵀ * W = (1 / 4 : ℝ) • Y := by
      have h := congrArg transpose hWα
      rw [transpose_mul, transpose_transpose, transpose_smul, hYt] at h
      rw [h, smul_neg, neg_smul, neg_neg]
    rw [e2, e1, h1J, Matrix.smul_mul, hWα, e3]
    module
  have hWu : IsUnit W.det := hN.ne'.isUnit
  have hpos := det_frame_pos_of_blocks hx hn (T := T) (J := J) (N := N₁ * c) hTT hTJ hJT
    (by rw [← Matrix.mul_assoc, hT1, Matrix.zero_mul])
    (by rw [transpose_mul, Matrix.mul_assoc cᵀ, Matrix.mul_assoc cᵀ, h1T, Matrix.mul_zero]) hJJ
    (by rw [transpose_mul, Matrix.mul_assoc cᵀ, Matrix.mul_assoc cᵀ, ← Matrix.mul_assoc (N₁ᵀ * Ω),
      h11, Matrix.zero_mul, Matrix.mul_zero])
    (by rw [← Matrix.mul_assoc, hJ1, hc, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      mul_nonsing_inv _ hWu, smul_smul]; norm_num)
    (by rw [transpose_mul, Matrix.mul_assoc cᵀ, Matrix.mul_assoc cᵀ, h1J, hc, transpose_smul,
      transpose_nonsing_inv, Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hdet, smul_smul]
        norm_num)
  set U : Matrix (Fin n ⊕ (Fin 3 ⊕ Fin 3)) (Fin n ⊕ (Fin 3 ⊕ Fin 3)) ℝ :=
    fromBlocks 1 (fromCols 0 (β * c)) 0 (fromBlocks 1 (α * c) 0 c) with hU
  have hframe : frame hn T J (N₁ * c) =
      frame hn T J N * U.submatrix (frameColumns hn).symm (frameColumns hn).symm := by
    rw [frame, frame, submatrix_mul_equiv]
    congr 1
    simp [hU, fromCols_mul_fromBlocks, mul_fromCols, hN₁, Matrix.add_mul,
      Matrix.mul_assoc]
    ext i (j | j | j) <;> (simp [Matrix.fromCols]; try ring)
  rw [hframe, det_mul, det_submatrix_equiv_self, hU, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_one, one_mul, one_mul, hc, det_smul] at hpos
  refine pos_of_mul_pos_left hpos (mul_nonneg (by positivity) ?_)
  rw [det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_nonneg.2 hN.le

end Casson.HeegaardSign

end
