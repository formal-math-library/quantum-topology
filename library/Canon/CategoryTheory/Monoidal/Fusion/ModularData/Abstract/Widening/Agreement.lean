import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract

noncomputable section

open Matrix

namespace ModularDataAbstractAgreement

/-- For `c ≠ 0`, the matrix `c • S̃` is symmetric if and only if `S̃` is. Lemma for
`ModularFusionRule` of `Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract` (the symmetry of
`S̃` and of `S`).
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2).
Catalogue: qt-def-modular-fusion-rule. -/
theorem smul_isSymm_iff {n : Type*} {c : ℂ} (hc : c ≠ 0) (A : Matrix n n ℂ) :
    (c • A).IsSymm ↔ A.IsSymm := by
  refine ⟨fun h => ?_, fun h => h.smul c⟩
  have h' := h.smul c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
/-- For `S̃` with `s̃₀₀ = 1` and `s̃_{i,ĵ} = conj s̃_{i,j}` (RSW Definition 2.1(2)(a)), the sum
`∑ s̃_{i0}²` has imaginary part `0` and real part at least `1`; so its real root `D` is positive.
Lemma on `ModularFusionRule` of `Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2).
Catalogue: qt-def-modular-fusion-rule. -/
theorem sum_sq_im_eq_zero_and_one_le_re_of_dual (Λ : LabelSet L) (S : Matrix L L ℂ)
    (h0 : S Λ.unit Λ.unit = 1) (ha : ∀ i j, S i (Λ.dual j) = star (S i j)) :
    (∑ i, S i Λ.unit ^ 2).im = 0 ∧ 1 ≤ (∑ i, S i Λ.unit ^ 2).re := by
  have hreal (i : L) : (S i Λ.unit).im = 0 := by
    have h := ha i Λ.unit
    rw [Λ.dual_unit] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hsq (i : L) : S i Λ.unit ^ 2 = (((S i Λ.unit).re ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, hreal i, mul_zero, sub_zero, Complex.ofReal_re]
    · simp only [sq, Complex.mul_im, hreal i, mul_zero, zero_mul, add_zero, Complex.ofReal_im]
  rw [Finset.sum_congr rfl fun i _ => hsq i, ← Complex.ofReal_sum, Complex.ofReal_im,
    Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  calc (1 : ℝ) = (S Λ.unit Λ.unit).re ^ 2 := by rw [h0, Complex.one_re, one_pow]
    _ ≤ ∑ i, (S i Λ.unit).re ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (S i Λ.unit).re) (Finset.mem_univ Λ.unit)

/-- For a modular fusion rule `(N; S̃)`, `∑ s̃_{i0}²` has imaginary part `0` and real part at least
`1`. Lemma on `ModularFusionRule` of `Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2).
Catalogue: qt-def-modular-fusion-rule. -/
theorem ModularFusionRule.sum_sq_im_eq_zero_and_one_le_re {Λ : LabelSet L}
    (F : ModularFusionRule Λ) :
    (∑ i, F.sTilde i Λ.unit ^ 2).im = 0 ∧ 1 ≤ (∑ i, F.sTilde i Λ.unit ^ 2).re :=
  sum_sq_im_eq_zero_and_one_le_re_of_dual Λ F.sTilde F.sTilde_unit_unit F.sTilde_dual

/-- The scalar of the field `unitary` of a modular fusion rule is `D⁻¹`, `D` the total quantum
order; the matrix `S = S̃ / D` is unitary and symmetric. Lemma on `ModularFusionRule` of
`Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2).
Catalogue: qt-def-modular-fusion-rule. -/
theorem inv_totalQuantumOrder_smul_sTilde {Λ : LabelSet L} (F : ModularFusionRule Λ) :
    (Real.sqrt (∑ i, F.sTilde i Λ.unit ^ 2).re : ℂ)⁻¹ = (F.totalQuantumOrder : ℂ)⁻¹ ∧
      (F.totalQuantumOrder : ℂ)⁻¹ • F.sTilde ∈ unitaryGroup L ℂ ∧
        ((F.totalQuantumOrder : ℂ)⁻¹ • F.sTilde).IsSymm :=
  ⟨rfl, F.unitary, F.isSymm.smul _⟩

/-- The global quantum dimension `D² = ∑ d_i²` of a modular fusion rule has imaginary part `0`
and real part at least `1`. Lemma on `ModularFusionRule.globalQuantumDim` of
`Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2), continued.
Catalogue: qt-def-quantum-dimension-6. -/
theorem globalQuantumDim_im_eq_zero_and_one_le_re {Λ : LabelSet L} (F : ModularFusionRule Λ) :
    F.globalQuantumDim.im = 0 ∧ 1 ≤ F.globalQuantumDim.re :=
  sum_sq_im_eq_zero_and_one_le_re_of_dual Λ F.sTilde F.sTilde_unit_unit F.sTilde_dual

/-- The total quantum order `D` squares, in `ℂ`, to the global quantum dimension, `D² = ∑ d_i²`,
and `D ≠ 0`; the scalar of the field `unitary` is `D⁻¹`. Lemma on
`ModularFusionRule.totalQuantumOrder` of
`Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(2), continued.
Catalogue: qt-def-quantum-dimension-6. -/
theorem totalQuantumOrder_cast_sq {Λ : LabelSet L} (F : ModularFusionRule Λ) :
    (F.totalQuantumOrder : ℂ) ^ 2 = F.globalQuantumDim ∧ F.totalQuantumOrder ≠ 0 ∧
      (Real.sqrt (∑ i, F.sTilde i Λ.unit ^ 2).re : ℂ)⁻¹ = (F.totalQuantumOrder : ℂ)⁻¹ := by
  obtain ⟨him, hre⟩ := globalQuantumDim_im_eq_zero_and_one_le_re F
  have hD : F.totalQuantumOrder ^ 2 = F.globalQuantumDim.re :=
    Real.sq_sqrt (le_trans zero_le_one hre)
  refine ⟨?_, fun h0 => ?_, rfl⟩
  · apply Complex.ext
    · rw [← Complex.ofReal_pow, Complex.ofReal_re, hD]
    · rw [← Complex.ofReal_pow, Complex.ofReal_im, him]
  · rw [h0, sq, zero_mul] at hD
    linarith

/-- In a modular symbol `S = s₀₀ • S̃`. Lemma on `ModularSymbol` of
`Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(3).
Catalogue: qt-def-modular-symbol. -/
theorem ModularSymbol.S_eq_smul_sTilde {Λ : LabelSet L} (M : ModularSymbol Λ) :
    M.S = M.S Λ.unit Λ.unit • M.sTilde := by
  have hs0 : M.S Λ.unit Λ.unit ≠ 0 := by
    intro h0
    have h := congrFun (congrFun M.sTilde_eq Λ.unit) Λ.unit
    rw [M.sTilde_unit_unit, Matrix.smul_apply, h0, _root_.inv_zero, zero_smul] at h
    exact one_ne_zero h
  rw [M.sTilde_eq, smul_smul, mul_inv_cancel₀ hs0, one_smul]

/-- In a modular symbol `s₀₀ = 1/D` or `s₀₀ = -1/D`, `D` the total quantum order (derived from
`S² = C`). Lemma on `ModularSymbol` of `Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(3).
Catalogue: qt-def-modular-symbol. -/
theorem ModularSymbol.S_unit_unit_eq {Λ : LabelSet L} (M : ModularSymbol Λ) :
    M.S Λ.unit Λ.unit = (M.totalQuantumOrder : ℂ)⁻¹ ∨
      M.S Λ.unit Λ.unit = -(M.totalQuantumOrder : ℂ)⁻¹ := by
  obtain ⟨hD2, hD0, -⟩ := totalQuantumOrder_cast_sq M.toModularFusionRule
  have hD0' : (M.totalQuantumOrder : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0
  set s := M.S Λ.unit Λ.unit with hs
  set D : ℂ := (M.totalQuantumOrder : ℂ) with hDdef
  have hC : (M.S ^ 2) Λ.unit Λ.unit = 1 := by
    rw [M.S_sq]
    simp only [LabelSet.chargeConjugation, of_apply, Λ.dual_unit, if_true]
  have hS2 : (M.S ^ 2) Λ.unit Λ.unit = s ^ 2 * D ^ 2 := by
    rw [hD2, ModularFusionRule.globalQuantumDim, ModularSymbol.S_eq_smul_sTilde M, ← hs, smul_pow,
      Matrix.smul_apply, smul_eq_mul, sq M.sTilde, mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ModularFusionRule.quantumDim, sq, ← M.isSymm.apply Λ.unit j]
  rw [hC] at hS2
  have hprod : (s * D - 1) * (s * D + 1) = 0 := by linear_combination -hS2
  rcases mul_eq_zero.mp hprod with h | h
  · left
    exact eq_inv_of_mul_eq_one_left (by linear_combination h)
  · right
    rw [← inv_neg]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)

/-- In a modular symbol the matrix `S` is unitary (condition (3) of RSW's definition). This is
derived from `S² = C` and the unitarity of `S̃ / D`.
See more: rowell-stong-wang-classification-mtc, Definition 2.1(3).
Catalogue: qt-def-modular-symbol. -/
theorem ModularSymbol.S_mem_unitaryGroup {Λ : LabelSet L} (M : ModularSymbol Λ) :
    M.S ∈ unitaryGroup L ℂ := by
  have hU := (inv_totalQuantumOrder_smul_sTilde M.toModularFusionRule).2.1
  rcases ModularSymbol.S_unit_unit_eq M with h | h
  · rw [ModularSymbol.S_eq_smul_sTilde M, h]
    exact hU
  · rw [ModularSymbol.S_eq_smul_sTilde M, h, neg_smul, mem_unitaryGroup_iff, star_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact mem_unitaryGroup_iff.mp hU

end ModularDataAbstractAgreement
