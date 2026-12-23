/-
The modified Macdonald functions as a basis, and the expansion of a function in the fixed points.
-/
import Canon.Lemmas.EllipticHall.FixedPoint.Modified
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointFormula
import Canon.Lemmas.SkeinStructure.EllipticHall.DegreeTwist

/-!
# The fixed-point basis

For independent parameters the modified Macdonald functions form a basis, so every function has
one expansion in fixed points; that of a homogeneous function only involves its degree.

## Main results

* `EllipticHall.FixedPoint.powerSumScaling_powerSum`: the scaling on power sums.
* `EllipticHall.FixedPoint.existsUnique_isModifiedMacdonald`: one modified function per diagram.
* `EllipticHall.FixedPoint.existsUnique_isFixedPointExpansion`: one expansion per function.
* `EllipticHall.FixedPoint.exists_homogeneous_expansion`: the expansion of a homogeneous function.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open MvPolynomial SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation
open EllipticHall.HallAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- The scaling multiplies `p_k` by `c k`. -/
theorem powerSumScaling_powerSum (c : ℕ → K) {k : ℕ} (hk : 0 < k) :
    powerSumScaling c (powerSum K k) = c k • powerSum K k := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := specializePowerSum_apply_powerSum (fun j => c j • powerSum K j) k
  conv_lhs => rw [← map_powerSum_ringHom (algebraMap ℚ K) (k + 1)]
  rw [powerSumScaling, aeval_map_algebraMap]
  exact h

/-- Scalings with inverse factors are inverse to each other. -/
theorem powerSumScaling_comp {c d : ℕ → K} (h : ∀ k, 0 < k → c k * d k = 1) :
    (powerSumScaling c).comp (powerSumScaling d) = AlgHom.id K _ :=
  algHom_ext_powerSum fun k hk => by
    rw [AlgHom.comp_apply, powerSumScaling_powerSum d hk, map_smul, powerSumScaling_powerSum c hk,
      smul_smul, mul_comm, h k hk, one_smul, AlgHom.id_apply]

/-- A scaling keeps homogeneity. -/
theorem isWeightedHomogeneous_powerSumScaling (c : ℕ → K) {f : MvPolynomial ℕ K} {D : ℕ}
    (hf : IsWeightedHomogeneous partWeight f D) :
    IsWeightedHomogeneous partWeight (powerSumScaling c f) D := by
  have hc : ∀ k, IsWeightedHomogeneous partWeight
      (completeOfPowerSum (fun j => c j • powerSum K j) k) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
        simp only [completeOfPowerSum]
        exact isWeightedHomogeneous_one _ _
      | succ k =>
        rw [completeOfPowerSum]
        show _ ∈ weightedHomogeneousSubmodule K partWeight _
        rw [← Rat.cast_smul_eq_qsmul K]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
        have h : IsWeightedHomogeneous partWeight (c ((i : ℕ) + 1) • powerSum K ((i : ℕ) + 1) *
            completeOfPowerSum (fun j => c j • powerSum K j) (k - i)) ((i : ℕ) + 1 + (k - i)) :=
          IsWeightedHomogeneous.mul ((weightedHomogeneousSubmodule K partWeight _).smul_mem _
            (isWeightedHomogeneous_powerSum K _)) (ih (k - (i : ℕ)) (by omega))
        rwa [show (i : ℕ) + 1 + (k - i) = k + 1 by omega] at h
  exact isWeightedHomogeneous_aeval (fun m => hc (m + 1)) hf

variable {r v : Kˣ}

omit [CharZero K] in
/-- The inverse second parameter is independent of the first as well. -/
theorem independentParameters_inv_right {q w : Kˣ} (h : IndependentParameters q w) :
    IndependentParameters q w⁻¹ := by
  unfold IndependentParameters at h ⊢
  convert h.comp (fun p : ℤ × ℤ => (p.1, -p.2))
    (fun a b hab => by simpa [Prod.ext_iff] using hab) using 1
  funext p
  simp [zpow_neg]

variable (hgen : IndependentParameters (r ^ 2) v) {q t : K} (hq : q = (r : K) ^ 2)
  (ht : t = (v : K) ^ 2)

include hgen hq ht

omit [CharZero K] hq in
/-- Neither factor of the plethysm vanishes. -/
theorem one_sub_inv_pow_ne_zero {k : ℕ} (hk : 0 < k) : 1 - t⁻¹ ^ k ≠ 0 := by
  rw [sub_ne_zero, ne_comm, inv_pow, ne_eq, inv_eq_one, ht]
  exact (Macdonald.pow_ne_one_of_independent hgen k hk).2

omit [CharZero K] in
/-- The factor of the integral form is not zero. -/
theorem integralFormFactor_ne_zero (μ : YoungDiagram) : integralFormFactor q t⁻¹ μ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 fun h => ?_
  have hb' : b.1 < μ.colLen b.2 :=
    YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb)
  have h' := (independentParameters_inv_right hgen).eq_zero
    (a := ((μ.rowLen b.1 - b.2 - 1 : ℕ) : ℤ)) (b := ((2 * (μ.colLen b.2 - b.1) : ℕ) : ℤ))
    (Units.ext (by
      rw [Units.val_one, Units.val_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, pow_mul,
        inv_pow (v : K), ← hq, ← ht]
      exact h.symm))
  omega

/-- The modified Macdonald functions are scaled Macdonald functions of `(q, t⁻¹)`, and those form
a basis. -/
theorem exists_modifiedFamily :
    ∃ P H : YoungDiagram → MvPolynomial ℕ K,
      (∀ μ F, IsMacdonaldFunction q t⁻¹ μ F ↔ F = P μ) ∧
      (∀ μ F, IsModifiedMacdonald q t μ F ↔ F = H μ) ∧
      (∀ μ, H μ = (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ) •
        powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (P μ)) ∧
      Submodule.span K (Set.range H) = ⊤ ∧ LinearIndependent K H := by
  obtain ⟨P, hP, hspan, hli, -⟩ :=
    Macdonald.exists_macdonaldFamily (independentParameters_inv_right hgen)
  rw [Units.val_inv_eq_inv_val, inv_pow, ← ht, ← hq] at hP
  set Θ := powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹ with hΘ
  set Θ' := powerSumScaling fun k => 1 - t⁻¹ ^ k with hΘ'
  have h1 : Θ.comp Θ' = AlgHom.id K _ := powerSumScaling_comp fun k hk =>
    inv_mul_cancel₀ (one_sub_inv_pow_ne_zero hgen ht hk)
  have h2 : Θ'.comp Θ = AlgHom.id K _ := powerSumScaling_comp fun k hk =>
    mul_inv_cancel₀ (one_sub_inv_pow_ne_zero hgen ht hk)
  set E := AlgEquiv.ofAlgHom Θ Θ' h1 h2
  have ha : ∀ μ : YoungDiagram,
      IsUnit (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ) := fun μ =>
    isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (ht ▸ pow_ne_zero 2 v.ne_zero))
      (integralFormFactor_ne_zero hgen hq ht μ))
  set B := ((Module.Basis.mk hli hspan.ge).map E.toLinearEquiv).isUnitSMul ha with hB
  have hB' : ∀ μ, B μ = (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ) • Θ (P μ) :=
    fun μ => by simp [hB, E, Module.Basis.isUnitSMul_apply, Module.Basis.map_apply, Module.Basis.mk_apply]
  refine ⟨P, B, hP, fun μ F => ⟨?_, ?_⟩, hB', B.span_eq, B.linearIndependent⟩
  · rintro ⟨P', hP', rfl⟩
    rw [hB', (hP μ P').1 hP']
  · rintro rfl
    exact ⟨P μ, (hP μ _).2 rfl, hB' μ⟩

/-- Every diagram has exactly one modified Macdonald function. -/
theorem existsUnique_isModifiedMacdonald (μ : YoungDiagram) :
    ∃! H, IsModifiedMacdonald q t μ H := by
  obtain ⟨-, H, -, hH, -⟩ := exists_modifiedFamily hgen hq ht
  exact ⟨H μ, (hH μ _).2 rfl, fun F hF => (hH μ F).1 hF⟩

omit hgen hq ht in
/-- An expansion in fixed points is one in the family of modified functions. -/
theorem isFixedPointExpansion_iff {H : YoungDiagram → MvPolynomial ℕ K}
    (hH : ∀ μ F, IsModifiedMacdonald q t μ F ↔ F = H μ) {f : MvPolynomial ℕ K}
    {c : YoungDiagram →₀ K} :
    IsFixedPointExpansion q t f c ↔ f = c.sum fun μ a => a • H μ := by
  refine ⟨fun h => ?_, fun h => ⟨H, fun μ _ => (hH μ _).2 rfl, h⟩⟩
  obtain ⟨H', hH', rfl⟩ := h
  exact Finsupp.sum_congr fun μ hμ => by rw [(hH μ _).1 (hH' μ hμ)]

/-- Every function has exactly one expansion in fixed points. -/
theorem existsUnique_isFixedPointExpansion (f : MvPolynomial ℕ K) :
    ∃! c, IsFixedPointExpansion q t f c := by
  obtain ⟨-, H, -, hH, -, hspan, hli⟩ := exists_modifiedFamily hgen hq ht
  set B := Module.Basis.mk hli hspan.ge with hB
  have hBH : ∀ μ, B μ = H μ := fun μ => Module.Basis.mk_apply _ _ μ
  refine ⟨B.repr f, (isFixedPointExpansion_iff hH).2 ?_, fun c hc => ?_⟩
  · conv_lhs => rw [← B.linearCombination_repr f]
    simp [Finsupp.linearCombination_apply, hBH]
  · rw [(isFixedPointExpansion_iff hH).1 hc]
    have : (c.sum fun μ a => a • H μ) = Finsupp.linearCombination K B c := by
      simp [Finsupp.linearCombination_apply, hBH]
    rw [this, B.repr_linearCombination]

/-- A homogeneous function is a combination of the fixed points of its degree. -/
theorem exists_homogeneous_expansion {f : MvPolynomial ℕ K} {D : ℕ}
    (hf : IsWeightedHomogeneous partWeight f D) :
    ∃ c : YoungDiagram →₀ K, (∀ μ ∈ c.support, μ.cells.card = D) ∧
      IsFixedPointExpansion q t f c := by
  classical
  obtain ⟨P, H, hP, hH, hHP, hspan, hli⟩ := exists_modifiedFamily hgen hq ht
  have hhom : ∀ μ, IsWeightedHomogeneous partWeight (H μ) μ.cells.card := fun μ => by
    rw [hHP]
    exact (weightedHomogeneousSubmodule K partWeight _).smul_mem _
      (isWeightedHomogeneous_powerSumScaling _
        (isWeightedHomogeneous_of_isMacdonaldFunction ((hP μ _).2 rfl)))
  obtain ⟨c, hc, -⟩ := existsUnique_isFixedPointExpansion hgen hq ht f
  refine ⟨c.filter fun μ => μ.cells.card = D, fun μ hμ => ?_,
    (isFixedPointExpansion_iff hH).2 ?_⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hμ
    exact hμ.2
  · rw [isFixedPointExpansion_iff hH] at hc
    conv_lhs => rw [← hf.weightedHomogeneousComponent_same, hc]
    rw [Finsupp.sum, map_sum, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul]
    split_ifs with h
    · rw [Finsupp.filter_apply, if_pos h]
      have hμ := (hhom μ).weightedHomogeneousComponent_same
      rw [h] at hμ
      rw [hμ]
    · rw [(hhom μ).weightedHomogeneousComponent_ne _ (Ne.symm h), smul_zero]

end EllipticHall.FixedPoint

end
