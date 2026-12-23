import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Tactic.NormNum.Prime

/-!
# Cusp forms of weight two at level eleven

A cusp form of weight two for `Γ₀(11)` whose first coefficient vanishes is zero, because its norm
to `SL(2, ℤ)` has weight `24` and order at least `3` at the cusp. So these forms are the multiples
of one of them.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.eq_zero_of_coeff_eq_zero`
* `ComplementaryLemmas.WeightTwoPeriods.eq_zero_of_coeff_one_eq_zero`
* `ComplementaryLemmas.WeightTwoPeriods.coeff_one_smul_eq`
-/

noncomputable section

open UpperHalfPlane hiding I
open CongruenceSubgroup Filter Asymptotics Topology
open scoped MatrixGroups ModularForm Pointwise Real

namespace ComplementaryLemmas.WeightTwoPeriods

/-- A form that is `o(‖q‖ᵐ)` at the cusp has no coefficient of degree at most `m`. -/
theorem coeff_eq_zero_of_isLittleO {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (F : ModularForm Γ k)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) {m n : ℕ}
    (hF : (F : ℍ → ℂ) =o[atImInfty] fun τ => ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ^ m)
    (hn : n ≤ m) : (qExpansion 1 F).coeff n = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (hF.bound hε)
  set t : ℝ := max A 1
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_max_right A 1)
  rw [zero_add, ModularFormClass.qExpansion_coeff_eq_intervalIntegral F one_pos h1 n ht0,
    Complex.ofReal_one, div_one, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun u _ => ?_).trans (by simp)
  set τ : ℍ := ⟨u + t * Complex.I, by simpa using ht0⟩
  have hτ : (τ : ℂ) = u + t * Complex.I := rfl
  have hFb := hA τ (by
    change A ≤ (u + t * Complex.I).im
    simp [t])
  simp only [Set.mem_ofPred_eq, norm_pow, norm_norm, hτ] at hFb
  have r0 : 0 < ‖Function.Periodic.qParam 1 (u + t * Complex.I)‖ :=
    norm_pos_iff.2 (Function.Periodic.qParam_ne_zero _)
  have r1 : ‖Function.Periodic.qParam 1 (u + t * Complex.I)‖ ≤ 1 :=
    (Function.Periodic.norm_qParam_lt_one one_pos (by simpa using ht0)).le
  rw [norm_mul, norm_div, norm_one, norm_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  refine hFb.trans ?_
  gcongr ε * ?_
  exact pow_le_pow_of_le_one r0.le r1 hn

/-- A form without coefficients of degree less than `m` is `O(‖q‖ᵐ)` at the cusp. -/
theorem isBigO_of_coeff_eq_zero {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : CuspForm Γ k)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) {m : ℕ} (hm : ∀ n < m, (qExpansion 1 f).coeff n = 0) :
    (f : ℍ → ℂ) =O[atImInfty] fun τ => ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ^ m := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hp := (hasFPowerSeries_cuspFunction f one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos h1) fun τ => by
      simpa [smul_eq_mul] using
        ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ).hasFPowerSeriesAt
  have hO := hp.isBigO_sub_partialSum_pow m
  have hps : ∀ y, (qExpansionFormalMultilinearSeries 1 f).partialSum m y = 0 := fun y =>
    Finset.sum_eq_zero fun i hi => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
        qExpansionFormalMultilinearSeries_coeff, hm i (Finset.mem_range.1 hi), smul_zero]
  simp only [hps, sub_zero, zero_add] at hO
  exact (hO.comp_tendsto (qParam_tendsto_atImInfty one_pos)).congr_left fun τ =>
    SlashInvariantFormClass.eq_cuspFunction f τ h1 one_ne_zero

/-- A cusp form of weight `2` for a group with at least two cosets in `SL(2, ℤ)` whose coefficients
of degree less than `m` vanish is zero, if the index is less than `6 (m + 1)`: its norm to
`SL(2, ℤ)` is `o(qᵐ)`. -/
theorem eq_zero_of_coeff_eq_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (hS : ModularGroup.S ∉ Γ) {m : ℕ}
    (hcard : Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) < 6 * (m + 1))
    (f : CuspForm Γ 2) (hf : ∀ n < m, (qExpansion 1 f).coeff n = 0) : f = 0 := by
  classical
  let := Fintype.ofFinite (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  have hΓ1 : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
    exact AddSubgroup.mem_zmultiples 1
  have hSL : IsCusp OnePoint.infty 𝒮ℒ :=
    Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL
  have hz : ∀ q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ,
      IsZeroAtImInfty (SlashInvariantForm.quotientFunc f q) := by
    refine Quotient.ind fun ⟨r, hr⟩ => ?_
    have hc : IsCusp OnePoint.infty (ConjAct.toConjAct r⁻¹⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))) := by
      simpa using hSL.of_isFiniteRelIndex_conj (𝒢 := (Γ : Subgroup (GL (Fin 2) ℝ))) hr
    exact OnePoint.isZeroAt_infty_iff.mp ((CuspForm.translate f r⁻¹).zero_at_cusps' hc)
  let e : 𝒮ℒ := ⟨Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S, ModularGroup.S, rfl⟩
  set q₁ : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ := QuotientGroup.mk 1
  set q₂ : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ := QuotientGroup.mk e
  have hq : q₂ ≠ q₁ := fun h => by
    rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, Subgroup.mem_subgroupOf] at h
    obtain ⟨x, hx, hxe⟩ := h
    exact hS ((Matrix.SpecialLinearGroup.mapGL_injective hxe : x = ModularGroup.S) ▸ hx)
  have h1 : SlashInvariantForm.quotientFunc f q₁ = ⇑f := by simp [q₁]
  have hsplit : ⇑(ModularForm.norm 𝒮ℒ f) = ⇑f * (SlashInvariantForm.quotientFunc f q₂ *
      ∏ q ∈ (Finset.univ.erase q₁).erase q₂, SlashInvariantForm.quotientFunc f q) := by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩), ← h1,
      Finset.mul_prod_erase _ _ (Finset.mem_univ q₁)]
    rfl
  have hrest : ZeroAtFilter atImInfty (SlashInvariantForm.quotientFunc f q₂ *
      ∏ q ∈ (Finset.univ.erase q₁).erase q₂, SlashInvariantForm.quotientFunc f q) :=
    (hz _).mul_boundedAtFilter (BoundedAtFilter.prod _ fun q _ => (hz q).boundedAtFilter)
  have hFo : (⇑(ModularForm.norm 𝒮ℒ f)) =o[atImInfty]
      fun τ : ℍ => ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ^ m := by
    have := (isBigO_of_coeff_eq_zero f hΓ1 hf).mul_isLittleO ((isLittleO_one_iff ℝ).2 hrest)
    simp only [mul_one] at this
    rw [hsplit]
    exact this
  have hF0 : ModularForm.norm 𝒮ℒ f = 0 := by
    refine ModularForm.sturm_bound_levelOne (lt_of_lt_of_le ?_ (PowerSeries.nat_le_order _ (m + 1)
      fun n hn => coeff_eq_zero_of_isLittleO _ one_mem_strictPeriods_SL hFo (by omega)))
    have h12 : (2 * (Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℤ)).toNat
        / 12 < m + 1 := by omega
    exact_mod_cast h12
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).1 hF0)

/-- The group `Γ₀(p)` has at most `p + 1` cosets in `SL(2, ℤ)`: the first column modulo `p` is a
point of the projective line. -/
theorem card_quotient_gamma0_le (p : ℕ) [Fact p.Prime] : Nat.card
    (𝒮ℒ ⧸ ((Gamma0 p : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) ≤ p + 1 := by
  classical
  choose γ hγ using fun x : 𝒮ℒ => x.2
  let c : 𝒮ℒ ⧸ ((Gamma0 p : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ →
      Option (ZMod p) := fun q =>
    if ((γ q.out 0 0 : ℤ) : ZMod p) = 0 then none else
      some (((γ q.out 1 0 : ℤ) : ZMod p) / ((γ q.out 0 0 : ℤ) : ZMod p))
  have hinj : Function.Injective c := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
      Subgroup.coe_inv, ← hγ q.out, ← hγ q'.out]
    rw [← map_inv, ← map_mul]
    refine ⟨_, Gamma0_mem.2 ?_, rfl⟩
    have key : (((γ q.out)⁻¹ * γ q'.out : SL(2, ℤ)) 1 0 : ℤ) =
        -(γ q.out 1 0) * γ q'.out 0 0 + γ q.out 0 0 * γ q'.out 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
    rw [key]
    push_cast
    simp only [c] at h
    split_ifs at h with h0 h0' h0'
    · rw [h0, h0']; ring
    · rw [Option.some_inj, div_eq_div_iff h0 h0'] at h
      linear_combination -h
  calc _ ≤ Nat.card (Option (ZMod p)) := Nat.card_le_card_of_injective c hinj
    _ = p + 1 := by simp

/-- A cusp form of weight `2` for `Γ₀(11)` whose first coefficient vanishes is zero. -/
theorem eq_zero_of_coeff_one_eq_zero (f : CuspForm (Gamma0 11) 2)
    (hf : (qExpansion 1 f).coeff 1 = 0) : f = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hT : ModularGroup.T ∈ Gamma0 11 := Gamma0_mem.2 (by simp [ModularGroup.T])
  have hS : ModularGroup.S ∉ Gamma0 11 := fun h => by
    have h' := Gamma0_mem.1 h
    revert h'
    decide
  refine eq_zero_of_coeff_eq_zero (m := 2) _ hT hS
    (lt_of_le_of_lt (card_quotient_gamma0_le 11) (by norm_num)) f fun n hn => ?_
  interval_cases n
  · exact CuspFormClass.qExpansion_coeff_zero f one_pos (by simp)
  · exact hf

/-- Two cusp forms of weight `2` for `Γ₀(11)` are proportional. -/
theorem coeff_one_smul_eq (f g : CuspForm (Gamma0 11) 2) :
    (qExpansion 1 f).coeff 1 • g = (qExpansion 1 g).coeff 1 • f := by
  have h1 : (1 : ℝ) ∈ (Gamma0 11 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  refine sub_eq_zero.1 (eq_zero_of_coeff_one_eq_zero _ ?_)
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos h1, FunLike.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos h1, ModularForm.qExpansion_smul one_pos h1, map_sub,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

end ComplementaryLemmas.WeightTwoPeriods

end
