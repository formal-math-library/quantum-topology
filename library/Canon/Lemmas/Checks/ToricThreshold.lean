/-
Below the threshold of the toric code recovery succeeds.
-/
import Canon.ToricCode.RandomBond

/-!
# Below the threshold of the toric code recovery succeeds

Errors of a larger probability, up to `1/2`, are errors of a smaller one followed by independent
further errors.  So the least failure probability of a decoder grows with the error probability:
below the threshold it tends to zero as the size of the torus grows, and above the threshold it
does not.

See more: Dennis–Kitaev–Landahl–Preskill, *Topological quantum memory*, IV.

## Main results

* `Checks.ToricThreshold.optimalFailureProbability_mono`: more errors, more failures.
* `Checks.ToricThreshold.tendsto_iff_lt`: recovery succeeds exactly below the threshold.
-/

namespace Checks.ToricThreshold

open ToricCode CombinatorialMapB Filter Topology

variable {L : ℕ} [NeZero L] {p q r : ℝ}

section Weight

variable {ι : Type*} [Fintype ι]

/-- A sum over the two residues modulo `2` has the terms at `0` and at `1`. -/
theorem sum_zmod_two (F : ZMod 2 → ℝ) : ∑ x, F x = F 0 + F 1 :=
  Fin.sum_univ_two F

/-- The weight of a chain is not negative. -/
theorem bernoulliWeight_nonneg (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (e : ι → ZMod 2) :
    0 ≤ bernoulliWeight p e :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

variable [DecidableEq ι]

/-- The weights of all chains add up to one. -/
theorem sum_bernoulliWeight (r : ℝ) : ∑ f : ι → ZMod 2, bernoulliWeight r f = 1 := by
  simp only [bernoulliWeight]
  rw [← Fintype.prod_sum fun _ (x : ZMod 2) => if x = 0 then 1 - r else r]
  exact Finset.prod_eq_one fun _ _ => by simp [sum_zmod_two]

/-- Two rounds of independent errors are one round. -/
theorem sum_bernoulliWeight_mul (hq : q = p * (1 - r) + (1 - p) * r) (e : ι → ZMod 2) :
    ∑ f : ι → ZMod 2, bernoulliWeight r f * bernoulliWeight p (e + f) = bernoulliWeight q e := by
  simp only [bernoulliWeight, ← Finset.prod_mul_distrib, Pi.add_apply]
  rw [← Fintype.prod_sum fun i (x : ZMod 2) =>
    (if x = 0 then 1 - r else r) * if e i + x = 0 then 1 - p else p]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : e i = 0 ∨ e i = 1 := by generalize e i = x; revert x; decide
  rcases h with h | h <;> simp [sum_zmod_two, h, hq, CharTwo.add_self_eq_zero] <;> ring

end Weight

/-- The failure probability of a decoder is not negative. -/
theorem failure_nonneg (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    0 ≤ perfectSyndromeFailureProbability L p DX DZ :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (bernoulliWeight_nonneg h₀ h₁ _) (bernoulliWeight_nonneg h₀ h₁ _)

/-- The least failure probability is a lower bound. -/
theorem optimalFailureProbability_le (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L} (h : IsPerfectSyndromeDecoder L DX DZ) :
    optimalFailureProbability L p ≤ perfectSyndromeFailureProbability L p DX DZ :=
  csInf_le ⟨0, by rintro _ ⟨DX, DZ, -, rfl⟩; exact failure_nonneg h₀ h₁ DX DZ⟩ ⟨DX, DZ, h, rfl⟩

/-- There are decoders. -/
theorem exists_decoder : ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ :=
  ⟨Function.invFun (squareTorus L).boundary, Function.invFun (squareTorus L).dual.boundary,
    fun e => Function.invFun_eq ⟨e, rfl⟩, fun e => Function.invFun_eq ⟨e, rfl⟩⟩

/-- The failures of a decoder under two rounds of errors, the second of which is known. -/
theorem failure_eq_sum (hq : q = p * (1 - r) + (1 - p) * r)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    perfectSyndromeFailureProbability L q DX DZ =
      ∑ F : EdgeChain L × EdgeChain L, bernoulliWeight r F.1 * bernoulliWeight r F.2 *
        perfectSyndromeFailureProbability L p
          (fun s => DX (s + (squareTorus L).boundary F.1) + F.1)
          (fun s => DZ (s + (squareTorus L).dual.boundary F.2) + F.2) := by
  classical
  simp only [perfectSyndromeFailureProbability, Finset.sum_filter, Finset.mul_sum]
  calc
    _ = ∑ E : EdgeChain L × EdgeChain L, ∑ F : EdgeChain L × EdgeChain L,
        bernoulliWeight r F.1 * bernoulliWeight r F.2 *
          if ¬(E.1 + DX ((squareTorus L).boundary E.1) ∈ (squareTorus L).boundaries ∧
            E.2 + DZ ((squareTorus L).dual.boundary E.2) ∈ (squareTorus L).dual.boundaries) then
          bernoulliWeight p (E.1 + F.1) * bernoulliWeight p (E.2 + F.2) else 0 := by
      refine Finset.sum_congr rfl fun E _ => ?_
      split_ifs
      · simp
      · rw [← sum_bernoulliWeight_mul hq, ← sum_bernoulliWeight_mul hq, Finset.sum_mul_sum,
          Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun F _ => Fintype.sum_equiv (Equiv.addRight F) _ _ fun E => ?_
      have h {A : Type} [AddCommGroup A] [Module (ZMod 2) A] (a b : A) : a + b + b = a := by
        rw [add_assoc, ZModModule.add_self, add_zero]
      simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, map_add, h,
        add_add_add_comm _ F.1, add_add_add_comm _ F.2, ZModModule.add_self, add_zero]

/-- **More errors, more failures.** -/
theorem optimalFailureProbability_mono (h₀ : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    optimalFailureProbability L p ≤ optimalFailureProbability L q := by
  rcases hpq.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨r, hr₀, hr₁, hr⟩ : ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ q = p * (1 - r) + (1 - p) * r := by
    have h : 0 < 1 - 2 * p := by linarith
    refine ⟨(q - p) / (1 - 2 * p), div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith),
      ?_⟩
    linear_combination -div_mul_cancel₀ (q - p) h.ne'
  refine le_csInf (exists_decoder.elim fun DX ⟨DZ, hD⟩ => ⟨_, DX, DZ, hD, rfl⟩) ?_
  rintro _ ⟨DX, DZ, hD, rfl⟩
  rw [failure_eq_sum hr]
  have hsum : ∑ F : EdgeChain L × EdgeChain L,
      bernoulliWeight r F.1 * bernoulliWeight r F.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  rw [← one_mul (optimalFailureProbability L p), ← hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left
    (optimalFailureProbability_le h₀ (by linarith) ⟨fun e => ?_, fun e => ?_⟩)
    (mul_nonneg (bernoulliWeight_nonneg hr₀ hr₁ _) (bernoulliWeight_nonneg hr₀ hr₁ _))
  · have h := hD.1 (e + F.1)
    rw [map_add] at h
    rw [map_add, h, add_assoc, ZModModule.add_self, add_zero]
  · have h := hD.2 (e + F.2)
    rw [map_add] at h
    rw [map_add, h, add_assoc, ZModModule.add_self, add_zero]

/-- **Recovery succeeds exactly below the threshold.** -/
theorem tendsto_iff_lt (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hne : p ≠ optimalThreshold) :
    Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) atTop (𝓝 0) ↔
      p < optimalThreshold := by
  refine ⟨fun h => lt_of_le_of_ne (le_csSup ⟨1 / 2, fun x hx => hx.1.2.le⟩ ⟨hp, h⟩) hne,
    fun h => ?_⟩
  obtain ⟨q, ⟨hq, hlim⟩, hpq⟩ := exists_lt_of_lt_csSup (Set.nonempty_iff_ne_empty.2 fun he => by
    rw [optimalThreshold, he, Real.sSup_empty] at h
    exact h.not_gt hp.1) h
  refine squeeze_zero (fun n => Real.sInf_nonneg ?_)
    (fun n => optimalFailureProbability_mono hp.1.le hpq.le hq.2.le) hlim
  rintro _ ⟨DX, DZ, -, rfl⟩
  exact failure_nonneg hp.1.le (by linarith [hp.2]) DX DZ

end Checks.ToricThreshold
