/-
Linear changes of variables in the integral of `β α'` of piecewise `C¹` functions.
-/
import Canon.Lemmas.Analysis.PiecewiseStieltjes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Sort

/-!
# Linear changes of variables in `∫ β α'`

For real functions `α`, `β`, piecewise `C¹` on `[a, b]`, and real numbers with `p s - q r = 1`, the
functions `p α + q β` and `r α + s β` are piecewise `C¹` and
`(r α + s β) (p α + q β)'` is `β α'` plus the derivative of
`q r α β + p r α² / 2 + q s β² / 2`.

## Main results

* `IsPiecewiseContDiffOn.exists_common_division`: a common division.
* `IsPiecewiseContDiffOn.linearCombination`: linear combinations are piecewise `C¹`.
* `IsPiecewiseContDiffOn.integral_linearCombination`: the change of the integral.
-/

open Set MeasureTheory

namespace IsPiecewiseContDiffOn

variable {α β : ℝ → ℝ} {a b : ℝ}

/-- Two piecewise `C¹` functions are `C¹` on the intervals of one division. -/
theorem exists_common_division (hα : IsPiecewiseContDiffOn α a b)
    (hβ : IsPiecewiseContDiffOn β a b) :
    ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), Monotone τ ∧ τ 0 = a ∧ τ (Fin.last m) = b ∧
      ∀ i : Fin m, ContDiffOn ℝ 1 α (Icc (τ i.castSucc) (τ i.succ)) ∧
        ContDiffOn ℝ 1 β (Icc (τ i.castSucc) (τ i.succ)) := by
  classical
  obtain ⟨mα, τ, hτ, hτ0, hτm, hf⟩ := hα
  obtain ⟨mβ, σ, hσ, hσ0, hσm, hg⟩ := hβ
  set P : Finset ℝ := Finset.univ.image τ ∪ Finset.univ.image σ with hP
  have hτP : ∀ k, τ k ∈ P := fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hσP : ∀ k, σ k ∈ P := fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hle : ∀ x ∈ P, a ≤ x ∧ x ≤ b := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hτ0 ▸ hτ (Fin.zero_le k), hτm ▸ hτ (Fin.le_last k)⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hσ0 ▸ hσ (Fin.zero_le k), hσm ▸ hσ (Fin.le_last k)⟩
  have hne : P.Nonempty := ⟨_, hτP 0⟩
  obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 := ⟨P.card - 1, by have := hne.card_pos; omega⟩
  set e := P.orderEmbOfFin hm
  have hmem : ∀ k, e k ∈ P := P.orderEmbOfFin_mem hm
  have hsurj : ∀ x ∈ P, ∃ k, e k = x := fun x hx => by
    have : x ∈ range e := by rw [P.range_orderEmbOfFin]; exact hx
    exact this
  have h0 : e 0 = a := by
    obtain ⟨k, hk⟩ := hsurj a (hτ0 ▸ hτP 0)
    exact le_antisymm (hk ▸ e.monotone (Fin.zero_le k)) (hle _ (hmem 0)).1
  have hlast : e (Fin.last m) = b := by
    obtain ⟨k, hk⟩ := hsurj b (hτm ▸ hτP (Fin.last _))
    exact le_antisymm (hle _ (hmem _)).2 (hk ▸ e.monotone (Fin.le_last k))
  -- between consecutive points of `P` there is no point of a division
  have hfind : ∀ {μ : ℕ} (ν : Fin (μ + 1) → ℝ), ν 0 = a → ν (Fin.last μ) = b →
      (∀ k, ν k ∈ P) → ∀ i : Fin m, ∃ j : Fin μ,
        Icc (e i.castSucc) (e i.succ) ⊆ Icc (ν j.castSucc) (ν j.succ) := by
    intro μ ν hν0 hνm hνP i
    have hlt : e i.castSucc < e i.succ := e.strictMono i.castSucc_lt_succ
    suffices ∀ k : Fin (μ + 1), e i.castSucc < ν k →
        ∃ j : Fin μ, Icc (e i.castSucc) (e i.succ) ⊆ Icc (ν j.castSucc) (ν j.succ) from
      this _ (hνm.symm ▸ hlt.trans_le (hle _ (hmem _)).2)
    intro k
    induction k using Fin.induction with
    | zero => exact fun h => absurd (hν0 ▸ h) (hle _ (hmem _)).1.not_gt
    | succ j ih =>
      intro hj
      by_cases hc : e i.castSucc < ν j.castSucc
      · exact ih hc
      obtain ⟨k, hk⟩ := hsurj _ (hνP j.succ)
      refine ⟨j, Icc_subset_Icc (not_lt.1 hc) (hk ▸ e.monotone ?_)⟩
      exact Fin.castSucc_lt_iff_succ_le.1 (e.lt_iff_lt.1 (hk ▸ hj))
  refine ⟨m, e, e.monotone, h0, hlast, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hfind τ hτ0 hτm hτP i
  obtain ⟨k, hk⟩ := hfind σ hσ0 hσm hσP i
  exact ⟨(hf j).mono hj, (hg k).mono hk⟩

/-- A linear combination of piecewise `C¹` functions is piecewise `C¹`. -/
theorem linearCombination (hα : IsPiecewiseContDiffOn α a b) (hβ : IsPiecewiseContDiffOn β a b)
    (p q : ℝ) : IsPiecewiseContDiffOn (fun t => p * α t + q * β t) a b := by
  obtain ⟨m, τ, hτ, h0, hm, h⟩ := hα.exists_common_division hβ
  exact ⟨m, τ, hτ, h0, hm, fun i =>
    (contDiffOn_const.mul (h i).1).add (contDiffOn_const.mul (h i).2)⟩

/-- **The change of the integral `∫ β α'` under a change of variables of determinant one.** -/
theorem integral_linearCombination (hα : IsPiecewiseContDiffOn α a b)
    (hβ : IsPiecewiseContDiffOn β a b) {p q r s : ℝ} (hdet : p * s - q * r = 1) :
    ∫ t in a..b, (r * α t + s * β t) * deriv (fun t => p * α t + q * β t) t =
      (∫ t in a..b, β t * deriv α t) +
        (q * r * (α b * β b - α a * β a) + p * r / 2 * (α b ^ 2 - α a ^ 2) +
          q * s / 2 * (β b ^ 2 - β a ^ 2)) := by
  set F : ℝ → ℝ := fun t => q * r * (α t * β t) + p * r / 2 * α t ^ 2 + q * s / 2 * β t ^ 2
    with hF
  set A : ℝ → ℝ := fun t => (r * α t + s * β t) * deriv (fun t => p * α t + q * β t) t
  set B : ℝ → ℝ := fun t => β t * deriv α t
  obtain ⟨m, τ, hτ, h0, hm, hd⟩ := hα.exists_common_division hβ
  suffices ∀ k : Fin (m + 1), IntervalIntegrable A volume a (τ k) ∧
      IntervalIntegrable B volume a (τ k) ∧
      ∫ t in a..τ k, A t = (∫ t in a..τ k, B t) + (F (τ k) - F a) by
    obtain ⟨-, -, h⟩ := this (Fin.last m)
    rw [hm] at h
    rw [h, hF]
    ring
  intro k
  induction k using Fin.induction with
  | zero => simp [h0]
  | succ i ih =>
    obtain ⟨hAi, hBi, hi⟩ := ih
    set u := τ i.castSucc
    set v := τ i.succ
    have huv : u ≤ v := hτ i.castSucc_le_succ
    rcases eq_or_lt_of_le huv with huv' | hlt
    · rw [← huv']
      exact ⟨hAi, hBi, hi⟩
    obtain ⟨hαi, hβi⟩ := hd i
    have hαw := hαi.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hβw := hβi.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hαd : ∀ t ∈ Ioo u v, HasDerivAt α (derivWithin α (Icc u v) t) t := fun t ht =>
      ((hαi.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hβd : ∀ t ∈ Ioo u v, HasDerivAt β (derivWithin β (Icc u v) t) t := fun t ht =>
      ((hβi.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hA : ∀ t ∈ Ioo u v, A t = (r * α t + s * β t) *
        (p * derivWithin α (Icc u v) t + q * derivWithin β (Icc u v) t) := fun t ht => by
      simp only [A, (((hαd t ht).const_mul p).fun_add ((hβd t ht).const_mul q)).deriv]
    have hB : ∀ t ∈ Ioo u v, B t = β t * derivWithin α (Icc u v) t := fun t ht => by
      simp only [B, (hαd t ht).deriv]
    have hAint : IntervalIntegrable A volume u v := by
      have : ContinuousOn (fun t => (r * α t + s * β t) *
          (p * derivWithin α (Icc u v) t + q * derivWithin β (Icc u v) t)) (uIcc u v) := by
        rw [uIcc_of_le huv]
        exact ((continuousOn_const.mul hαi.continuousOn).add
          (continuousOn_const.mul hβi.continuousOn)).mul
            ((continuousOn_const.mul hαw).add (continuousOn_const.mul hβw))
      exact this.intervalIntegrable.congr_uIoo fun t ht => (hA t (by rwa [uIoo_of_le huv] at ht)).symm
    have hBint : IntervalIntegrable B volume u v := by
      have : ContinuousOn (fun t => β t * derivWithin α (Icc u v) t) (uIcc u v) := by
        rw [uIcc_of_le huv]
        exact hβi.continuousOn.mul hαw
      exact this.intervalIntegrable.congr_uIoo fun t ht => (hB t (by rwa [uIoo_of_le huv] at ht)).symm
    have hFc : ContinuousOn F (Icc u v) :=
      ((continuousOn_const.mul (hαi.continuousOn.mul hβi.continuousOn)).add
        (continuousOn_const.mul (hαi.continuousOn.pow 2))).add
          (continuousOn_const.mul (hβi.continuousOn.pow 2))
    have hFd : ∀ t ∈ Ioo u v, HasDerivAt F (A t - B t) t := fun t ht => by
      refine (((((hαd t ht).fun_mul (hβd t ht)).const_mul (q * r)).fun_add
        (((hαd t ht).fun_pow 2).const_mul (p * r / 2))).fun_add
          (((hβd t ht).fun_pow 2).const_mul (q * s / 2))).congr_deriv ?_
      rw [hA t ht, hB t ht]
      simp
      linear_combination -(β t * derivWithin α (Icc u v) t) * hdet
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hFc hFd (hAint.sub hBint)
    rw [intervalIntegral.integral_sub hAint hBint] at hftc
    refine ⟨hAi.trans hAint, hBi.trans hBint, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hAi hAint,
      ← intervalIntegral.integral_add_adjacent_intervals hBi hBint, hi]
    linarith

end IsPiecewiseContDiffOn
