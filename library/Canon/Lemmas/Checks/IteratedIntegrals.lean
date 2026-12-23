import Canon.KZ.Holonomy
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Iterated integrals over the simplex

Simpson (*Higgs bundles and local systems*, p. 77) defines Chen's iterated integral of `k` one-forms
along a path as the integral of the product of their pull-backs over the `k` times
`0 ≤ t_1 ≤ ⋯ ≤ t_k ≤ 1`, and for forms with values in the matrices he multiplies the matrices in the
order of the times. The library integrates over one time after the other, and sums over words.

* `Checks.IteratedIntegrals.iteratedIntegral_eq_setIntegral`: the integral over the simplex.
* `Checks.IteratedIntegrals.seriesTerm_eq_setIntegral`: the same with values in an algebra.
-/

open MeasureTheory

namespace Checks.IteratedIntegrals

open KZ

/-- The times `a ≤ s_1 ≤ ⋯ ≤ s_k ≤ t` form a measurable set. -/
theorem measurableSet_times (k : ℕ) (a t : ℝ) :
    MeasurableSet {s : Fin k → ℝ | Monotone s ∧ ∀ i, s i ∈ Set.Icc a t} := by
  refine IsClosed.measurableSet ?_
  simp only [Monotone, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j))
    (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i))

/-- A product of integrable functions of the times is integrable over the simplex. -/
theorem integrableOn_times {k : ℕ} {f : Fin k → ℝ → ℂ} {a t : ℝ}
    (hf : ∀ i, IntegrableOn (f i) (Set.Icc a t)) :
    IntegrableOn (fun s : Fin k → ℝ => ∏ i, f i (s i))
      {s | Monotone s ∧ ∀ i, s i ∈ Set.Icc a t} := by
  have h : IntegrableOn (fun s : Fin k → ℝ => ∏ i, f i (s i))
      (Set.univ.pi fun _ => Set.Icc a t) := by
    rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod hf
  exact h.mono_set fun s hs i _ => hs.2 i

/-- **The iterated integral is an integral over a simplex.** For functions that are integrable on
`[a, t]` it is the integral of `f_1(s_1) ⋯ f_k(s_k)` over the times `a ≤ s_1 ≤ ⋯ ≤ s_k ≤ t`. -/
theorem iteratedIntegral_eq_setIntegral {a : ℝ} : ∀ {k : ℕ} {f : Fin k → ℝ → ℂ} {t : ℝ}, a ≤ t →
    (∀ i, IntegrableOn (f i) (Set.Icc a t)) → iteratedIntegral k f a t =
      ∫ s in {s : Fin k → ℝ | Monotone s ∧ ∀ i, s i ∈ Set.Icc a t}, ∏ i, f i (s i) := by
  intro k
  induction k with
  | zero =>
    intro f t _ _
    have h : {s : Fin 0 → ℝ | Monotone s ∧ ∀ i, s i ∈ Set.Icc a t} = Set.univ :=
      Set.eq_univ_of_forall fun s => ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [h]
    simp [iteratedIntegral, volume_pi, Measure.real]
  | succ k ih =>
    intro f t hat hf
    rw [iteratedIntegral, intervalIntegral.integral_of_le hat, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, ← integral_indicator (measurableSet_times _ _ _)]
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    rw [← he.symm.integral_comp', Measure.volume_eq_prod, integral_prod]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      have hx : ∀ r : Fin k → ℝ, (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm
          (x, r) = Fin.snoc (α := fun _ => ℝ) r x := fun r => by
        simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      have hmem : ∀ r : Fin k → ℝ, (Monotone (Fin.snoc (α := fun _ => ℝ) r x) ∧
          ∀ i, Fin.snoc (α := fun _ => ℝ) r x i ∈ Set.Icc a t) ↔
          x ∈ Set.Icc a t ∧ Monotone r ∧ ∀ i, r i ∈ Set.Icc a x := fun r => by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by simpa using h2 (Fin.last k), fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
          · simpa using h1 (Fin.castSucc_le_castSucc_iff.mpr hij)
          · simpa using (h2 i.castSucc).1
          · simpa using h1 (Fin.le_last i.castSucc)
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun i j hij => ?_, fun i => ?_⟩
          · induction j using Fin.lastCases with
            | last =>
              induction i using Fin.lastCases with
              | last => exact le_rfl
              | cast i => simpa using (h3 i).2
            | cast j =>
              induction i using Fin.lastCases with
              | last => exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j))
              | cast i => simpa using h2 (Fin.castSucc_le_castSucc_iff.mp hij)
          · induction i using Fin.lastCases with
            | last => simpa using h1
            | cast i => simpa using ⟨(h3 i).1, (h3 i).2.trans h1.2⟩
      simp only [hx]
      by_cases h : x ∈ Set.Icc a t
      · rw [Set.indicator_of_mem h, ih (f := Fin.init f) h.1 fun i => (hf i.castSucc).mono_set
          (Set.Icc_subset_Icc_right h.2), ← integral_mul_const,
          ← integral_indicator (measurableSet_times _ _ _)]
        refine integral_congr_ae (.of_forall fun r => ?_)
        simp only [Set.indicator, Set.mem_ofPred_eq, hmem, h, true_and]
        split_ifs <;> simp [Fin.prod_univ_castSucc, Fin.init]
      · rw [Set.indicator_of_notMem h]
        simp only [Set.indicator, Set.mem_ofPred_eq, hmem, h, false_and, if_false, integral_zero]
    · rw [← Measure.volume_eq_prod]
      exact (he.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
        ((integrable_indicator_iff (measurableSet_times _ _ _)).mpr (integrableOn_times hf))

/-- A product of linear combinations is the sum over the words. -/
theorem prod_ofFn_sum {P A : Type*} [Fintype P] [Ring A] [Algebra ℂ A] (T : P → A) :
    ∀ {k : ℕ} (c : Fin k → P → ℂ), (List.ofFn fun i => ∑ p, c i p • T p).prod =
      ∑ w : Fin k → P, (∏ i, c i (w i)) • (List.ofFn fun i => T (w i)).prod := by
  intro k
  induction k with
  | zero => intro c; simp
  | succ k ih =>
    intro c
    rw [List.ofFn_succ, List.prod_cons, ih, ← (Fin.consEquiv fun _ => P).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, smul_smul, mul_comm]

/-- **Forms with values in an algebra.** In a complete normed algebra, such as the matrices of one
size, the term of degree `k` of the series of `ω = ∑_p f_p T_p` is the integral of the product
`ω(s_1) ⋯ ω(s_k)` over the times `a ≤ s_1 ≤ ⋯ ≤ s_k ≤ t`, the earliest time on the left. -/
theorem seriesTerm_eq_setIntegral {P A : Type*} [Fintype P] [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {f : P → ℝ → ℂ} (T : P → A) {a t : ℝ} (hat : a ≤ t)
    (hf : ∀ p, IntegrableOn (f p) (Set.Icc a t)) (k : ℕ) :
    seriesTerm f T a t k = ∫ s in {s : Fin k → ℝ | Monotone s ∧ ∀ i, s i ∈ Set.Icc a t},
      (List.ofFn fun i => ∑ p, f p (s i) • T p).prod := by
  simp only [prod_ofFn_sum T]
  rw [integral_finsetSum _ fun w _ => (integrableOn_times fun i => hf (w i)).smul_const _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_smul_const, iteratedIntegral_eq_setIntegral hat fun i => hf (w i)]

end Checks.IteratedIntegrals
