/-
Functions on a wide strip, where others are cut off.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths

/-!
# Functions behind a cut-off

A function on a wide strip is orthogonal to all functions that are cut off, if each component is
restricted to the set where the cut-off function of this component is zero. So this part is seen by
each projection that gives the products with the orthogonal complement.

## Main result

* `FloerAnalysis.sum_integral_le_of_isEdgeCutoff`
-/

open Complex MeasureTheory Set
open FurtherProofs.InstantonKnot (SquarePaths)
open scoped ENNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ} {f : ℂ → EuclideanSpace ℂ (Fin d)}
  {y : SquarePaths (IntervalFunctions d α β)}

/-- The part of a vector along the coordinate `j`. -/
private def part (j : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  ((EuclideanSpace.proj j).smulRight (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ

private theorem part_apply (j k : Fin d) (v : EuclideanSpace ℂ (Fin d)) :
    part j v k = if k = j then v j else 0 := by
  simp [part]

private theorem inner_part (j : Fin d) (v w : EuclideanSpace ℂ (Fin d)) :
    ⟪part j v, w⟫ = ⟪v j, w j⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j (fun k _ hk => by
    rw [part_apply, if_neg hk, inner_zero_left]) (by simp), part_apply, if_pos rfl]

/-- The component `j` of a path, restricted to the set `A`. -/
private theorem exists_isPlanePath_indicator {A : Set ℝ} (hA : MeasurableSet A) (j : Fin d)
    (hy : IsPlanePath f y) : ∃ x : SquarePaths (IntervalFunctions d α β),
      IsPlanePath ((re ⁻¹' A).indicator fun z => part j (f z)) x := by
  let μ := volume.restrict (Icc α β)
  let B := ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
  let D := indicatorConstLp (μ := μ) ∞ hA (measure_ne_top _ _) (part j)
  let N : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β := B.holderL μ ∞ 2 2 D
  refine ⟨N.compLpL 2 volume y, ?_⟩
  filter_upwards [N.coeFn_compLpL (p := 2) y, hy] with t h1 h2
  rw [h1]
  filter_upwards [h2, B.coeFn_holder (r := 2) D (y t), indicatorConstLp_coeFn (μ := μ) (p := ∞)
    (hs := hA) (hμs := measure_ne_top _ _) (c := part j)] with s h3 h4 h5
  refine h4.trans ?_
  rw [h3, show D s = _ from h5]
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem (show (⟨s, t⟩ : ℂ) ∈ re ⁻¹' A from hs)]
    rfl
  · rw [indicator_of_notMem hs, indicator_of_notMem (show (⟨s, t⟩ : ℂ) ∉ re ⁻¹' A from hs)]
    rfl

/-- **Functions behind a cut-off** are seen by each projection that gives the products with the
paths which are orthogonal to those that are cut off. -/
theorem sum_integral_le_of_isEdgeCutoff {p q : Fin d → Bool → ℝ} {η : Fin d → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : IsEdgeCutoff p q η)
    {χ P : SquarePaths (IntervalFunctions d α β) →L[ℝ] SquarePaths (IntervalFunctions d α β)}
    (hχ : ∀ x y, ⟪χ x, y⟫ = ⟪x, χ y⟫)
    (hχ1 : ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x))
    (hP : ∀ x y, (∀ z, ⟪x, χ z⟫ = 0) → ⟪x, y⟫ = ⟪x, P y⟫) (hf : AEStronglyMeasurable f)
    (hy : IsPlanePath f y) :
    ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)}, ‖f z j‖ ^ 2 ≤
      ‖P y‖ ^ 2 := by
  classical
  let A (j : Fin d) : Set ℂ := re ⁻¹' (Ioo (q j false) (q j true))ᶜ
  have hA (j : Fin d) : MeasurableSet (A j) := measurableSet_Ioo.compl.preimage measurable_re
  let b (j : Fin d) : ℂ → EuclideanSpace ℂ (Fin d) := (A j).indicator fun z => part j (f z)
  have hbx (j : Fin d) : ∃ x : SquarePaths (IntervalFunctions d α β), IsPlanePath (b j) x :=
    exists_isPlanePath_indicator measurableSet_Ioo.compl j hy
  choose x hx using hbx
  have hb (j : Fin d) : AEStronglyMeasurable (b j) :=
    ((part j).continuous.comp_aestronglyMeasurable hf).indicator (hA j)
  have hbv (j : Fin d) (z : ℂ) (v : EuclideanSpace ℂ (Fin d)) :
      ⟪b j z, v⟫ = if z ∈ A j then ⟪f z j, v j⟫ else 0 := by
    split_ifs with hz
    · rw [show b j z = part j (f z) from indicator_of_mem hz _, inner_part]
    · rw [show b j z = 0 from indicator_of_notMem hz _, inner_zero_left]
  have hbk (j k : Fin d) (z : ℂ) : b j z k = if z ∈ A j ∧ k = j then f z j else 0 := by
    by_cases hz : z ∈ A j
    · simp only [hz, true_and]
      rw [show b j z = part j (f z) from indicator_of_mem hz _, part_apply]
    · rw [if_neg fun h => hz h.1, show b j z = 0 from indicator_of_notMem hz _]
      rfl
  have h1 (j : Fin d) : χ (x j) = 0 := by
    have h2 : cutStrip η τ (b j) = 0 := by
      ext z k
      change (η k z.re * τ z) • b j z k = 0
      rw [hbk]
      split_ifs with h
      · rw [h.2, hη.eq_zero h.1, zero_mul, zero_smul]
      · exact smul_zero _
    have h3 := hχ1 _ _ (hx j)
    rw [h2] at h3
    refine Lp.ext ?_
    filter_upwards [h3, Lp.coeFn_zero (IntervalFunctions d α β) 2 volume] with t ht h0
    rw [h0]
    exact Lp.ext (ht.trans (Lp.coeFn_zero _ _ _).symm)
  have h2 (j : Fin d) : ⟪x j, y⟫ = ⟪x j, P y⟫ :=
    hP (x j) y fun z => by rw [← hχ, h1, inner_zero_left]
  have h3 (i j : Fin d) : ⟪x i, x j⟫ = if i = j then ⟪x i, y⟫ else 0 := by
    rw [(hx i).inner_eq (hx j) (hb i) (hb j), (hx i).inner_eq hy (hb i) hf]
    split_ifs with h
    · subst h
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [hbv, hbk]
      split_ifs <;> simp_all
    · refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
      simp [hbv, hbk, h]
  have h4 (j : Fin d) : ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
      ‖f z j‖ ^ 2 = ⟪x j, y⟫ := by
    rw [(hx j).inner_eq hy (hb j) hf]
    refine (setIntegral_indicator (s := {z : ℂ | z.re ∈ Icc α β}) (hA j)).symm.trans ?_
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hbv, indicator_apply, real_inner_self_eq_norm_sq]
  have h5 : ‖∑ j, x j‖ ^ 2 = ∑ j, ⟪x j, y⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp [inner_sum, h3]
  have h6 : ∑ j, ⟪x j, y⟫ = ⟪∑ j, x j, P y⟫ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ => h2 j
  have h7 := real_inner_le_norm (∑ j, x j) (P y)
  simp only [h4]
  rw [← h5] at h6 ⊢
  nlinarith [norm_nonneg (∑ j, x j), norm_nonneg (P y), sq_nonneg (‖∑ j, x j‖ - ‖P y‖)]

end FloerAnalysis
