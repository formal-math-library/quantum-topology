/-
A falling depth continued to one that ends linearly.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# A depth that ends linearly

A falling depth with positive value at `m` is continued beyond `m` by a falling depth that is
`1 - u` near its end `1`.

Route: the derivative is the old one near `m`, minus one near `1` and a constant between.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_depth_join`
-/

open Set Filter Function MeasureTheory intervalIntegral
open scoped Topology ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- A ramp from `0` at `a` to `1` at `b`. -/
def ramp (a b u : ℝ) : ℝ :=
  max 0 (min 1 ((u - a) / (b - a)))

/-- **A depth that ends linearly.** -/
theorem exists_depth_join {σ : ℝ → ℝ} {l₀ m : ℝ} (hl : l₀ < m) (hm : m < 1)
    (hσ : ContDiffOn ℝ 1 σ (Icc l₀ 1)) (hσd : ∀ u ∈ Icc l₀ 1, derivWithin σ (Icc l₀ 1) u < 0)
    (hσm : 0 < σ m) :
    ∃ τ : ℝ → ℝ, ContDiffOn ℝ 1 τ (Icc l₀ 1) ∧ (∀ u ∈ Icc l₀ 1, derivWithin τ (Icc l₀ 1) u < 0) ∧
      EqOn τ σ (Icc l₀ m) ∧ τ 1 = 0 ∧ ∀ᶠ u in 𝓝[Icc l₀ 1] 1, τ u = 1 - u := by
  have hlt : l₀ < 1 := hl.trans hm
  have hud := uniqueDiffOn_Icc hlt
  set d : ℝ → ℝ := IccExtend hlt.le fun x => derivWithin σ (Icc l₀ 1) x
  have hdc : Continuous d :=
    ((hσ.continuousOn_derivWithin hud le_rfl).comp_continuous continuous_subtype_val
      fun x => x.2).Icc_extend'
  have hdneg : ∀ u, d u < 0 := fun u => hσd _ (projIcc l₀ 1 hlt.le u).2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := m) (b := 1)).exists_bound_of_continuousOn hdc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM m (left_mem_Icc.2 hm.le))
  obtain ⟨δ, hδ, hδm, hδσ⟩ : ∃ δ > (0 : ℝ), 4 * δ < 1 - m ∧ δ * (M + 2) < σ m := by
    refine ⟨min ((1 - m) / 5) (σ m / (2 * (M + 2))),
      lt_min (by linarith) (div_pos hσm (by linarith)), ?_, ?_⟩
    · linarith [min_le_left ((1 - m) / 5) (σ m / (2 * (M + 2)))]
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)) ?_
      rw [show σ m / (2 * (M + 2)) * (M + 2) = σ m / 2 by field_simp]
      linarith
  set β₁ : ℝ → ℝ := fun u => 1 - ramp m (m + δ) u with hβ₁
  set β₂ : ℝ → ℝ := ramp (1 - 2 * δ) (1 - δ) with hβ₂
  have hramp : ∀ a b u, ramp a b u ∈ Icc (0 : ℝ) 1 := fun a b u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlow : ∀ a b u, a < b → u ≤ a → ramp a b u = 0 := fun a b u hab hu =>
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hhigh : ∀ a b u, a < b → b ≤ u → ramp a b u = 1 := fun a b u hab hu => by
    rw [ramp, min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]
  have hrc : ∀ a b, Continuous (ramp a b) := fun a b => by unfold ramp; fun_prop
  have hβ₁c : Continuous β₁ := continuous_const.sub (hrc _ _)
  have hβ₂c : Continuous β₂ := hrc _ _
  have hβ : ∀ u, 0 ≤ β₁ u ∧ 0 ≤ β₂ u ∧ β₁ u + β₂ u ≤ 1 := fun u => by
    refine ⟨sub_nonneg.2 (hramp _ _ u).2, (hramp _ _ u).1, ?_⟩
    rcases le_or_gt u (1 - 2 * δ) with h | h
    · simp only [hβ₁, hβ₂, hlow _ _ u (show 1 - 2 * δ < 1 - δ by linarith) h]
      linarith [(hramp m (m + δ) u).1]
    · simp only [hβ₁, hhigh m (m + δ) u (by linarith) (by linarith)]
      linarith [(hramp (1 - 2 * δ) (1 - δ) u).2]
  -- the three parts
  have hi1 : ∀ a b, IntervalIntegrable (fun u => β₁ u * d u) volume a b := fun a b =>
    (hβ₁c.mul hdc).intervalIntegrable a b
  have hI₁ : |∫ u in m..1, β₁ u * d u| ≤ M * δ := by
    rw [← integral_add_adjacent_intervals (b := m + δ) (hi1 _ _) (hi1 _ _),
      integral_congr (g := fun _ => (0 : ℝ)) (a := m + δ) fun u hu => ?_]
    · rw [intervalIntegral.integral_zero, add_zero, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const fun u hu => ?_).trans
        (le_of_eq (by rw [show m + δ - m = δ by ring, abs_of_pos hδ]))
      rw [uIoc_of_le (by linarith)] at hu
      rw [norm_mul, Real.norm_of_nonneg (hβ u).1]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ (hramp _ _ u).1)).trans (hM u ⟨hu.1.le, by linarith [hu.2]⟩)
    · rw [uIcc_of_le (by linarith)] at hu
      simp [hβ₁, hhigh m (m + δ) u (by linarith) hu.1]
  have hI₂ : |∫ u in m..1, β₂ u| ≤ 2 * δ := by
    rw [← integral_add_adjacent_intervals (b := 1 - 2 * δ)
      (hβ₂c.intervalIntegrable _ _) (hβ₂c.intervalIntegrable _ _),
      integral_congr (g := fun _ => (0 : ℝ)) (b := 1 - 2 * δ) fun u hu => ?_]
    · rw [intervalIntegral.integral_zero, zero_add, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) fun u hu => ?_).trans
        (le_of_eq (by rw [show (1 : ℝ) - (1 - 2 * δ) = 2 * δ by ring,
          abs_of_pos (show 0 < 2 * δ by linarith), one_mul]))
      rw [Real.norm_of_nonneg (hβ u).2.1]
      exact (hramp _ _ u).2
    · rw [uIcc_of_le (by linarith)] at hu
      exact hlow _ _ u (by linarith) hu.2
  have hJ : 0 < ∫ u in m..1, (1 - β₁ u - β₂ u) := by
    refine intervalIntegral.integral_pos hm ((continuous_const.sub hβ₁c).sub hβ₂c).continuousOn
      (fun u _ => by linarith [(hβ u).2.2]) ⟨m + δ, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [hβ₁, hβ₂, hhigh m (m + δ) (m + δ) (by linarith) le_rfl,
      hlow (1 - 2 * δ) (1 - δ) (m + δ) (by linarith) (by linarith)]
    norm_num
  set c : ℝ := (σ m + (∫ u in m..1, β₁ u * d u) - ∫ u in m..1, β₂ u) /
    ∫ u in m..1, (1 - β₁ u - β₂ u) with hc
  have hc0 : 0 < c := div_pos (by
    have h1 := (abs_le.1 hI₁).1
    have h2 := (abs_le.1 hI₂).2
    nlinarith) hJ
  set p : ℝ → ℝ := fun u => β₁ u * d u - β₂ u - c * (1 - β₁ u - β₂ u) with hp
  have hpc : Continuous p :=
    ((hβ₁c.mul hdc).sub hβ₂c).sub (continuous_const.mul ((continuous_const.sub hβ₁c).sub hβ₂c))
  have hpneg : ∀ u, p u < 0 := fun u => by
    obtain ⟨h1, h2, h3⟩ := hβ u
    simp only [hp]
    rcases h1.eq_or_lt with h | h
    · rcases h2.eq_or_lt with h' | h'
      · rw [← h, ← h']
        linarith
      · rw [← h]
        nlinarith [mul_nonneg hc0.le (show (0 : ℝ) ≤ 1 - β₂ u by linarith)]
    · nlinarith [mul_neg_of_pos_of_neg h (hdneg u),
        mul_nonneg hc0.le (show (0 : ℝ) ≤ 1 - β₁ u - β₂ u by linarith)]
  set τ : ℝ → ℝ := fun u => σ m + ∫ v in m..u, p v
  have hτd : ∀ u, HasDerivAt τ (p u) u := fun u =>
    ((hpc.integral_hasStrictDerivAt m u).hasDerivAt).const_add _
  have hτc : ContDiff ℝ 1 τ := contDiff_one_iff_deriv.2
    ⟨fun u => (hτd u).differentiableAt, by rw [funext fun u => (hτd u).deriv]; exact hpc⟩
  have hτ1 : τ 1 = 0 := by
    show σ m + ∫ v in m..1, p v = 0
    have hi12 : IntervalIntegrable (fun u => β₁ u * d u - β₂ u) volume m 1 :=
      (hi1 _ _).sub (hβ₂c.intervalIntegrable _ _)
    have hi3 : IntervalIntegrable (fun u => c * (1 - β₁ u - β₂ u)) volume m 1 :=
      (continuous_const.mul ((continuous_const.sub hβ₁c).sub hβ₂c)).intervalIntegrable _ _
    rw [hp, intervalIntegral.integral_sub hi12 hi3,
      intervalIntegral.integral_sub (hi1 _ _) (hβ₂c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    rw [hc, div_mul_cancel₀ _ hJ.ne']
    ring
  refine ⟨τ, hτc.contDiffOn, fun u hu => by
    rw [((hτd u).hasDerivWithinAt).derivWithin (hud u hu)]; exact hpneg u, fun u hu => ?_, hτ1, ?_⟩
  · -- the old depth before `m`
    have hd0 : ∀ y ∈ Icc l₀ m, HasDerivWithinAt (fun y => τ y - σ y) 0 (Icc l₀ m) y :=
        fun y hy => by
      have hy1 : y ∈ Icc l₀ 1 := ⟨hy.1, hy.2.trans hm.le⟩
      have hpd : p y = derivWithin σ (Icc l₀ 1) y := by
        simp only [hp, hβ₁, hβ₂, hlow m (m + δ) y (by linarith) hy.2,
          hlow (1 - 2 * δ) (1 - δ) y (by linarith) (by linarith [hy.2])]
        rw [show d y = _ from IccExtend_of_mem hlt.le _ hy1]
        ring
      exact (((hτd y).hasDerivWithinAt).sub
        (((hσ.differentiableOn one_ne_zero) y hy1).hasDerivWithinAt.mono
          (Icc_subset_Icc_right hm.le))).congr_deriv (by rw [hpd, sub_self])
    have hconst := (convex_Icc l₀ m).norm_image_sub_le_of_norm_hasDerivWithin_le hd0
      (fun y _ => (norm_zero (E := ℝ)).le) (right_mem_Icc.2 hl.le) hu
    rw [zero_mul, norm_le_zero_iff] at hconst
    have : τ m = σ m := by simp [τ]
    linarith
  · have h1 : ∀ᶠ u in 𝓝[Icc l₀ 1] (1 : ℝ), 1 - δ ≤ u :=
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by linarith))
    filter_upwards [h1, self_mem_nhdsWithin] with u hu hu'
    have he : τ u = τ 1 - ∫ v in u..1, p v := by
      show σ m + _ = σ m + _ - _
      rw [← integral_add_adjacent_intervals (hpc.intervalIntegrable m u)
        (hpc.intervalIntegrable u 1)]
      ring
    rw [he, hτ1, integral_congr (g := fun _ => (-1 : ℝ)) fun v hv => ?_,
      intervalIntegral.integral_const]
    · simp
    · rw [uIcc_of_le hu'.2] at hv
      simp only [hp, hβ₁, hβ₂, hhigh m (m + δ) v (by linarith) (by linarith [hv.1]),
        hhigh (1 - 2 * δ) (1 - δ) v (by linarith) (by linarith [hv.1])]
      ring

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
