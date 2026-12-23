/-
Radii on a hill: existence and uniqueness.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Canon.Lemmas.Analysis.SemilinearFlow.RadialFlow

/-!
# Radii on a hill

A radius which changes at given rates on a hill is a solution of a scalar equation.  The logarithm
of the radius solves an equation with a bounded Lipschitz term.

## Main results

* `SemilinearFlow.exists_isRadiusOn`: radii exist for all times.
* `SemilinearFlow.IsRadiusOn.eqOn`: they are unique.
-/

open Filter Metric Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace SemilinearFlow

section Log

variable {k : ℝ → ℝ} {δ : ℝ} {Λ r x : ℝ → ℝ} {I : Set ℝ} {t : ℝ}

/-- The logarithm of a radius. -/
theorem IsRadiusOn.hasDerivWithinAt_log (h : IsRadiusOn k δ Λ I r) (hδ : 0 < δ) (ht : t ∈ I) :
    HasDerivWithinAt (fun t => Real.log (r t / δ))
      (-(Λ t + k (Real.exp (Real.log (r t / δ)) ^ 2))) I t := by
  have h0 := h.pos t ht
  refine (((h.hasDerivWithinAt t ht).div_const δ).log (div_pos h0 hδ).ne').congr_deriv ?_
  rw [Real.exp_log (div_pos h0 hδ), div_pow]
  field_simp

/-- A radius from its logarithm. -/
theorem isRadiusOn_exp (hδ : 0 < δ)
    (h : ∀ t ∈ I, HasDerivWithinAt x (-(Λ t + k (Real.exp (x t) ^ 2))) I t) :
    IsRadiusOn k δ Λ I fun t => δ * Real.exp (x t) := by
  refine ⟨fun t _ => by positivity, fun t ht => ((h t ht).exp.const_mul δ).congr_deriv ?_⟩
  have h1 : (δ * Real.exp (x t)) ^ 2 / δ ^ 2 = Real.exp (x t) ^ 2 := by
    field_simp
  rw [h1]
  ring

/-- Radii in the other direction of the time. -/
theorem IsRadiusOn.neg (h : IsRadiusOn k δ Λ I r) :
    IsRadiusOn (fun x => -k x) δ (fun t => -Λ (-t)) (-I) fun t => r (-t) := by
  refine ⟨fun t ht => h.pos _ ht, fun t ht => ?_⟩
  refine ((h.hasDerivWithinAt (-t) ht).scomp t (hasDerivWithinAt_id t _).neg
    fun s hs => hs).congr_deriv ?_
  simp only [smul_eq_mul]
  ring

/-- Radii at fewer times. -/
theorem IsRadiusOn.mono (h : IsRadiusOn k δ Λ I r) {I' : Set ℝ} (hI : I' ⊆ I) :
    IsRadiusOn k δ Λ I' r :=
  ⟨fun t ht => h.pos t (hI ht), fun t ht => (h.hasDerivWithinAt t (hI ht)).mono hI⟩

/-- Radii from another time on. -/
theorem IsRadiusOn.comp_const_add (h : IsRadiusOn k δ Λ univ r) (T : ℝ) :
    IsRadiusOn k δ (fun t => Λ (T + t)) univ fun t => r (T + t) :=
  ⟨fun _ _ => h.pos _ (mem_univ _), fun t _ => (((h.hasDerivWithinAt (T + t)
    (mem_univ _)).hasDerivAt univ_mem).comp_const_add T t).hasDerivWithinAt⟩

end Log

/-- A function which is zero from one on, composed with the exponential function. -/
theorem exists_lipschitzWith_comp_exp {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (h1 : ∀ x, 1 ≤ x → g x = 0) : ∃ C : ℝ≥0, LipschitzWith C (fun x => g (Real.exp x)) ∧
      ∀ x, ‖g (Real.exp x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hg.continuous_deriv le_rfl).mul continuous_id).continuousOn
  have hM : 0 ≤ max C D := (norm_nonneg _).trans ((hC 0 (by simp)).trans (le_max_left _ _))
  refine ⟨(max C D).toNNReal, lipschitzWith_of_nnnorm_deriv_le
    ((hg.differentiable one_ne_zero).comp Real.differentiable_exp) fun x => ?_, fun x => ?_⟩
  · have h2 : deriv (fun x => g (Real.exp x)) x = deriv g (Real.exp x) * Real.exp x :=
      (((hg.differentiable one_ne_zero) _).hasDerivAt.comp x (Real.hasDerivAt_exp x)).deriv
    rw [h2, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM]
    rcases le_or_gt (Real.exp x) 1 with h3 | h3
    · exact (hD _ ⟨(Real.exp_pos x).le, h3⟩).trans (le_max_right _ _)
    · have h4 : deriv g (Real.exp x) = 0 := by
        have h5 : g =ᶠ[𝓝 (Real.exp x)] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds h3] with y hy using h1 y hy.le
        rw [h5.deriv_eq, deriv_const]
      rwa [h4, zero_mul, norm_zero]
  · rw [Real.coe_toNNReal _ hM]
    rcases le_or_gt (Real.exp x) 1 with h3 | h3
    · exact (hC _ ⟨(Real.exp_pos x).le, h3⟩).trans (le_max_left _ _)
    · rwa [h1 _ h3.le, norm_zero]

variable {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
include hk

/-- **Radii exist** for all times. -/
theorem exists_isRadiusOn (h1 : ∀ x, 1 ≤ x → k x = 0) {δ : ℝ} (hδ : 0 < δ) {Λ : ℝ → ℝ}
    (hΛ : Continuous Λ) (t₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ r, IsRadiusOn k δ Λ univ r ∧ r t₀ = c := by
  obtain ⟨C, hC, hC'⟩ := exists_lipschitzWith_comp_exp (g := fun x => k (x ^ 2))
    ((hk.of_le (by norm_cast)).comp (contDiff_id.pow 2)) fun x hx => h1 _ (one_le_pow₀ hx)
  have hL (t : ℝ) : HasDerivAt (fun t => ∫ s in t₀..t, Λ s) (Λ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hΛ.intervalIntegrable _ _)
      hΛ.aestronglyMeasurable.stronglyMeasurableAtFilter hΛ.continuousAt
  obtain ⟨x, hx, hx'⟩ := LipschitzFlow.exists_isSol
    (v := fun t y => -k (Real.exp (y - ∫ s in t₀..t, Λ s) ^ 2)) (K := C) (C := C)
    (fun t => (hC.comp (LipschitzWith.id.sub (.const _))).neg.weaken (by simp))
    (fun y => (hC.continuous.comp (continuous_const.sub (continuous_iff_continuousAt.2 fun t =>
      (hL t).continuousAt))).neg) (fun t y => by simpa using hC' (y - ∫ s in t₀..t, Λ s)) t₀
    (Real.log (c / δ))
  refine ⟨_, isRadiusOn_exp (x := fun t => x t - ∫ s in t₀..t, Λ s) hδ fun t _ =>
    (((hx' t).sub (hL t)).congr_deriv ?_).hasDerivWithinAt, ?_⟩
  · ring
  · simp only [hx, intervalIntegral.integral_same, sub_zero]
    rw [Real.exp_log (div_pos hc hδ), mul_div_cancel₀ _ hδ.ne']

/-- **Radii are unique** from a time on. -/
private theorem IsRadiusOn.eq_of_le {δ : ℝ} {Λ : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    {r r' : ℝ → ℝ} (h : IsRadiusOn k δ Λ I r) (h' : IsRadiusOn k δ Λ I r') {t₀ t : ℝ} (h₀ : t₀ ∈ I)
    (heq : r t₀ = r' t₀) (ht : t ∈ I) (hle : t₀ ≤ t) : r t = r' t := by
  have hs := hI.out h₀ ht
  have hl {r : ℝ → ℝ} (h : IsRadiusOn k δ Λ I r) (s) (hst : s ∈ Icc t₀ t) :
      HasDerivWithinAt (fun s => Real.log (r s))
        (-(Λ s + k (Real.exp (Real.log (r s)) ^ 2 / δ ^ 2))) (Icc t₀ t) s := by
    have h0 := h.pos s (hs hst)
    refine (((h.hasDerivWithinAt s (hs hst)).mono hs).log h0.ne').congr_deriv ?_
    rw [Real.exp_log h0]
    field_simp
  have hg : ContDiff ℝ 1 fun x => k (Real.exp x ^ 2 / δ ^ 2) :=
    (hk.of_le (by norm_cast)).comp ((Real.contDiff_exp.pow 2).div_const _)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    fun s hs => (hl h s hs).continuousWithinAt
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    fun s hs => (hl h' s hs).continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -max C C') (b := max C C')).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  have h1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := L)
    (f := fun s => Real.log (r s) - Real.log (r' s))
    (fun s hs => ((hl h s hs).sub (hl h' s hs)).continuousWithinAt) (fun s hs =>
      ((hl h s (Ico_subset_Icc_self hs)).sub
        (hl h' s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (by rw [heq, sub_self]) (fun s hs => ?_) t ⟨hle, le_rfl⟩
  · exact Real.log_injOn_pos (h.pos t ht) (h'.pos t ht) (sub_eq_zero.1 h1)
  · have h2 := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hg.differentiable one_ne_zero z) hL
      (abs_le.1 ((hC' s (Ico_subset_Icc_self hs)).trans (le_max_right C C')))
      (abs_le.1 ((hC s (Ico_subset_Icc_self hs)).trans (le_max_left C C')))
    rw [neg_sub_neg, norm_sub_rev]
    simpa using h2

/-- **Radii are unique.** -/
theorem IsRadiusOn.eqOn {δ : ℝ} {Λ : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    {r r' : ℝ → ℝ} (h : IsRadiusOn k δ Λ I r) (h' : IsRadiusOn k δ Λ I r') {t₀ : ℝ} (h₀ : t₀ ∈ I)
    (heq : r t₀ = r' t₀) : EqOn r r' I := fun t ht => by
  rcases le_total t₀ t with h1 | h1
  · exact h.eq_of_le hk hI h' h₀ heq ht h1
  · have h2 := h.neg.eq_of_le hk.neg (t₀ := -t₀) (t := -t) ?_ h'.neg (by simpa) (by simpa)
      (by simpa) (neg_le_neg h1)
    · simpa using h2
    · exact ⟨fun x hx y hy z hz => hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩

end SemilinearFlow
