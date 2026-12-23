/-
Integrals over half-cylinders at large heights.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over a half-cylinder at large heights

A function on a half-cylinder grows with a slope that tends to a positive number. The integrals over
the parts where it has values near a large number converge if the density tends to a constant.

## Main result

* `EmbeddedContact.tendsto_integral_height`
-/

open Filter MeasureTheory Metric Set Topology

noncomputable section

namespace EmbeddedContact

/-- **Integrals over parts of a half-cylinder** at large heights: the height `f` grows with the
slope `a` and the density `D` tends to `a * b`. -/
theorem tendsto_integral_height {f D : ℝ × ℝ → ℝ} {s₀ a b : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 1 f {z | s₀ < z.1})
    (hf' : Tendsto (fun z => fderiv ℝ f z (1, 0)) (comap Prod.fst atTop) (𝓝 a))
    (hD : ContinuousOn D {z | s₀ < z.1}) (hD' : Tendsto D (comap Prod.fst atTop) (𝓝 (a * b)))
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ' : HasCompactSupport ρ) :
    ∀ᶠ s₁ in atTop, Tendsto (fun R => ∫ z in Ioi s₁ ×ˢ Ico (0 : ℝ) 1, ρ (f z - R) * D z) atTop
      (𝓝 (b * ∫ x, ρ x)) := by
  have hfar {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in comap Prod.fst atTop, P z) :
      ∀ᶠ s in atTop, ∀ z : ℝ × ℝ, s ≤ z.1 → P z := by
    obtain ⟨s, hs⟩ := eventually_atTop.1 (eventually_comap.1 h)
    filter_upwards [eventually_ge_atTop s] with s' hs' z hz
    exact hs z.1 (hs'.trans hz) z rfl
  have hU : IsOpen {z : ℝ × ℝ | s₀ < z.1} := isOpen_lt continuous_const continuous_fst
  filter_upwards [eventually_gt_atTop s₀, hfar (hf'.eventually (le_mem_nhds (half_lt_self ha)))]
    with s₁ hs₁ hf1
  set f' : ℝ × ℝ → ℝ := fun z => fderiv ℝ f z (1, 0)
  have hf'c : ContinuousOn f' {z | s₀ < z.1} :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hd (s t : ℝ) (hs : s₁ ≤ s) : HasDerivAt (fun s => f (s, t)) (f' (s, t)) s :=
    ((hf.contDiffAt (hU.mem_nhds (hs₁.trans_le hs))).differentiableAt one_ne_zero
      |>.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))
  have hgrow (s s' t : ℝ) (hs : s₁ ≤ s) (hs' : s ≤ s') :
      f (s, t) + a / 2 * (s' - s) ≤ f (s', t) := by
    have h1 := (convex_Ici s₁).mul_sub_le_image_sub_of_le_deriv
      (fun s hs => (hd s t hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s t (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (hf1 (s, t) (interior_subset hs)).trans_eq
        (hd s t (interior_subset hs)).deriv.symm)
      s hs s' (hs.trans hs') hs'
    linarith
  obtain ⟨L, hL⟩ : ∃ L, ∀ y, L < |y| → ρ y = 0 :=
    hρ'.exists_pos_le_norm.imp fun L hL y hy => hL.2 y hy.le
  obtain ⟨m, hm⟩ : ∃ m, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ f (s₁, t) := by
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddBelow_image
      (f := fun t => f (s₁, t)) (hf.continuousOn.comp (by fun_prop) fun t _ => hs₁)
    exact ⟨m, fun t ht => hm (mem_image_of_mem _ ht)⟩
  have hzero (R : ℝ) (z : ℝ × ℝ) (hz : s₁ ≤ z.1) (ht : z.2 ∈ Icc (0 : ℝ) 1)
      (h : s₁ + 2 * (R + L - m) / a < z.1) : L < |f z - R| := by
    have h1 := hgrow s₁ z.1 z.2 le_rfl hz
    have h2 : R + L - m < a / 2 * (z.1 - s₁) := by
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ ha] at h
      linarith
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith [hm z.2 ht]
  have hint {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hL : ∀ y, L < |y| → ρ y = 0) {g : ℝ × ℝ → ℝ}
      (hg : ContinuousOn g {z | s₀ < z.1}) (R : ℝ) :
      IntegrableOn (fun z => ρ (f z - R) * g z) (Ici s₁ ×ˢ Icc (0 : ℝ) 1) := by
    have hK : Icc s₁ (s₁ + 2 * (R + L - m) / a) ×ˢ Icc (0 : ℝ) 1 ⊆ {z | s₀ < z.1} := fun z hz =>
      hs₁.trans_le hz.1.1
    refine IntegrableOn.of_forall_sdiff_eq_zero (((hρ.comp_continuousOn
      (hf.continuousOn.sub continuousOn_const)).mul hg).mono hK |>.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)) (measurableSet_Ici.prod measurableSet_Icc)
          fun z hz => ?_
    rw [hL _ (hzero R z hz.1.1 hz.1.2 (not_le.1 fun h => hz.2 ⟨⟨hz.1.1, h⟩, hz.1.2⟩)), zero_mul]
  have key {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hL : ∀ y, L < |y| → ρ y = 0) {S R : ℝ} (hS : s₁ ≤ S)
      (hR : ∀ t ∈ Icc (0 : ℝ) 1, f (S, t) < R - L) :
      ∫ z in Ioi S ×ˢ Ico (0 : ℝ) 1, ρ (f z - R) * f' z = ∫ x, ρ x := by
    have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport
      (.intro (isCompact_closedBall 0 L) fun y hy => hL y (by simpa using hy))
    have h1 (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        ∫ s in Ioi S, ρ (f (s, t) - R) * f' (s, t) = ∫ x, ρ x := by
      have ht' := Ico_subset_Icc_self ht
      have hc : ContinuousOn (fun s => f (s, t) - R) (Ici S) := fun s hs =>
        ((hd s t (hS.trans hs)).continuousAt.sub continuousAt_const).continuousWithinAt
      have h1 := integral_comp_mul_deriv_Ioi (f := fun s => f (s, t) - R) (f' := fun s => f' (s, t))
        (g := ρ) (a := S) hc ?_
        (fun s hs => ((hd s t (hS.trans hs.le)).sub_const R).hasDerivWithinAt)
        hρ.continuousOn hρi.integrableOn ?_
      · refine h1.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hL y ?_)
        have h2 := hR t ht'
        rw [mem_Ioi, not_lt] at hy
        exact lt_of_lt_of_le (by linarith) (neg_le_abs y)
      · have h2 : Tendsto (fun s => f (S, t) + a / 2 * (s - S) - R) atTop atTop := by
          refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ ?_)
          exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop (half_pos ha)
        refine tendsto_atTop_mono' _ ?_ h2
        filter_upwards [eventually_ge_atTop S] with s hs
        linarith [hgrow S s t hS hs]
      · have hc' : ContinuousOn (fun s => f' (s, t)) (Ici S) :=
          hf'c.comp (f := fun s : ℝ => (s, t)) (by fun_prop) fun s hs => hs₁.trans_le (hS.trans hs)
        refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc S (s₁ + 2 * (R + L - m) / a))
          ((((hρ.comp_continuousOn hc).mul hc').mono Icc_subset_Ici_self).integrableOn_compact
            isCompact_Icc) measurableSet_Ici fun s hs => ?_
        have h3 := hL _ (hzero R (s, t) (hS.trans hs.1) ht' (not_le.1 fun h => hs.2 ⟨hs.1, h⟩))
        exact mul_eq_zero_of_left h3 _
    have h2 := (hint hρ hL hf'c R).mono_set (prod_mono (Ioi_subset_Ici hS) Ico_subset_Icc_self)
    have h3 := setIntegral_prod _ h2.swap
    refine ((setIntegral_prod_swap _ _ _).symm.trans h3).trans ?_
    refine (setIntegral_congr_fun measurableSet_Ico h1).trans ?_
    simp
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hρ0 : 0 ≤ ∫ x, |ρ x| := integral_nonneg fun x => abs_nonneg _
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * (∫ x, |ρ x|) < ε := by
    refine ⟨ε / ((∫ x, |ρ x|) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨S, hS, hSD⟩ : ∃ S, s₁ ≤ S ∧ ∀ z : ℝ × ℝ, S ≤ z.1 → |D z - b * f' z| ≤ δ * f' z := by
    have h1 := (hD'.sub (hf'.const_mul b)).abs
    rw [mul_comm a b, sub_self, abs_zero] at h1
    obtain ⟨S, hS, h2⟩ := ((eventually_ge_atTop s₁).and
      (hfar (h1.eventually (ge_mem_nhds (show 0 < δ * (a / 2) by positivity))))).exists
    exact ⟨S, hS, fun z hz => (h2 z hz).trans
      (mul_le_mul_of_nonneg_left (hf1 z (hS.trans hz)) hδ.le)⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, f (S, t) ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
      (f := fun t => f (S, t)) (hf.continuousOn.comp (by fun_prop) fun t _ => hs₁.trans_le hS)
    exact ⟨B, fun t ht => hB (mem_image_of_mem _ ht)⟩
  refine ⟨B + L + 1, fun R hR => ?_⟩
  have hR' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (S, t) < R - L := by linarith [hB t ht]
  have hsub : Ioi S ×ˢ Ico (0 : ℝ) 1 ⊆ Ici s₁ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (Ioi_subset_Ici hS) Ico_subset_Icc_self
  have h1 : ∫ z in Ioi s₁ ×ˢ Ico (0 : ℝ) 1, ρ (f z - R) * D z =
      ∫ z in Ioi S ×ˢ Ico (0 : ℝ) 1, ρ (f z - R) * D z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ico) (prod_mono (Ioi_subset_Ioi hS) Subset.rfl)
      fun z hz => ?_
    have h2 : z.1 ≤ S := not_lt.1 fun h => hz.2 ⟨h, hz.1.2⟩
    have h3 := hgrow z.1 S z.2 hz.1.1.le h2
    have h4 := hR' z.2 (Ico_subset_Icc_self hz.1.2)
    have h5 : 0 ≤ a / 2 * (S - z.1) := mul_nonneg (half_pos ha).le (sub_nonneg.2 h2)
    rw [hL _ (lt_of_lt_of_le (by linarith) (neg_le_abs _)), zero_mul]
  have h2 := (hint hρ hL hD R).mono_set hsub
  have h3 := ((hint hρ hL hf'c R).mono_set hsub).const_mul b
  have h4 := (hint hρ.abs (fun y hy => by rw [hL y hy, abs_zero]) hf'c R).mono_set hsub
  rw [h1, ← key hρ hL hS hR', ← integral_const_mul, Real.dist_eq, ← integral_sub h2 h3]
  refine lt_of_le_of_lt ?_ hδε
  rw [← key hρ.abs (fun y hy => by rw [hL y hy, abs_zero]) hS hR', ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h4.const_mul δ) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ico)] with z hz
  rw [mul_left_comm b, ← mul_sub, norm_mul, mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (hSD z hz.1.le) (norm_nonneg _)

end EmbeddedContact
