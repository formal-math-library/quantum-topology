/-
Roots of perturbed functions near a simple zero.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact

/-!
# Roots of perturbed functions

Near a simple zero `θ` of `G` the function `G - u q` has exactly one root for small `u`, a simple
one of the same slope sign, and it leaves `θ` with the speed `q θ / G' θ`.

## Main results

* `FloerLinks.Sweep.exists_roots`: the roots and their speed.
* `FloerLinks.Sweep.eventually_flip`: a function with a speed at zero changes its sign there.
-/

open Set Filter
open scoped Topology

namespace FloerLinks.Sweep

variable {G q : ℝ → ℝ} {θ lo hi : ℝ}

/-- For small `u` the perturbed function has one root in an interval about a simple zero. -/
theorem eventually_existsUnique_root (hG : ContDiff ℝ 1 G) (hq : ContDiff ℝ 1 q)
    (hθ : θ ∈ Ioo lo hi) (h0 : G θ = 0) (hd : ∀ v ∈ Icc lo hi, 0 < deriv G θ * deriv G v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), (∃ s ∈ Ioo lo hi, G s = u * q s) ∧
      (∀ v ∈ Icc lo hi, ∀ v' ∈ Icc lo hi, G v = u * q v → G v' = u * q v' → v = v') ∧
      ∀ v ∈ Icc lo hi, 0 < deriv G θ * (deriv G v - u * deriv q v) := by
  have hG' := hG.continuous_deriv_one
  have hq' := hq.continuous_deriv_one
  have hlohi : lo ≤ hi := (hθ.1.trans hθ.2).le
  have hd' : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ v ∈ Icc lo hi,
      0 < deriv G θ * (deriv G v - u * deriv q v) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun v hv => by
      refine ContinuousAt.eventually_lt continuousAt_const ?_ (by simpa using hd v hv)
      fun_prop
  have hinj : ∀ u, (∀ v ∈ Icc lo hi, 0 < deriv G θ * (deriv G v - u * deriv q v)) →
      StrictMonoOn (fun v => deriv G θ * (G v - u * q v)) (Icc lo hi) := fun u hu => by
    have hder : ∀ v, HasDerivAt (fun v => deriv G θ * (G v - u * q v))
        (deriv G θ * (deriv G v - u * deriv q v)) v := fun v =>
      ((hG.differentiable one_ne_zero v).hasDerivAt.sub
        ((hq.differentiable one_ne_zero v).hasDerivAt.const_mul u)).const_mul _
    refine strictMonoOn_of_deriv_pos (convex_Icc lo hi)
      (fun v _ => (hder v).continuousAt.continuousWithinAt) fun v hv => ?_
    rw [(hder v).deriv]
    exact hu v (interior_subset hv)
  have hm := hinj 0 (fun v hv => by simpa using hd v hv)
  have hlo : deriv G θ * (G lo - 0 * q lo) < 0 := by
    have := hm (left_mem_Icc.2 hlohi) (Ioo_subset_Icc_self hθ) hθ.1
    simpa [h0] using this
  have hhi : 0 < deriv G θ * (G hi - 0 * q hi) := by
    have := hm (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 hlohi) hθ.2
    simpa [h0] using this
  have hlo' : ∀ᶠ u in 𝓝 (0 : ℝ), deriv G θ * (G lo - u * q lo) < 0 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hlo
  have hhi' : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < deriv G θ * (G hi - u * q hi) :=
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) hhi
  filter_upwards [hd', hlo', hhi'] with u hu hl hh
  have hne : deriv G θ ≠ 0 := left_ne_zero_of_mul (hd θ (Ioo_subset_Icc_self hθ)).ne'
  have key : ∀ v, deriv G θ * (G v - u * q v) = 0 ↔ G v = u * q v := fun v => by
    rw [mul_eq_zero, or_iff_right hne, sub_eq_zero]
  refine ⟨?_, fun v hv v' hv' e e' =>
    (hinj u hu).injOn hv hv' (((key v).2 e).trans ((key v').2 e').symm), hu⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo hlohi
    (f := fun v => deriv G θ * (G v - u * q v))
    (by have := hG.continuous; have := hq.continuous; fun_prop) ⟨hl, hh⟩
  exact ⟨s, hs, (key s).1 hs0⟩

/-- **The roots near a simple zero**, their slopes and their speed at zero. -/
theorem exists_roots (hG : ContDiff ℝ 1 G) (hq : ContDiff ℝ 1 q) (hθ : θ ∈ Ioo lo hi)
    (h0 : G θ = 0) (hd : ∀ v ∈ Icc lo hi, 0 < deriv G θ * deriv G v) (hq0 : q θ ≠ 0) :
    ∃ s : ℝ → ℝ, (∀ᶠ u in 𝓝 (0 : ℝ), s u ∈ Ioo lo hi ∧
        (∀ v ∈ Icc lo hi, G v = u * q v ↔ v = s u) ∧
        0 < deriv G θ * (deriv G (s u) - u * deriv q (s u))) ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℝ), s u ≠ θ) ∧
      Tendsto s (𝓝 0) (𝓝 θ) ∧
      Tendsto (fun u => (s u - θ) / u) (𝓝[≠] 0) (𝓝 (q θ / deriv G θ)) := by
  classical
  let s : ℝ → ℝ := fun u =>
    if h : ∃ v ∈ Ioo lo hi, G v = u * q v then h.choose else θ
  have hev := eventually_existsUnique_root hG hq hθ h0 hd
  have hs : ∀ᶠ u in 𝓝 (0 : ℝ), s u ∈ Ioo lo hi ∧
      (∀ v ∈ Icc lo hi, G v = u * q v ↔ v = s u) ∧
      0 < deriv G θ * (deriv G (s u) - u * deriv q (s u)) := by
    filter_upwards [hev] with u ⟨hex, huniq, hpos⟩
    have hsu : s u ∈ Ioo lo hi ∧ G (s u) = u * q (s u) := by
      simp only [s, dif_pos hex]
      exact hex.choose_spec
    exact ⟨hsu.1, fun v hv => ⟨fun e => huniq v hv _ (Ioo_subset_Icc_self hsu.1) e hsu.2,
      fun e => e ▸ hsu.2⟩, hpos _ (Ioo_subset_Icc_self hsu.1)⟩
  have ht : Tendsto s (𝓝 0) (𝓝 θ) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hsub : Icc (max lo (θ - ε / 2)) (min hi (θ + ε / 2)) ⊆ Icc lo hi :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    filter_upwards [hs, eventually_existsUnique_root hG hq (θ := θ)
      (lo := max lo (θ - ε / 2)) (hi := min hi (θ + ε / 2))
      ⟨max_lt hθ.1 (sub_lt_self _ (div_pos hε zero_lt_two)), lt_min hθ.2
          (lt_add_of_pos_right _ (div_pos hε zero_lt_two))⟩ h0
      (fun v hv => hd v (hsub hv))] with u h₁ h₂
    obtain ⟨-, hu, -⟩ := h₁
    obtain ⟨⟨v, hv, hve⟩, -, -⟩ := h₂
    rw [← (hu v (hsub (Ioo_subset_Icc_self hv))).1 hve, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right lo (θ - ε / 2)).trans hv.1.le,
      hv.2.le.trans (min_le_right hi (θ + ε / 2))]
  have hne : ∀ᶠ u in 𝓝[≠] (0 : ℝ), s u ≠ θ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs, self_mem_nhdsWithin]
      with u h hu0 e
    obtain ⟨hmem, hu, -⟩ := h
    have := (hu (s u) (Ioo_subset_Icc_self hmem)).2 rfl
    rw [e, h0] at this
    exact hq0 ((mul_eq_zero.1 this.symm).resolve_left hu0)
  refine ⟨s, hs, hne, ht, ?_⟩
  have hslope : Tendsto (fun u => slope G θ (s u)) (𝓝[≠] 0) (𝓝 (deriv G θ)) :=
    (hG.differentiable one_ne_zero θ).hasDerivAt.tendsto_slope.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht.mono_left nhdsWithin_le_nhds, hne⟩)
  refine ((hq.continuous.continuousAt.tendsto.comp (ht.mono_left nhdsWithin_le_nhds)).div hslope
    (left_ne_zero_of_mul (hd θ (Ioo_subset_Icc_self hθ)).ne')).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs, hne, self_mem_nhdsWithin]
    with u h hsu hu0
  obtain ⟨hmem, hu, -⟩ := h
  have hu0' : u ≠ 0 := hu0
  have he := (hu (s u) (Ioo_subset_Icc_self hmem)).2 rfl
  have hq' : q (s u) ≠ 0 := fun e => hsu <| hev.self_of_nhds.2.1 (s u) (Ioo_subset_Icc_self hmem)
    θ (Ioo_subset_Icc_self hθ) (by simp [he, e]) (by simp [h0])
  simp only [Pi.div_apply, Function.comp_apply, slope_def_field, h0, sub_zero, he]
  field_simp

/-- **A function with a nonzero speed at zero changes its sign there.** -/
theorem eventually_flip {d : ℝ → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hd : Tendsto (fun u => d u / u) (𝓝[≠] 0) (𝓝 l)) :
    ∀ᶠ η in 𝓝 (0 : ℝ), η ≠ 0 →
      (d (-η) < 0 ∧ 0 < d η) ∨ (0 < d (-η) ∧ d η < 0) := by
  have h : ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < l * (d u / u) :=
    (tendsto_const_nhds.mul hd).eventually (eventually_gt_nhds (mul_self_pos.2 hl))
  rw [eventually_nhdsWithin_iff] at h
  have h' := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h
  filter_upwards [h, h'] with η h₁ h₂ hη
  have a := h₁ hη
  have b := h₂ (neg_ne_zero.2 hη)
  rw [← mul_div_assoc, div_pos_iff] at a b
  rcases lt_or_gt_of_ne hl with hl' | hl' <;> rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
    rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ <;> first
      | exact .inl ⟨by nlinarith, by nlinarith⟩
      | exact .inr ⟨by nlinarith, by nlinarith⟩

end FloerLinks.Sweep
