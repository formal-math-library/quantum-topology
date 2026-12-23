/-
An embedded circle from one period of a regular curve.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.CircleImmersion
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Circles from one period

A curve that is regular at every time of `[0, T)`, repeats itself near time zero after the time
`T` and is injective on `[0, T)` runs once round a smoothly embedded circle.

## Main results

* `BorderedFloer.Gluing.exists_circle_of_period`: the circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter

noncomputable section

namespace BorderedFloer.Gluing

/-- A curve regular and injective on one period, which repeats itself after it, traces a smoothly
embedded circle. -/
theorem exists_circle_of_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [T2Space N]
    [IsManifold 𝓘(ℝ, E) ∞ N] {g : ℝ → N} {T : ℝ} (hT : 0 < T)
    (hsm : ∀ t ∈ Ico 0 T, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ g t ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, E) g t ≠ 0)
    (hper : ∀ᶠ t in 𝓝 (0 : ℝ), g (t + T) = g t) (hinj : InjOn g (Ico 0 T)) :
    ∃ c : Circle → N, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ c ∧ range c = g '' Ico 0 T := by
  set γ : ℝ → N := fun t => g (toIcoMod hT 0 t) with hγdef
  have hperγ : Function.Periodic γ T := fun t => by
    simp only [hγdef, toIcoMod_add_right]
  have hmod : ∀ t, toIcoMod hT 0 t ∈ Ico 0 T := fun t => by
    simpa using toIcoMod_mem_Ico hT 0 t
  -- near every time the curve is a translate of `g`
  have hloc : ∀ t, ∀ᶠ u in 𝓝 t, γ u = g (u - toIcoDiv hT 0 t • T) := by
    intro t
    set n := toIcoDiv hT 0 t
    have hn : t - n • T ∈ Ico (0 : ℝ) T := by
      have := hmod t
      rwa [toIcoMod] at this
    have hsub : Tendsto (fun u => u - n • T) (𝓝 t) (𝓝 (t - n • T)) :=
      (continuous_id.sub continuous_const).tendsto t
    have hadd : ∀ u, γ u = γ (u - n • T) := fun u => (hperγ.sub_zsmul_eq n).symm
    rcases hn.1.eq_or_lt with h0 | h0
    · rw [← h0] at hsub
      filter_upwards [hsub (inter_mem hper (Ioo_mem_nhds (neg_lt_zero.2 hT) hT))] with u hu
      obtain ⟨hu1, hu2⟩ := hu
      rw [hadd u]
      rcases le_or_gt 0 (u - n • T) with h | h
      · exact congrArg g ((toIcoMod_eq_self hT).2 ⟨h, by simpa using hu2.2⟩)
      · rw [← hperγ (u - n • T)]
        show g (toIcoMod hT 0 (u - n • T + T)) = _
        rw [(toIcoMod_eq_self hT).2 ⟨by linarith [hu2.1], by linarith⟩]
        exact hu1
    · filter_upwards [hsub (Ioo_mem_nhds h0 hn.2)] with u hu
      rw [hadd u]
      exact congrArg g ((toIcoMod_eq_self hT).2 ⟨hu.1.le, by simpa using hu.2⟩)
  have hγ : ∀ t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ t ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t ≠ 0 := by
    intro t
    set n := toIcoDiv hT 0 t
    have hn : t - n • T ∈ Ico (0 : ℝ) T := by
      have := hmod t
      rwa [toIcoMod] at this
    obtain ⟨h1, h2⟩ := hsm _ hn
    have hshift : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u : ℝ => u - n • T) t :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine ⟨(h1.comp (f := fun u : ℝ => u - n • T) t hshift).congr_of_eventuallyEq (hloc t),
      fun h => h2 ?_⟩
    rw [Filter.EventuallyEq.mfderiv_eq (hloc t), show (fun u => g (u - n • T)) = g ∘ fun u : ℝ => u - n • T from rfl,
      mfderiv_comp t (h1.mdifferentiableAt (by simp)) (hshift.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, fderiv_sub_const] at h
    rw [fderiv_fun_id] at h
    exact h
  set c₀ : ℝ := T / (2 * π) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set δ : ℝ → N := fun t => γ (c₀ * t) with hδdef
  have hδsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ δ :=
    ContMDiff.comp (g := γ) (fun t => (hγ t).1) (contDiff_const.mul contDiff_id).contMDiff
  have hδper : Function.Periodic δ (2 * π) := fun t => by
    show γ (c₀ * (t + 2 * π)) = γ (c₀ * t)
    rw [mul_add, show c₀ * (2 * π) = T by rw [hc₀]; field_simp]
    exact hperγ _
  have hδd : ∀ t, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) δ t ≠ 0 := fun t =>
    Surface.CircleImmersion.mfderiv_comp_mul_ne_zero (fun t => (hγ t).1) hc₀pos.ne' (hγ _).2
  refine ⟨Manifold.circleDescent δ, Manifold.isSmoothEmbedding_circleDescent (by simp) hδsm hδper
    hδd fun s t h => ?_, ?_⟩
  · have h1 := hinj (hmod _) (hmod _) h
    refine ⟨toIcoDiv hT 0 (c₀ * s) - toIcoDiv hT 0 (c₀ * t), ?_⟩
    simp only [toIcoMod, zsmul_eq_mul] at h1
    push_cast
    have h2 : c₀ * (s - t) =
        ((toIcoDiv hT 0 (c₀ * s) : ℝ) - toIcoDiv hT 0 (c₀ * t)) * T := by linarith
    have hcT : c₀ * (2 * π) = T := by rw [hc₀]; field_simp
    refine mul_left_cancel₀ hc₀pos.ne' (h2.trans ?_)
    rw [mul_left_comm, hcT]
  · rw [Manifold.range_circleDescent hδper]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, hmod _, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨t / c₀, ?_⟩
      show γ (c₀ * (t / c₀)) = g t
      rw [mul_div_cancel₀ _ hc₀pos.ne']
      exact congrArg g ((toIcoMod_eq_self hT).2 ⟨ht.1, by simpa using ht.2⟩)

end BorderedFloer.Gluing
