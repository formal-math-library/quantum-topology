import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Critical points with a nonzero cubic on the kernel are isolated

A critical point at which every direction of the kernel of the second derivative is a multiple of
one along which the third derivative does not vanish has no critical points near it.

## Main results

* `CobordismLow.iteratedDeriv_three_comp_smul`: the third derivative along a line.
* `CobordismLow.eventually_fderiv_ne_zero_of_cubic`: the isolation.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace CobordismLow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- The derivative along a line of a map differentiable at one of its points. -/
theorem hasDerivAt_comp_smul_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {r : ℝ} {k : E} (hg : DifferentiableAt ℝ g (r • k)) :
    HasDerivAt (fun t : ℝ ↦ g (t • k)) (fderiv ℝ g (r • k) k) r :=
  hg.hasFDerivAt.comp_hasDerivAt r (by simpa using (hasDerivAt_id r).smul_const k)

/-- The third derivative along a line through the origin is the second derivative, twice along the
line, of the first along the line. -/
theorem iteratedDeriv_three_comp_smul (hf : ContDiffAt ℝ 3 f 0) (k : E) :
    iteratedDeriv 3 (fun r : ℝ ↦ f (r • k)) 0 =
      fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ fderiv ℝ f η k) ξ k) 0 k := by
  have hg : ContDiffAt ℝ 2 (fun η ↦ fderiv ℝ f η k) 0 :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hh : ContDiffAt ℝ 1 (fun ξ ↦ fderiv ℝ (fun η ↦ fderiv ℝ f η k) ξ k) 0 :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hline : Tendsto (fun r : ℝ ↦ r • k) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ k)
  have h₁ : deriv (fun r : ℝ ↦ f (r • k)) =ᶠ[𝓝 0] fun r ↦ fderiv ℝ f (r • k) k :=
    (hline.eventually (hf.eventually (by simp))).mono fun r hr ↦
      (hasDerivAt_comp_smul_line (hr.differentiableAt (by norm_num))).deriv
  have h₂ : deriv (fun r : ℝ ↦ fderiv ℝ f (r • k) k) =ᶠ[𝓝 0]
      fun r ↦ fderiv ℝ (fun η ↦ fderiv ℝ f η k) (r • k) k :=
    (hline.eventually (hg.eventually (by simp))).mono fun r hr ↦
      (hasDerivAt_comp_smul_line (g := fun η ↦ fderiv ℝ f η k)
        (hr.differentiableAt (by norm_num))).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [(h₁.deriv.trans h₂).deriv_eq]
  have h₃ := (hasDerivAt_comp_smul_line (g := fun ξ ↦ fderiv ℝ (fun η ↦ fderiv ℝ f η k) ξ k)
    (r := 0) (k := k) (by rw [zero_smul]; exact hh.differentiableAt (by norm_num))).deriv
  simpa using h₃

/-- **Isolation by the cubic.** Near a critical point at which each direction in the kernel of the
second derivative is a multiple of one with nonzero third derivative there is no other one. -/
theorem eventually_fderiv_ne_zero_of_cubic [FiniteDimensional ℝ E] (hf : ContDiffAt ℝ 3 f 0)
    (h0 : fderiv ℝ f 0 = 0)
    (h : ∀ k ≠ 0, fderiv ℝ (fderiv ℝ f) 0 k = 0 → ∃ (u : E) (c : ℝ), k = c • u ∧
      iteratedDeriv 3 (fun r : ℝ ↦ f (r • u)) 0 ≠ 0) :
    ∀ᶠ ξ in 𝓝[≠] 0, fderiv ℝ f ξ ≠ 0 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  by_contra hcon
  have hfreq : ∃ᶠ ξ in 𝓝[≠] (0 : E), fderiv ℝ f ξ = 0 :=
    (not_eventually.1 hcon).mono fun ξ hξ ↦ not_not.1 hξ
  obtain ⟨ξ, hξt, hξ0⟩ := exists_seq_forall_of_frequently hfreq
  -- the directions of a sequence of critical points have a limit
  have hne : ∀ᶠ n in atTop, ξ n ≠ 0 :=
    (hξt.eventually (eventually_mem_nhdsWithin)).mono fun n hn ↦ hn
  have hξ : Tendsto ξ atTop (𝓝 0) := hξt.mono_right nhdsWithin_le_nhds
  let e : ℕ → E := fun n ↦ ‖ξ n‖⁻¹ • ξ n
  obtain ⟨k, -, φ, hφ, hek⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : E))
    (r := 1)) (x := e) fun n ↦ mem_closedBall_zero_iff.2 (by
      by_cases hn : ξ n = 0
      · simp [e, hn]
      · simp [e, norm_smul, hn])
  have hne' : ∀ᶠ n in atTop, ξ (φ n) ≠ 0 := hφ.tendsto_atTop.eventually hne
  have hξ' : Tendsto (fun n ↦ ξ (φ n)) atTop (𝓝 0) := hξ.comp hφ.tendsto_atTop
  have hk1 : ‖k‖ = 1 := tendsto_nhds_unique hek.norm (tendsto_const_nhds.congr'
    (hne'.mono fun n hn ↦ by simp [e, norm_smul, norm_ne_zero_iff.2 hn]))
  have hk0 : k ≠ 0 := norm_ne_zero_iff.1 (by rw [hk1]; exact one_ne_zero)
  have hexp : ∀ n, ξ (φ n) ≠ 0 → ξ (φ n) = ‖ξ (φ n)‖ • e (φ n) := fun n hn ↦ by
    simp [e, smul_smul, norm_ne_zero_iff.2 hn]
  -- the limit lies in the kernel
  have hf2 : ContDiffAt ℝ 2 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  have hker : fderiv ℝ (fderiv ℝ f) 0 k = 0 := by
    have ho : (fun n ↦ fderiv ℝ (fderiv ℝ f) 0 (ξ (φ n))) =o[atTop] fun n ↦ ξ (φ n) := by
      simpa [Function.comp_def, hξ0, h0] using
        ((hf2.differentiableAt (by norm_num)).hasFDerivAt.isLittleO.comp_tendsto hξ').neg_left
    refine norm_eq_zero.1 (tendsto_nhds_unique
      ((((fderiv ℝ (fderiv ℝ f) 0).continuous.tendsto k).comp hek).norm) ?_)
    refine ho.norm_norm.tendsto_div_nhds_zero.congr fun n ↦ ?_
    simp [e, norm_smul, div_eq_inv_mul]
  obtain ⟨u, c, hku, hu⟩ := h k hk0 hker
  have hc : c ≠ 0 := fun hc ↦ hk0 (by simp [hku, hc])
  have hker' : fderiv ℝ (fderiv ℝ f) 0 u = 0 := by
    rw [hku, map_smul] at hker
    exact (smul_eq_zero.1 hker).resolve_left hc
  -- the derivative along the kernel vanishes to second order along the sequence
  let g : E → ℝ := fun η ↦ fderiv ℝ f η u
  have hg : ContDiffAt ℝ 2 g 0 := hf2.clm_apply contDiffAt_const
  have hg1 : fderiv ℝ g 0 = 0 := by
    ext v
    rw [fderiv_clm_apply (hf2.differentiableAt (by norm_num)) (differentiableAt_const u)]
    simp [(hf.isSymmSndFDerivAt (by norm_num)).eq v u, hker']
  have hg2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) 0 :=
    ((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hg.eventually (by simp))
  have hd : ∀ n, ξ (φ n) ≠ 0 → ‖ξ (φ n)‖ < ρ → ∃ r ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fderiv ℝ g) (r • ξ (φ n)) (e (φ n)) (e (φ n)) = 0 := by
    intro n hn hlt
    set v := ξ (φ n) with hv
    have hin : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (r • v) := fun r hr ↦ hball (by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr.2).trans_lt hlt)
    have hd₁ : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ g (t • v)) (fderiv ℝ g (r • v) v) r :=
      fun r hr ↦ hasDerivAt_comp_smul_line ((hin r hr).differentiableAt (by norm_num))
    have hd₂ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (t • v) v)
        (fderiv ℝ (fderiv ℝ g) (r • v) v v) r := fun r hr ↦ by
      simpa using (hasDerivAt_comp_smul_line
        (((hin r hr).fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num))).clm_apply (hasDerivAt_const r v)
    obtain ⟨r₁, hr₁, hr₁0⟩ := exists_hasDerivAt_eq_zero (zero_lt_one' ℝ)
      (fun r hr ↦ (hd₁ r hr).continuousAt.continuousWithinAt)
      (by simp [g, h0, hv, hξ0 (φ n)]) fun r hr ↦ hd₁ r (Ioo_subset_Icc_self hr)
    obtain ⟨r₂, hr₂, hr₂0⟩ := exists_hasDerivAt_eq_zero hr₁.1
      (fun r hr ↦ (hd₂ r ⟨hr.1, hr.2.trans hr₁.2.le⟩).continuousAt.continuousWithinAt)
      (by simp [hg1, hr₁0]) fun r hr ↦ hd₂ r ⟨hr.1.le, (hr.2.trans hr₁.2).le⟩
    refine ⟨r₂, ⟨hr₂.1.le, (hr₂.2.trans hr₁.2).le⟩, ?_⟩
    simp [e, ← hv, hr₂0]
  -- so the third derivative along the limit vanishes
  have hev : ∀ᶠ n in atTop, ∃ r ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fderiv ℝ g) (r • ξ (φ n)) (e (φ n)) (e (φ n)) = 0 := by
    filter_upwards [hne', hξ'.eventually (Metric.ball_mem_nhds _ hρ)] with n hn hlt
    exact hd n hn (mem_ball_zero_iff.1 hlt)
  choose! r hr hr0 using fun n (hn : ∃ r ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fderiv ℝ g) (r • ξ (φ n)) (e (φ n)) (e (φ n)) = 0) ↦ hn
  have hrξ : Tendsto (fun n ↦ r n • ξ (φ n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hξ')
    filter_upwards [hev] with n hn
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr n hn).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr n hn).2
  have hlim : Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ g) (r n • ξ (φ n)) (e (φ n)) (e (φ n))) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ g) 0 k k)) := by
    have happ : Continuous fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E ↦ q.1 q.2 q.2 :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    exact (happ.tendsto _).comp ((hg2.tendsto.comp hrξ).prodMk_nhds hek)
  have hzero := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (hr0 n hn).symm))
  refine hu ?_
  rw [iteratedDeriv_three_comp_smul hf, fderiv_clm_apply
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (differentiableAt_const u)]
  rw [hku] at hzero
  simp only [map_smul, smul_eq_mul, mul_eq_zero, hc, false_or] at hzero
  simpa [hc] using hzero

end CobordismLow
