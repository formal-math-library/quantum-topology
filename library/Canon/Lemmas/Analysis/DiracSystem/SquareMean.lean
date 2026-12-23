/-
Limits in square mean on a normed space.
-/
import Canon.Lemmas.Analysis.DiracSystem.WeakDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Limits in square mean

Sequences of square integrable functions with values in a finite-dimensional inner product space
that are Cauchy for the integral of the squared distance have a limit, and their pairings with a
test function converge.

## Main results

* `DiracSystem.exists_memLp_tendsto`: the limit.
* `DiracSystem.tendsto_integral_inner`: convergence of pairings.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace DiracSystem

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The squared distance of two classes in `L²` is the integral of the squared distance. -/
theorem norm_toLp_sub_sq {f g : E → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hf.sub hg)] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  rfl

/-- A sequence that is Cauchy in square mean has a square integrable limit. -/
theorem exists_memLp_tendsto [CompleteSpace F] {f : ℕ → E → F} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : ∀ δ > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → ∫ x, ‖f i x - f j x‖ ^ 2 ∂μ < δ) :
    ∃ w, MemLp w 2 μ ∧ Tendsto (fun n => ∫ x, ‖f n x - w x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hc : CauchySeq fun n => (hf n).toLp (f n) := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
    obtain ⟨N, hN⟩ := h (δ ^ 2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [norm_toLp_sub_sq]
    exact hN i hi j hj
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w, Lp.memLp w, ?_⟩
  have h0 : Tendsto (fun n => ‖(hf n).toLp (f n) - w‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw).pow 2
  refine h0.congr fun n => ?_
  have h1 := norm_toLp_sub_sq (hf n) (Lp.memLp w)
  rwa [Lp.toLp_coeFn] at h1

/-- Convergence in square mean gives convergence of the pairings with a square integrable
function. -/
theorem tendsto_integral_inner {φ w : E → F} {f : ℕ → E → F} (hφ : MemLp φ 2 μ)
    (hw : MemLp w 2 μ) (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => ∫ x, ‖f n x - w x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪φ x, f n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪φ x, w x⟫ ∂μ)) := by
  have hpair : ∀ {g : E → F} (hg : MemLp g 2 μ),
      ⟪hφ.toLp φ, hg.toLp g⟫ = ∫ x, ⟪φ x, g x⟫ ∂μ := fun {g} hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hl : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hw.toLp w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hs := h.sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr fun n => ?_
    rw [← norm_toLp_sub_sq (hf n) hw, Real.sqrt_sq (norm_nonneg _)]
  simpa only [hpair] using (tendsto_const_nhds (x := hφ.toLp φ)).inner (𝕜 := ℝ) hl

end DiracSystem
