/-
Compactness and estimates read on a dense set.
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Compact operators and estimates on dense sets

A completion of a space of smooth sections is reached through a map `e` with dense range. A
bounded operator on it is compact when the images of bounded smooth sequences have Cauchy
subsequences, and an estimate on smooth sections holds on the completion.

## Main results

* `EllipticFredholm.isCompactOperator_of_denseRange`: compactness from smooth sequences.
* `EllipticFredholm.norm_le_of_denseRange`: the estimate on the completion.
-/

open Filter Topology Metric

namespace EllipticFredholm

variable {𝕜 X Y Z α : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {e : α → X}

/-- An operator into a Banach space is compact if every bounded sequence in a dense set has a
subsequence with Cauchy image. -/
theorem isCompactOperator_of_denseRange [CompleteSpace Z] (K : X →L[𝕜] Z) (he : DenseRange e)
    (h : ∀ s : ℕ → α, (∀ n, ‖e (s n)‖ ≤ 2) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq fun n => K (e (s (φ n)))) :
    IsCompactOperator K := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (K : X →ₗ[𝕜] Z) one_pos).2
    (IsSeqCompact.isCompact fun z hz => ?_)
  have hex : ∀ n : ℕ, ∃ a, ‖e a‖ ≤ 2 ∧ dist (K (e a)) (z n) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨x, hx, rfl⟩, hzx⟩ := mem_closure_iff.1 (hz n) _ hn
    have hU : IsOpen (ball (0 : X) 2 ∩ K ⁻¹' ball (z n) (1 / ((n : ℝ) + 1))) :=
      isOpen_ball.inter (isOpen_ball.preimage K.continuous)
    obtain ⟨a, ha⟩ := he.exists_mem_open hU
      ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two),
        by rw [Set.mem_preimage, mem_ball']; exact hzx⟩
    exact ⟨a, (mem_ball_zero_iff.1 ha.1).le, ha.2⟩
  choose s hs hd using hex
  obtain ⟨φ, hφ, hc⟩ := h s hs
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto (z ∘ φ) atTop (𝓝 w) := by
    refine hw.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd (φ n)).le) ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  exact ⟨w, isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => hz _), φ, hφ, ht⟩

/-- An a priori estimate on a dense set holds everywhere. -/
theorem norm_le_of_denseRange (D : X →L[𝕜] Y) (K : X →L[𝕜] Z) (he : DenseRange e) {C : ℝ}
    (h : ∀ a, ‖e a‖ ≤ C * (‖D (e a)‖ + ‖K (e a)‖)) (x : X) : ‖x‖ ≤ C * (‖D x‖ + ‖K x‖) :=
  he.induction_on x (isClosed_le continuous_norm (by fun_prop)) h

end EllipticFredholm
