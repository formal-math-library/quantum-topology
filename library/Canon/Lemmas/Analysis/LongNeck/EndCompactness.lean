import Canon.Lemmas.Analysis.LongNeck.Decay
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Compactness on a manifold with a cylindrical end

A set of sections which is precompact on every finite piece and whose parts beyond the pieces are
uniformly small is precompact.

## Main results

* `LongNeck.totallyBounded_of_pieces`: precompactness from the pieces and small tails.
-/

open Filter Topology Set

noncomputable section

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : ℕ → Type*}
  [∀ k, NormedAddCommGroup (Z k)] [∀ k, NormedSpace ℝ (Z k)]

/-- **Pieces and small tails**: a set precompact on each finite piece, with tails going to zero
uniformly, is totally bounded. -/
theorem totallyBounded_of_pieces {s : Set E} (piece : ∀ k, E →L[ℝ] Z k)
    (glue : ∀ k, Z k →L[ℝ] E) (hpiece : ∀ k, TotallyBounded (piece k '' s)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (htail : ∀ x ∈ s, ∀ k, ‖x - glue k (piece k x)‖ ≤ r k) :
    TotallyBounded s := by
  refine Metric.totallyBounded_iff.2 fun δ hδ => ?_
  obtain ⟨k, hk⟩ := (hr.eventually_lt_const (half_pos hδ)).exists
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.1 ((hpiece k).image (glue k).uniformContinuous) _ (half_pos hδ)
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover ⟨_, mem_image_of_mem _ hx, rfl⟩)
  refine mem_iUnion₂.2 ⟨y, hy, Metric.mem_ball.2 ?_⟩
  rw [Metric.mem_ball] at hxy
  have := htail x hx k
  rw [← dist_eq_norm] at this
  linarith [dist_triangle x (glue k (piece k x)) y]


end LongNeck
