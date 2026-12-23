/-
The limits of flow lines are rest points.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Reversal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes

/-!
# The limits of flow lines

## Main results

* `SemilinearFlow.IsFlowLine.isDiagonal_left`, `SemilinearFlow.IsFlowLine.isDiagonal_right`: they
  are rest points.
-/

open Filter Topology
open FurtherProofs.InstantonKnot (IsDiagonal)
open FurtherProofs.MonopoleKnot (eq_zero_of_tendsto_deriv)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {N : H → H} {x x' : H} {y : ℝ → H}

/-- A flow line starts at a rest point. -/
theorem IsFlowLine.isDiagonal_left (h : IsFlowLine b lam N x x' y) (hN : ContinuousAt N x) :
    IsDiagonal b lam x (-N x) := fun k => by
  have h1 := tendsto_const_nhds.inner (𝕜 := ℝ) (x := b k) h.tendsto_atBot
  exact sub_eq_zero.1 (eq_zero_of_tendsto_deriv (h.isSolution k) h1 ((tendsto_const_nhds.inner
    (hN.tendsto.comp h.tendsto_atBot).neg).sub (h1.const_mul (lam k))))

/-- A flow line ends at a rest point. -/
theorem IsFlowLine.isDiagonal_right (h : IsFlowLine b lam N x x' y) (hN : ContinuousAt N x') :
    IsDiagonal b lam x' (-N x') := by
  simpa using isDiagonal_neg_iff.1 (h.reverse.isDiagonal_left hN.neg)

end SemilinearFlow
