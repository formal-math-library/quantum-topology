/-
The step propagator of the mixed interval on the two halves of the interval.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalHalves
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator

/-!
# The step propagator on two halves

Two intervals with `A` at the left glue to one with `A` at the left.  The step at the diagonal
restricts to the step on each half, vanishes on pairs with the first point in the lower half and
the second in the upper, and not the other way round.

## Main results

* `FieldTheoryResults.BVBFV.IntervalWitness.exists_stepSpace`: residual data on the glued interval.
* `FieldTheoryResults.BVBFV.IntervalWitness.pullback_step`: the restrictions of its propagator.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open scoped Manifold ContDiff
open Set Manifold

set_option maxSynthPendingDepth 3

open _root_.BVBFV IntervalModel IntervalPropagator Manifold.IntervalForms

local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

/-- The glued interval has `A` at the left. -/
theorem gluedPart_left : gluedPart leftEnd leftEnd = leftEnd := by
  ext (z | z)
  · exact ⟨fun _ => ⟨z, rfl⟩, fun _ => Or.inl ⟨Sum.inl z, ⟨z, rfl⟩, rfl⟩⟩
  · refine ⟨?_, fun ⟨_, h⟩ => absurd h Sum.inl_ne_inr⟩
    rintro (⟨y, -, h⟩ | ⟨y, ⟨_, hy⟩, h⟩)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd (hy.trans (Sum.inr.inj h)) Sum.inl_ne_inr

/-- The glued interval carries residual data without coordinates, with the step as propagator. -/
theorem exists_stepSpace : ∃ W : ResidualSpace (interval (gluedPart leftEnd leftEnd)),
    IsEmpty W.Res ∧ W.propagator = kernel _ 0 0 0 := by
  rw [gluedPart_left]
  exact ⟨ResidualSpace.ofBases acyclicBases, inferInstanceAs (IsEmpty acyclicBases.gaugeData.Res),
    rfl⟩

/-- The pull-back of the step of the glued interval to pairs of points of the pieces. -/
abbrev stepOn (f g : (interval leftEnd).M → (interval (gluedPart leftEnd leftEnd)).M) :
    (interval leftEnd).PairForm 0 :=
  Manifold.pullback ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (Prod.map f g)
    (kernel (gluedPart leftEnd leftEnd) 0 0 0)

/-- **The step on the halves**: it restricts to the step on each, is zero from the lower to the
upper half, and is not zero from the upper to the lower. -/
theorem pullback_step :
    stepOn lower lower = kernel leftEnd 0 0 0 ∧ stepOn upper upper = kernel leftEnd 0 0 0 ∧
      stepOn lower upper = 0 ∧ stepOn upper lower ≠ 0 := by
  have hl : ∀ a b : unitInterval,
      stepAffine 0 0 0 (lower a, lower b) = stepAffine 0 0 0 (a, b) := fun a b => by
    simp [stepAffine, lower, halfMap]
  have hu : ∀ a b : unitInterval,
      stepAffine 0 0 0 (upper a, upper b) = stepAffine 0 0 0 (a, b) := fun a b => by
    simp [stepAffine, upper, halfMap]
  have hlu : ∀ a b : unitInterval, stepAffine 0 0 0 (lower a, upper b) = 0 := fun a b => by
    have h : ¬ ((upper b : unitInterval) : ℝ) < (lower a : unitInterval) := by
      simp only [lower, upper, halfMap]
      linarith [a.2.2, b.2.1]
    simp [stepAffine]
    exact not_lt.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x; ext w
    exact hl x.1 x.2
  · funext x; ext w
    exact hu x.1 x.2
  · funext x; ext w
    exact hlu x.1 x.2
  · intro h
    have h1 : stepAffine 0 0 0 (upper 1, lower 0) = 0 :=
      congrArg (fun F : (interval leftEnd).PairForm 0 =>
        F ((1 : unitInterval), (0 : unitInterval)) ![]) h
    simp [stepAffine, lower, upper, halfMap] at h1

end FieldTheoryResults.BVBFV.IntervalWitness

end
