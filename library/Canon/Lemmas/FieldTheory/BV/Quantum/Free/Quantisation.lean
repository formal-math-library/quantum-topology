/-
The quantisation of a free theory.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.DefectFlow

/-!
# The quantisation of a free theory

A free theory, one without interaction, has for each gauge fixing the quantisation whose effective
interactions are all zero.

## Main definitions

* `BVTheory.GaugeFixing.freeQuantisation`: this quantisation.
-/

open scoped Manifold ContDiff
open Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

/-- **The quantisation of a free theory** by effective interactions that are zero. -/
def GaugeFixing.freeQuantisation {T : ClassicalTheory n M} (G : GaugeFixing T)
    (h : T.interaction = 0) : Quantisation G :=
  have := T.t2Space
  have := T.isManifold
  have hT := isInteraction_zero_series T.bundle
  { interaction := fun _ => 0
    isInteraction := fun _ => hT
    exists_firstDerivative := fun _ i k => ⟨fun _ _ => 0, fun _ _ => hT.isDistribution i k,
      fun _ _ _ => contMDiff_const, fun _ _ => by simp⟩
    isRGFlow := fun _ _ P _ => ⟨fun _ => 0, rfl, rfl, fun _ => hT, fun i m _ w _ t => by
      rcases i with _ | i <;> simpa [hbarShift, contract, seriesCross_zero_series_left] using
        hasDerivAt_const t (0 : ℝ)⟩
    master_equation := fun _ K _ i m _ w _ => by
      rcases i with _ | i <;> simp [opDerivation, hbarShift, bvLaplacian, contract,
        regularisedBracket, seriesCross_zero_series_left]
    locality := fun _ _ _ _ => ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩, fun _ _ =>
      distSupport_zero.trans_subset (Set.empty_subset _)⟩
    tendsto_interaction := fun _ _ _ k w _ => by
      rw [h]
      exact tendsto_const_nhds }

end BVTheory
