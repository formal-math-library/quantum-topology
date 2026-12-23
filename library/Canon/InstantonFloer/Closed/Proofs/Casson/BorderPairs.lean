/-
Continuity of families of smooth pairs in square mean.
-/
import Canon.InstantonFloer.Closed.Proofs.Spectral.PairFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ConeContinuity

/-!
# Families of pairs

Pairs whose function and forms are continuous in parameter and point together give a continuous
family of fields, the hypothesis on borders of the parity of a flow of shifted Hessians.

## Main results

* `FarTopology.InstantonClosed.Casson.continuous_pairFields`: the criterion.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Jointly continuous functions and forms give a continuous family of fields.** -/
theorem continuous_pairFields {Y : Type*} [TopologicalSpace Y] {v : Y → PairFields e}
    (h₀ : Continuous fun q : Y × M => (toPair (v q.1)).1 q.2)
    (h₁ : ∀ a, Continuous fun q : Y × M => (toPair (v q.1)).2 a q.2) : Continuous v := by
  refine continuous_frameFields (continuous_induced_rng.2 ?_)
  have h : ∀ k : Fin 4, Continuous fun q : Y × M => (v q.1 q.2).1 k :=
    Fin.cases h₀ fun a => h₁ a
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi h)

end FarTopology.InstantonClosed.Casson

end
