/-
The order of the parametrices in a difference of propagators.
-/
import Canon.Lemmas.FieldTheory.BV.FreePoint
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose

/-!
# Differences of propagators

The smooth kernel of the difference of two propagators belongs to its two parametrices in their
order. From a parametrix to itself it is zero, and a kernel is the difference in both directions
only if it is zero.

## Main results

* `Checks.PropagatorDifference.self_iff`, `Checks.PropagatorDifference.swap_iff`: the kernels that
  are no difference of the propagators of two given parametrices.
* `Checks.PropagatorDifference.not_isPropagatorDifference_one`: an example on a point.
-/

open BVTheory
open scoped Manifold ContDiff

namespace Checks.PropagatorDifference

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ Ψ : Parametrix G} {P : Kernel T.bundle 2}

/-- The difference of a propagator with itself is the zero kernel alone. -/
theorem self_iff : IsPropagatorDifference Φ Φ P ↔ P = 0 := by
  have h0 : IsPropagatorDifference Φ Φ 0 :=
    ⟨contMDiff_const, fun t _ => by simp [kernelIntegral]⟩
  exact ⟨fun h => h.eq h0, fun h => h ▸ h0⟩

/-- **The order of the parametrices matters**: a kernel other than zero is not the difference in
both directions. -/
theorem swap_iff (h : IsPropagatorDifference Φ Ψ P) : IsPropagatorDifference Ψ Φ P ↔ P = 0 := by
  refine ⟨fun h' => ?_, fun h0 => ?_⟩
  · have e : P = (-1 : ℝ) • P := h'.eq h.symm
    rwa [neg_one_smul, self_eq_neg] at e
  · subst h0
    simpa using h.symm

/-- In the free theory on a point the kernel with all values one is no difference of propagators. -/
theorem not_isPropagatorDifference_one (Φ Ψ : Parametrix FreePoint.gauge) :
    ¬IsPropagatorDifference Φ Ψ fun _ _ => 1 := fun h =>
  one_ne_zero (congrFun₂ (FreePoint.propagatorDifference_eq_zero h) ![0, 0] ![0, 0])

end Checks.PropagatorDifference
