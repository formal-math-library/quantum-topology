/-
Propagator differences are contraction kernels.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Kernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Affine

/-!
# Propagator differences as contraction kernels

A propagator difference is smooth, symmetric, of degree zero, with values in the fields, and its
support is proper, lying in those of two parametrices.

## Main results

* `BVTheory.IsPropagatorDifference.isContractionKernel`: the kernel is a contraction kernel.
* `BVTheory.IsPropagatorDifference.exists_smul`: multiples are differences from the same scale.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ Ψ : Parametrix G}
  {P : Kernel T.bundle 2}

/-- **A propagator difference is a contraction kernel.** -/
theorem IsPropagatorDifference.isContractionKernel (h : IsPropagatorDifference Φ Ψ P) :
    IsContractionKernel P where
  isSmoothKernel := h.1
  isProper j C hC := ((Φ.2.hasProperSupport j C hC).union
    (Ψ.2.hasProperSupport j C hC)).of_isClosed_subset
      ((isClosed_tsupport P).inter (hC.isClosed.preimage (continuous_apply j)))
      fun _ hx => (h.tsupport_subset hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
  reindex_eq := h.reindex_eq
  apply_eq_zero x _ hα := h.apply_of_wordDegree_ne x hα
  projectKernel_eq := h.projectKernel_eq

/-- A multiple of a propagator difference is the difference from the first parametrix to one on
the line through the two. -/
theorem IsPropagatorDifference.exists_smul (h : IsPropagatorDifference Φ Ψ P) (t : ℝ) :
    ∃ Φ' : Parametrix G, IsPropagatorDifference Φ Φ' (t • P) :=
  ⟨Parametrix.line Φ Ψ t, by
    simpa [Parametrix.line_zero] using Parametrix.isPropagatorDifference_line h 0 t⟩

end BVTheory
