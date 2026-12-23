/-
Gauge fixings with propagators that are symmetric up to smooth forms.
-/
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricRepresentatives

/-!
# Existence of symmetric propagators

Classes have representatives vanishing near their parts of the boundary, and these have a
propagator that is symmetric up to smooth forms.

## Main results

* `FieldTheoryResults.BVBFV.exists_gaugeFixing_isSymmetricUpToSmooth`: every polarised manifold has a gauge
  fixing whose propagator is symmetric up to smooth forms.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- **Every polarised manifold has a gauge fixing with a symmetric propagator.** -/
theorem exists_gaugeFixing_isSymmetricUpToSmooth :
    ∃ gf : GaugeFixing P, IsSymmetricUpToSmooth gf.propagator := by
  choose repA hA hA0 using fun p => PolarisedManifold.exists_representatives P P.isClopen_aPart p
  choose repB hB hB0 using
    fun p => PolarisedManifold.exists_representatives P P.isClopen_aPart.compl p
  obtain ⟨η, hη, hsym⟩ := exists_isPropagator_isSymmetricUpToSmooth P hA hB hA0 hB0
  exact ⟨⟨repA, hA, repB, hB, η, hη⟩, hsym⟩

end FieldTheoryResults.BVBFV
