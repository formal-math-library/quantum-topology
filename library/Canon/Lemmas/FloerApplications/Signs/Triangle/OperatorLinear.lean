/-
The operator of a representative on the triangle is linear.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField

/-!
# Linearity on the triangle

The operator of a representative is the operator of the fields of its structure and its potential,
so it is linear on the admitted unknowns, and borders and relative signs apply to it.

## Main results

* `FarFloer.Signs.contDiffWithinAt_strip`: smoothness in the strip at a point of the triangle.
* `FarFloer.Signs.isLinearMap_triangleOperator`: linearity.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator frameStructure)

noncomputable section

namespace FarFloer.Signs

/-- A function smooth on the triangle is smooth in the strip at each of its points. -/
theorem contDiffWithinAt_strip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f ContactIndependence.triangleStrip) {p : ℝ × ℝ}
    (hp : p ∈ ContactIndependence.triangleStrip) :
    ContDiffWithinAt ℝ ∞ f HeegaardFloer.strip p :=
  (hf p hp).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2))

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operator of a representative is linear on the admitted unknowns. -/
theorem isLinearMap_triangleOperator (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    IsLinearMap ℝ fun u : triangleSectionSubmodule d => triangleOperator r K u := by
  convert isLinearMap_triangleFieldOperator (frameStructure r K) r.potential using 3
  rfl

end FarFloer.Signs
