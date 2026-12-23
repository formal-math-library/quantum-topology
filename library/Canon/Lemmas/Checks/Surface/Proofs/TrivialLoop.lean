/-
Trivial loops of surfaces.
-/
import Canon.Lemmas.Surface.PlaneChartsCurve

/-!
# A loop of a surface is contractible exactly when it bounds a disc

Frohman, Kania-Bartoszyńska and Lê (p. 6) call a loop on a surface trivial if it bounds a disc.
`Surface.IsContractibleCurve` asks that the loop be null-homotopic instead.  By a theorem of
Epstein the two conditions agree on every surface without boundary, in particular on closed surfaces
less finitely many points.  `Checks.boundsDisk_iff_isContractibleCurve` has the surfaces with
boundary.

## Main results

* `Checks.TrivialLoop.isContractibleCurve_iff`
-/

open scoped Manifold

namespace Checks.TrivialLoop

open Surface

/-- **A loop of a surface without boundary is contractible exactly when it bounds a disc.** -/
theorem isContractibleCurve_iff {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (C : Set F) :
    IsContractibleCurve C ↔ BoundsDisk C :=
  ⟨fun h => h.boundsDisk_of_hasPlaneCharts fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simp⟩, fun h => h.isContractibleCurve⟩

end Checks.TrivialLoop
