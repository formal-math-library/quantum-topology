/-
Admissibility of the diagrams of integral surgeries on a knot in the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift

/-!
# Diagrams of integral surgeries

A surgery with non-zero integral slope on a knot in the three-sphere is a rational homology
sphere, so each of its diagrams with one basepoint is admissible.

## Main results

* `FloerAnalysis.Surgery.isAdmissible_of_isOrientedDehnSurgery`: admissibility.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FloerAnalysis.Surgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

/-- Every diagram with one basepoint of a surgery with slope `a ≠ 0` on a knot in the
three-sphere is admissible. -/
theorem isAdmissible_of_isOrientedDehnSurgery {a : ℤ} (hz : T.IsZeroFramed) (ha : a ≠ 0)
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => a)
      (fun _ => 1) oN)
    {o : Manifold.Orientation (𝓡 3) N} {D : PointedDiagram} (hD : D.IsDiagramOf o)
    (hk : D.k = 1) : D.IsAdmissible :=
  hD.isAdmissible_of_isRationalHomologySphere hk
    (isRationalHomologySphere_and_firstHomologyOrder hz ha h).1

end FloerAnalysis.Surgery
