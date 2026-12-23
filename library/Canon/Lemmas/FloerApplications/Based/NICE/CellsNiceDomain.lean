/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# CellsNiceDomain on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

noncomputable section

open HeegaardFloer HeegaardFloer.CurveFamily

namespace FarFloer.Based.Cells

open FloerAnalysis FloerAnalysis.Cells

/-- The two families of circles of a based diagram as a crossing pair. -/
def cellPair (D : BasedDiagram) : CurvePair D.Surface D.d where
  curve c := if c then D.upper else D.lower
  isCurveFamily c := by
    cases c
    exacts [D.isCurveFamily_lower, D.isCurveFamily_upper]
  crosses := D.crosses

end FarFloer.Based.Cells

