/-
The Gray category with duals of a defect theory.
-/
import Canon.DefectTQFT.Gray.Duals.Statements
import Canon.Lemmas.DefectTQFT.Gray.LimitCategory

/-!
# A defect theory gives a linear Gray category with duals

The bends, folds and straightenings of a presentation obey the laws of duals up to isotopy, so every
theory turns its balls into a linear Gray category with duals, and the 3-morphisms of the limit are
its 3-morphisms.

## Main results

* `DefectTQFT.tZ_isLinearGrayCategoryWithDuals_proved`.
-/

open CategoryTheory

namespace DefectTQFT

universe v u

/-- The structure of a defect theory of dimension three for diagrams with folds is a linear Gray
category with duals.

Route: zigzags by isotopy and functoriality (`DualPresentation.zigzag_dagger_eq`,
`DualPresentation.zigzag_eq`); the folds of a unit and of a composite agree as diagrams
(`FoldedSequence.coev_comp`), the coevaluations of an identity and of a composite as balls
(`DualPresentation.coevBall_id`, `DualPresentation.coevBall_comp`); strict pivotality through mates
(`DualPresentation.isTurnedShell_mate`, `mate_mate_of`); the equations of triangulators by applying
the theory to the pictures (`DualPresentation.HasCellRules.hasTriangulatorEquations`); the Gray
category underneath (`Presentation.isCoherent`, `Presentation.crossing_natural`); all this for
representatives (`DefectTQFT.limitEquiv`). Departures: representatives are constructed
(`nonempty_dualPresentation`), pictures are compared as cells with a set of rules
(`DualPresentation.isLinearGrayCategoryWithDuals_of`), and the theory is first lifted to the
universe of the limits (`liftModules`). -/
theorem tZ_isLinearGrayCategoryWithDuals_proved {k : Type v} [Field k] {D : DefectData.{u} 3}
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] : (tZ Z).IsLinearGrayCategoryWithDuals :=
  isLinearGrayCategoryWithDuals_tZ Z

end DefectTQFT
