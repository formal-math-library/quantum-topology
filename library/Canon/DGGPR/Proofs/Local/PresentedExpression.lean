/-
Every closed diagram is presented by an expression.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Every closed diagram is presented by an expression
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every closed diagram is presented by some expression. -/
theorem exists_isPresentedBy_expression
    (T : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      T.IsPresentedBy E := by
  obtain ⟨E, D, hD, hdef⟩ := exists_isDeformableTo_drawn (X := FreeMonoidalCategory.unit)
    (Y := FreeMonoidalCategory.unit) T
  exact ⟨E, D, hD, hdef.symm⟩

end RibbonGraphB.Diagram

end
