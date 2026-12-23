import Canon.Bridge.Proofs.CGP.SlicedArcCap
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# The model pictures show the expressions of words

The picture of a word with bracketed coupons, in which the arcs of both directions are plain,
shows the expression of the word, in which two of the directions are composites.

## Main results

* `RibbonDiagramB.OtherBridge.draws_sliceFigure`, `RibbonDiagramB.OtherBridge.draws_wordFigure`.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- A picture of an expression is one of every expression with its class. -/
theorem Draws.congr {F : Figure C} {T T' : RibbonDiagramB C X Y} (h : Draws F T)
    (e : rowsReading.value T = rowsReading.value T') : Draws F T' := by
  obtain ⟨D, D', hD, hD', e'⟩ := h
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn T'
  exact ⟨D, E, hD, hE, e'.trans
    (Diagram.toHom_eq_of_isomorphic ℤ (isomorphic_of_rowsValue_eq e hD' hE))⟩

/-- The picture of an elementary tangle shows its expression. -/
theorem draws_genFigure : ∀ g : Generator C (BracketedColour C),
    Draws (genFigure g) (genExpression g)
  | .crossing _ _ true => Draws.refl _
  | .crossing _ _ false => Draws.refl _
  | .cup (V, true) => Draws.refl (RibbonDiagramB.cup V)
  | .cup (V, false) => draws_cup_down V
  | .cap (V, false) => Draws.refl (RibbonDiagramB.cap V)
  | .cap (V, true) => draws_cap_up V
  | .coupon _ => Draws.refl _

/-- The picture of a slice shows its expression. -/
theorem draws_sliceFigure (x : Slice C (BracketedColour C)) :
    Draws (sliceFigure x) (rowsSliceExpression x) :=
  (Draws.refl (RibbonDiagramB.struct (sliceIn x))).stack
    (((Draws.refl (RibbonDiagramB.id (nest x.left))).beside
        ((draws_genFigure x.gen).beside (Draws.refl (RibbonDiagramB.id (nest x.right))))).stack
      (Draws.refl (RibbonDiagramB.struct (sliceOut x))))

/-- The picture of a word shows its expression. -/
theorem draws_wordFigure : ∀ {s t : List (TangleEnd C)} (w : List (Slice C (BracketedColour C)))
    (h : IsPath s w t), Draws (wordFigure w s) (rowsExpression w h)
  | s, t, [], h => by
    obtain rfl : s = t := h
    refine (Draws.refl (RibbonDiagramB.id (nest s))).congr ?_
    exact (CategoryTheory.Functor.map_id _ _).symm
  | s, t, x :: w, h => by
    obtain ⟨rfl, h'⟩ := h
    refine ((draws_sliceFigure x).stack (draws_wordFigure w h')).congr ?_
    exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm

end RibbonDiagramB.OtherBridge

end
