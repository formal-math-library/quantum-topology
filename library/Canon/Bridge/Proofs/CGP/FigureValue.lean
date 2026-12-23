import Canon.Bridge.Proofs.CGP.SurgeryValue
import Canon.Bridge.Proofs.CGP.SlicedWord
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Renormalised values of expressions as values of graphs in space

If the graph in space of the drawing of the expression of every word of slices is isotopic to a
graph that the word draws, then a renormalised value of a closed expression is a value of the
graph in space of every diagram with its figure.

## Main results

* `CGP.figuresHaveValues_of_wordsAreDrawn`
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonDiagramB.OtherBridge (rowsExpression forgetWord BracketedColour)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **A renormalised value of a closed expression is a value of its graphs in space**, once the
drawing of the expression of every word is isotopic to a graph drawn by the word. -/
theorem figuresHaveValues_of_wordsAreDrawn
    (hdrawn : ∀ (d : Canon.SlicedTangle (WeightModuleB r) (BracketedColour (WeightModuleB r)) [] [])
      (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
        RibbonGraphB.Boundary (WeightModuleB r)) RibbonGraphB.Boundary.empty) (R : D.Realisation),
      D.figure = (rowsExpression d.slices d.isPath).figure →
        ∃ G : Canon.SpaceRibbonGraph r,
          Canon.ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded (weightLabelling D.colouring)
              isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty) G ∧
            Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph G.1)
              ((Bridge.transfer r).mapDiagram (forgetWord d))) :
    FiguresHaveValues r := by
  intro t E D R x ht hDE hE
  obtain ⟨d, hd⟩ : ∃ d : Canon.SlicedTangle (WeightModuleB r) (BracketedColour (WeightModuleB r))
      [] [], Canon.SlicedTangle.DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d =
        RibbonDiagramB.OtherBridge.rowsReading.value E :=
    Quotient.exists_rep _
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn (rowsExpression d.slices d.isPath)
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  have hrows : RibbonDiagramB.OtherBridge.rowsReading.value E =
      RibbonDiagramB.OtherBridge.rowsReading.value (rowsExpression d.slices d.isPath) :=
    hd.symm.trans ((RibbonDiagramB.OtherBridge.rowsValue_rowsExpression d).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  have hdef : D.IsDeformableTo D' :=
    (RibbonDiagramB.OtherBridge.isomorphic_of_rowsValue_eq hrows hDE hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have hiso := hdef.isIsotopic (Lab := fun K => weightLabelling K) (F := Bridge.toOtherObj)
    isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p) (fun _ _ => rfl)
    (fun K K' _ _ he ha => (Bridge.transfer r).labelling_lab_eq K K' he ha) R R'
  obtain ⟨G, hG, hdraw⟩ := hdrawn d D' R' hD'
  exact ⟨G, _, Relation.EqvGen.trans _ _ _ hiso hG, hdraw,
    Bridge.isProjectiveRenormalizedValue_mapDiagram ht hE
      (RibbonDiagramB.OtherBridge.sliced_eq_forget hd.symm).symm⟩

end CGP

end
