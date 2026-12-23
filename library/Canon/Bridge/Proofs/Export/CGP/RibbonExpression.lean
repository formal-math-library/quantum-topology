import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn

/-!
# Closed diagrams of a ribbon category deform into planar expressions

The pipeline which draws closed diagrams of weight modules by expressions works over every ribbon
category, colours being carried by the identity functor.

## Main results

* `Export.exists_expression_isDeformableTo_of_ribbon`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export

open CGP CGP.Bridge RibbonSkein.OtherBridge
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonDiagramB.OtherBridge (BracketedColour rowsExpression forgetWord forgetSlice bracketWord
  slices_forget_bracketWord)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]

/-- The identity carries the ribbon structure. -/
def idTransfer (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
    [BraidedCategory V] [Canon.RibbonCategory V] : RibbonTransfer (𝟭 V) where
  dual _ := Iso.refl _
  map_coevaluation _ := by simp
  map_evaluation _ := by simp
  map_twist _ := rfl

/-- The graph in space of a drawing of the expression of a word is isotopic to one drawn by the
word. -/
theorem exists_isIsotopic_isDrawing_rowsExpression
    (d : Canon.SlicedTangle V (BracketedColour V) [] [])
    (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
      RibbonGraphB.Boundary.empty) (R : D.Realisation)
    (hD : D.figure = (rowsExpression d.slices d.isPath).figure) :
    ∃ G : Canon.ClosedEmbeddedRibbonGraph V (Canon.CouponColour V) (𝓡 3)
        (EuclideanSpace ℝ (Fin 3)),
      Canon.ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer V).labelling D.colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty) G ∧
      Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph G.1)
        ((idTransfer V).mapDiagram (forgetWord d)) := by
  obtain ⟨T, hT⟩ := Canon.Skein.RibbonLevel.exists_graph_isDrawing (forgetWord d)
  have himg : T.1.image ⊆ Canon.Skein.columnBox (-1) 1 := fun z hz => by
    rw [← Canon.Skein.RibbonPicture.points_ofGraph] at hz
    exact ⟨(hT.1 z hz).1.le, (hT.1 z hz).2.2.le, abs_le.1 (hT.1 z hz).2.1⟩
  obtain ⟨T₁, η, hη, h₁, hw⟩ :=
    (isColumnWord_of_isDrawing hT).exists_straightWord isPositiveEmbedding_id_euclidean
  obtain ⟨T₂, h₂, F, hF, hshow⟩ := exists_showsFigure_rowsExpression
    isPositiveEmbedding_id_euclidean
    (fun x => (exists_showsFigure_bracketedSlice isPositiveEmbedding_id_euclidean x).imp
      fun F hF => ⟨hF.1, fun T hab hx => hF.2 T hab hx fun _ _ _ _ _ _ => ⟨_, rfl⟩⟩)
    d.slices d.isPath (a := -1) (b := 1) (by norm_num) hw
  obtain ⟨D', -, hD', -⟩ := id hF
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation
    (D' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
      RibbonGraphB.Boundary.empty)
  have hdef : D.IsDeformableTo D' :=
    RibbonGraphB.Diagram.Isomorphic.isDeformableTo
      (Relation.EqvGen.symm _ _ (hF.isomorphic hD' hD))
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have hisoD := hdef.isIsotopic (Lab := fun K => (idTransfer V).labelling K) (F := id)
    RibbonGraphB.isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p)
    (fun _ _ => rfl)
    (fun K K' _ _ he ha => (idTransfer V).labelling_lab_eq K K' he ha) R R'
  refine ⟨T.substitute (𝟭 V).obj (idTransfer V).translateCoupon, ?_,
    (idTransfer V).isDrawing_substitute hT⟩
  have h := (h₁.mono (Canon.Skein.columnBox_subset (a := -1) (b := 1) (by linarith)
    (by linarith))).trans h₂
  rw [← hD'] at hshow
  exact .trans _ _ _ hisoD (.trans _ _ _
    ((idTransfer V).isIsotopic_of_showsFigure R' (h.image_subset himg) hshow)
    (.symm _ _ h.1.substitute))

/-- Every closed diagram coloured in a ribbon category deforms into the drawing of an
expression. -/
theorem exists_expression_isDeformableTo_of_ribbon
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
      RibbonGraphB.Boundary.empty) :
    ∃ (E : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
        RibbonGraphB.Boundary.empty),
      D.figure = E.figure ∧ D.IsDeformableTo Λ := by
  obtain ⟨RΛ⟩ := Λ.exists_realisation
  set G := RΛ.embedded ((idTransfer V).labelling Λ.colouring)
    isEmbeddingOn_ofCoords3 (subset_univ _) Λ.not_isFree_empty
  have hobj : Bijective (𝟭 V).obj := bijective_id
  obtain ⟨G', d', hiso, hdraw⟩ := Canon.Skein.RibbonLevel.exists_isIsotopic_isDrawing G
  obtain ⟨d, rfl⟩ := (idTransfer V).exists_mapDiagram_eq hobj (s := []) (t := []) d'
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨RD⟩ := RibbonGraphB.Diagram.exists_realisation D
  obtain ⟨G'', hiso', hdraw'⟩ := exists_isIsotopic_isDrawing_rowsExpression _ D RD hD
  rw [show forgetWord (bracketWord d) = d from
    Canon.SlicedTangle.ext (slices_forget_bracketWord d)] at hdraw'
  refine ⟨_, D, hD, ?_⟩
  exact RibbonGraphB.Exists.isDeformableTo_of_isIsotopic RD RΛ
    ((idTransfer V).labelling D.colouring) ((idTransfer V).labelling Λ.colouring)
    (fun _ _ h => h)
    (fun c c' h => (idTransfer V).arrow_eq_of_labelling_lab_eq hobj Λ.colouring D.colouring h)
    spaceEquiv (.trans _ _ _ hiso' (.trans _ _ _
      (Canon.Skein.OneWord.isIsotopic_of_isDrawing hdraw' hdraw) (.symm _ _ hiso)))

end Export

end
