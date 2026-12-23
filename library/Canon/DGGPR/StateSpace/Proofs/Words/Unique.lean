import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.DGGPR.StateSpace.Proofs.Words.Opened
import Canon.DGGPR.StateSpace.Proofs.Words.ValueExchange
import Canon.Lemmas.DGGPR.Bichrome.Lift
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lemmas.FurtherNotions.KirbyPlug.Proofs.ValueMap
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.WordsDrawn

/-!
# Uniqueness of the values of bichrome graphs in space

When all red cycles of a closed bichrome graph get one label, the graph becomes a coloured ribbon
graph.  The words of its presentations are equivalent, and so are those of deformable graphs.  So
the plain words that represent them have one value.

## Main results

* `DGGPR.equivalent_of_isPresentedBy`: the words of two presentations are equivalent.
* `DGGPR.IsBichrome.isPresentedBy_allLabelled`: presentations of the labelled graph.
* `DGGPR.value_eq_of_isDeformableTo`: **deformable bichrome graphs have one value**.
-/

open CategoryTheory MonoidalCategory Limits Set
open Canon Canon.SlicedTangle LatticeConjectures.Skein RibbonGraphB TensorCat
open Lyubashenko.Bichrome Lyubashenko.Contraction
open RibbonDiagramB.OtherBridge (BracketedColour rowsExpression forgetWord rowsReading)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DGGPR

section Presentations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]
  {G G' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {E E' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
  {d d' : SlicedTangle C (BracketedColour C) [] []}

/-- The word of a presentation draws the graph. -/
theorem exists_isDrawing_of_isPresentedBy (hE : G.IsPresentedBy E)
    (hd : rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d)
    (R : G.Realisation) :
    ∃ G₀ : Skein.RibbonLevel.ClosedGraph C,
      ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer C).labelling G.colouring)
          RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _) G.not_isFree_empty) G₀ ∧
        Skein.IsDrawing (Skein.RibbonPicture.ofGraph G₀.1)
          ((idTransfer C).mapDiagram (forgetWord d)) := by
  obtain ⟨D, hDE, hdef₀⟩ := hE
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn (rowsExpression d.slices d.isPath)
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  have hrows : rowsReading.value E = rowsReading.value (rowsExpression d.slices d.isPath) :=
    hd.trans ((RibbonDiagramB.OtherBridge.rowsValue_rowsExpression d).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  have hdef : G.IsDeformableTo D' := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hdef₀)
    ((RibbonDiagramB.OtherBridge.isomorphic_of_rowsValue_eq hrows hDE hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty)
  have hD := hdef.isIsotopic (Lab := fun K => (idTransfer C).labelling K) (F := id)
    isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p) (fun _ _ => rfl)
    (fun K K' _ _ he ha => (idTransfer C).labelling_lab_eq K K' he ha) R R'
  obtain ⟨G₀, h₀, hdraw⟩ := exists_isDrawing_of_figure_eq d D' R' hD'
  exact ⟨G₀, .trans _ _ _ hD h₀, hdraw⟩

/-- **The words of presentations of deformable graphs are equivalent.** -/
theorem equivalent_of_isPresentedBy (h : G.IsDeformableTo G') (hE : G.IsPresentedBy E)
    (hE' : G'.IsPresentedBy E')
    (hd : rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d)
    (hd' : rowsReading.value E' = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d') :
    Equivalent ((idTransfer C).mapDiagram (forgetWord d))
      ((idTransfer C).mapDiagram (forgetWord d')) := by
  obtain ⟨R⟩ := G.exists_realisation
  obtain ⟨G₀, h₀, hdraw⟩ := exists_isDrawing_of_isPresentedBy hE hd R
  have hE'' : G.IsPresentedBy E' := hE'.imp fun D hD =>
    ⟨hD.1, Relation.EqvGen.trans _ _ _ hD.2 (Relation.EqvGen.symm _ _ h)⟩
  obtain ⟨G₁, h₁, hdraw'⟩ := exists_isDrawing_of_isPresentedBy hE'' hd' R
  exact Skein.RibbonLevel.equivalent_of_isIsotopic_of_isDrawing (.trans _ _ _ (.symm _ _ h₀) h₁)
    hdraw hdraw'

end Presentations

section Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G G' : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- One label on all red cycles gives a labelled graph. -/
theorem IsBichrome.isLabelled_allLabelled (hG : IsBichrome i G) {n : ℕ}
    {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles G.figure Z) (ρ : C) :
    IsLabelled G.figure Z (fun _ => ρ) (allLabelled G ρ).figure := by
  have hl : IsCycleLabel G fun _ (_ : PUnit.{u + 1}) => ρ := fun _ _ _ _ => rfl
  have hA : ∃ x : PUnit.{u + 1} → C, (Boundary.empty : Boundary (Discrete PUnit ⥤ C)).pts =
      mapPt (relabel x) '' (Boundary.empty : Boundary (BichromeColour C)).pts :=
    ⟨fun _ => ρ, (image_empty _).symm⟩
  refine hG.isLabelled_of_lift hl hA hA hZ (a := ⟨⟩) (fun _ _ _ => rfl) ?_
  rw [hG.figure_lift hl hA hA ⟨0, zero_mem_unitSquare⟩, figure_allLabelled]
  simp only [mapSpaceFigure, image_image]
  rfl

/-- **The presentations of labelled graphs** with one label on all red cycles are those of the graph
with this label on all red edges. -/
theorem IsBichrome.isPresentedBy_allLabelled (hG : IsBichrome i G) {n : ℕ}
    {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles G.figure Z) {ρ : C}
    {G₁ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : IsLabelled G.figure Z (fun _ => ρ) G₁.figure)
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : G₁.IsPresentedBy E) : (allLabelled G ρ).IsPresentedBy E :=
  have h' := hG.isLabelled_allLabelled hZ ρ
  hE.imp fun _ hD => ⟨hD.1, Relation.EqvGen.trans _ _ _ hD.2
    (.rel _ _ (.inl (Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm))))⟩

/-- Deformable bichrome graphs are deformable with one label on all red edges. -/
theorem isDeformableTo_allLabelled (h : G.IsDeformableTo G') (ρ : C) :
    (allLabelled G ρ).IsDeformableTo (allLabelled G' ρ) :=
  FurtherNotions.KirbyPlug.isDeformableTo_mapColours _ _ _ h

end Labels

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] {F F' : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F'}
  {G G' : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty} {ρ : C}
  {E E' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
  {d d' : SlicedTangle C (BracketedColour C) [] []}
  {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {hj : IsRightDualCoend F j} {α : 𝟙_ C ⟶ F}
  {red : C → Prop} {I : ObjectProperty C} {hI : ModifiedTrace.IsIdeal I} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f)}
  {J : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t → List (TangleEnd C) → List (Sl C)}
  {Z Z' : List (Sl C)}

/-- **The values of plain words that represent deformable bichrome graphs are equal.** -/
theorem value_eq_of_isDeformableTo (h : G.IsDeformableTo G')
    (hE : (allLabelled G ρ).IsPresentedBy E) (hE' : (allLabelled G' ρ).IsPresentedBy E')
    (hd : rowsReading.value E = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d)
    (hd' : rowsReading.value E' = DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d')
    (hr : IsReadable J (valueExchange hj α red hI ht) (forgetWord d).slices)
    (hZ : IsOpened J (valueExchange hj α red hI ht) (forgetWord d).slices Z)
    (hZ' : IsOpened J (valueExchange hj α red hI ht) (forgetWord d').slices Z')
    (hA : IsAdmissible red I Z) : value j α red t Z = value j α red t Z' := by
  have e := equivalent_of_isPresentedBy (isDeformableTo_allLabelled h ρ) hE hE' hd hd'
  rw [← slices_mapDiagram_idTransfer] at hr hZ hZ'
  exact (value_eq_of_rel (hZ.unique_of_equivalent e hr hZ') hA).2

end Values

end DGGPR
