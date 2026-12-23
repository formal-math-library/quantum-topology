import Canon.Bridge.Proofs.CGP.SlicedPictures
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# The expression of the encircling word and the encircling tangle

The word of a circle round a bundle has the circle born left of the bundle, the tangle has it born
right of the bundle.  Moving the minimum under or over the bundle joins the two words, so a
diagram that draws the first expression is deformable into a drawing of the tangle.

## Main results

* `Export.Encircled.exists_isDeformableTo_encirclingTangle`
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace Export.Encircled

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB.OtherBridge (BracketedColour rowsExpression rowsReading lineReading lineRow
  nest Draws exists_project_eq_eqToHom ends_lineRow ends_nest genExpression value_genExpression
  rowsValue_rowsExpression lineRow_eq)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The class of an expression, when it is that of the word `w` of slices. -/
private abbrev IsClassOf {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (w : List (Slice C (BracketedColour C))) : Prop :=
  ∃ d, rowsReading.value T = homMk d ∧ d.slices = w

/-- Composites are read by concatenation. -/
private theorem IsClassOf.comp {X Y Z : FreeMonoidalCategory (C × Bool)}
    {S : RibbonDiagramB C X Y} {T : RibbonDiagramB C Y Z}
    {v w : List (Slice C (BracketedColour C))} (hS : IsClassOf S v) (hT : IsClassOf T w) :
    IsClassOf (S.comp T) (v ++ w) := by
  obtain ⟨d, hd, rfl⟩ := hS
  obtain ⟨e, he, rfl⟩ := hT
  exact ⟨d.comp e, (congrArg₂ (· ≫ ·) hd he).trans (homMk_comp d e), rfl⟩

/-- Juxtapositions are read by whiskering. -/
private theorem IsClassOf.tensor {X Y X' Y' : FreeMonoidalCategory (C × Bool)}
    {S : RibbonDiagramB C X Y} {T : RibbonDiagramB C X' Y'}
    {v w : List (Slice C (BracketedColour C))} (hS : IsClassOf S v) (hT : IsClassOf T w) :
    IsClassOf (S.tensor T) (v.map (Slice.whisker · [] (RibbonDiagramB.ends X')) ++
      w.map (Slice.whisker · (RibbonDiagramB.ends Y) [])) := by
  obtain ⟨d, hd, rfl⟩ := hS
  obtain ⟨e, he, rfl⟩ := hT
  refine ⟨d.tensor e, (congrArg₂ (· ⊗ₘ ·) hd he).trans (tensorHom_homMk d e), ?_⟩
  rw [← ends_lineRow (K := BracketedColour C) X', ← ends_lineRow (K := BracketedColour C) Y]
  rfl

/-- Rebracketings are read by no slice. -/
private theorem isClassOf_struct {X Y : FreeMonoidalCategory (C × Bool)} (q : X ⟶ Y) :
    IsClassOf (RibbonDiagramB.struct q) [] := by
  obtain ⟨h, hq⟩ := exists_project_eq_eqToHom (K := BracketedColour C) q
  exact ⟨_, hq.trans (eqToHom_eq_homMk h), rfl⟩

/-- The encircling tangle has the class of the expression of the encircling word. -/
theorem rowsValue_encirclingTangle (o : Bool) (U : C) (s : List (TangleEnd C)) :
    rowsReading.value (encirclingTangle o U (nest s)) =
      rowsReading.value (rowsExpression (encirclingWord (Coupon := BracketedColour C) o s U)
        (isPath_encirclingWord o s U)) := by
  have hn : (lineRow (K := BracketedColour C) (nest s)).ends = s :=
    (ends_lineRow _).trans (ends_nest s)
  have hid : ∀ X : FreeMonoidalCategory (C × Bool), IsClassOf (RibbonDiagramB.id X) [] :=
    fun X => ⟨_, id_eq_homMk _, rfl⟩
  have hcup : IsClassOf (RibbonDiagramB.cup U) [⟨[], .cup (U, true), []⟩] := ⟨_, rfl, rfl⟩
  -- twist, crossing and maximum are the maximum of the upward end
  have hcap : IsClassOf (genExpression (C := C) (.cap (U, true))) [⟨[], .cap (U, true), []⟩] :=
    ⟨_, (value_genExpression (fun {_ _} box => box) (.cap (U, true))).trans
      ((Category.id_comp _).trans (Category.comp_id _)), rfl⟩
  have hbraid : IsClassOf
      (if o then
        (RibbonDiagramB.crossing (nest s) (.of (U, true))).comp
          (RibbonDiagramB.crossing (.of (U, true)) (nest s))
      else
        (RibbonDiagramB.crossingInv (.of (U, true)) (nest s)).comp
          (RibbonDiagramB.crossingInv (nest s) (.of (U, true))))
      (braidWord o s [(U, true)] ++ braidWord o [(U, true)] s) := by
    cases o
    · refine IsClassOf.comp ?_ ?_
      · refine ⟨crossingDiagram false (lineRow (nest s)) (lineRow (.of (U, true))), rfl, ?_⟩
        exact congrArg (braidWord false · [(U, true)]) hn
      · refine ⟨crossingDiagram false (lineRow (.of (U, true))) (lineRow (nest s)), rfl, ?_⟩
        exact congrArg (braidWord false [(U, true)]) hn
    · refine IsClassOf.comp ?_ ?_
      · refine ⟨crossingDiagram true (lineRow (nest s)) (lineRow (.of (U, true))), rfl, ?_⟩
        exact congrArg (braidWord true · [(U, true)]) hn
      · refine ⟨crossingDiagram true (lineRow (.of (U, true))) (lineRow (nest s)), rfl, ?_⟩
        exact congrArg (braidWord true [(U, true)]) hn
  have hT : IsClassOf (encirclingTangle o U (nest s)) _ :=
    (isClassOf_struct _).comp (((hid _).tensor hcup).comp ((isClassOf_struct _).comp
      ((hbraid.tensor (hid _)).comp ((isClassOf_struct _).comp
        (((hid _).tensor hcap).comp (isClassOf_struct _))))))
  obtain ⟨d, hd, hslices⟩ := hT
  rw [hd, rowsValue_rowsExpression ⟨_, isPath_encirclingWord o s U⟩, eqToHom_eq_homMk,
    eqToHom_eq_homMk, homMk_comp, homMk_comp]
  refine homMk_eq_of_wordIsotopic ?_
  refine WordIsotopic.trans (.of_eq d.isPath ?_)
    (WordIsotopic.trans ((wordIsotopic_encirclingWord o s U).symm.cast hn.symm hn.symm)
      (.of_eq (hn.symm ▸ isPath_encirclingWord o s U) ?_))
  · simp [hslices, RibbonDiagramB.ends, ends_nest, Slice.whisker]
  · simp [SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.id]

/-- **The tangle in the cube.** A figure that draws the expression of the encircling word is that
of a diagram deformable into a drawing of the encircling tangle. -/
theorem exists_isDeformableTo_encirclingTangle (o : Bool) (U : C) (s : List (TangleEnd C))
    {F : Figure C}
    (hF : Draws F (rowsExpression (encirclingWord (Coupon := BracketedColour C) o s U)
      (isPath_encirclingWord o s U))) :
    ∃ E E' : Diagram (RibbonDiagramB.boundary (nest s)) (RibbonDiagramB.boundary (nest s)),
      E.figure = F ∧ E.IsDeformableTo E' ∧ E'.figure = (encirclingTangle o U (nest s)).figure := by
  obtain ⟨E, E', hE, hE', he⟩ := hF.congr (rowsValue_encirclingTangle o U s).symm
  exact ⟨E, E', hE, (RibbonCat.isomorphic_of_toHom_eq he).isDeformableTo
    (RibbonDiagramB.isCentred_boundary _) (RibbonDiagramB.isCentred_boundary _), hE'⟩

end Export.Encircled

end
