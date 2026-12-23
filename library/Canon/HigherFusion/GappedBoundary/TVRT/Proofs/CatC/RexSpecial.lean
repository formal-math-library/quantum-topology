/-
The diagram of strings of right exact functors is special.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelledStrings
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexExistence
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexSegal
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.SpecialDiagram
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.UnitReading

/-!
# Families of right exact functors

Families of finitely cocomplete linear categories over `⟨m⟩`, their right exact functors and the
transformations between these are families of such over `⟨1⟩`.

## Main results

* `FurtherProofs.CatC.isSpecialDiagram_rexDiagram`
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

open Displayed

/-- The diagram of strings of right exact functors is special. -/
theorem isSpecialDiagram_rexDiagram : IsSpecialDiagram rexDiagram where
  isStringColumn m := rexEdge.isLocal_toCondition.isStringColumn
  eq_of_hom m x y f := Condition.eq_of_hom f
  exists_point m x := by
    choose A ε hε using fun j => (RexPoint.isRexFamily (x j)).exists_isReading
    obtain ⟨V, hV, h⟩ := exists_isRexFamily m A
    choose δ hδ using h
    let y : RexPoint m := ⟨V, hV.prop⟩
    exact ⟨y, fun j => exists_isInvertibleString
      (x := (columnMap rexDiagram (SegalGamma.segalMorphism m j) _).obj y)
      ⟨RexPoint.isRexFamily _, δ j, (hδ j).1, (hδ j).2⟩ ⟨RexPoint.isRexFamily (x j), ε j, hε j⟩⟩
  exists_edge m x y f := by
    have h := IsRexFamily.exists_edge (RexPoint.isRexFamily x) (RexPoint.isRexFamily y)
      (H := fun j => (f j).obj.val) (fun j => (f j).obj.property.2 OrderHom.id)
      (fun j => congrArg Condition.Cell.val ((f j).property 0))
      (fun j => congrArg Condition.Cell.val ((f j).property 1))
    obtain ⟨W, hW, h₀, h₁, h⟩ := h
    refine ⟨⟨⟨W, hW.prop⟩, Fin.forall_fin_two.2 ⟨Condition.Cell.ext_val h₀,
      Condition.Cell.ext_val h₁⟩⟩, fun j => ?_⟩
    obtain ⟨e, he⟩ := h j
    exact ⟨Condition.cellIso e he⟩
  existsUnique_hom m x y g g' u := by
    have h := IsRexEdge.existsUnique_map (g'.obj.property.2 OrderHom.id)
      (g.obj.property.2 OrderHom.id) (fun i => congrArg Condition.Cell.val
        ((g'.property i).trans (g.property i).symm)) fun j => (u j).2
    obtain ⟨S, ⟨hS, hS'⟩, h⟩ := h
    exact ⟨⟨S, hS⟩, fun j => Subtype.ext (hS' j), fun v hv => Subtype.ext (h v.1 ⟨v.2, fun j =>
      congrArg Subtype.val (hv j)⟩)⟩

instance (m : SegalGamma) : IsDiscrete ((column rexDiagram m).obj (op ⦋0⦌)) where
  subsingleton := (isSpecialDiagram_rexDiagram.isStringColumn m).isThin
  eq_of_hom := Condition.eq_of_hom

end FurtherProofs.CatC
