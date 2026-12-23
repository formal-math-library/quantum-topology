import Canon.HigherCat.SymmetricMonoidalSegal
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ColumnEquivalence
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ColumnProducts
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.SpecialDiagram

/-!
# The space of a special diagram

The space of a special diagram of strings is a symmetric monoidal 2-fold Segal space: its Segal maps
go to the space of a product of simplicial categories.

## Main results

* `FurtherProofs.CatC.IsSpecialDiagram.isSymmetricMonoidalSegal`
-/

open CategoryTheory Limits HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
open BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}}

/-- The Segal map of a diagram of strings, to the product of simplicial categories. -/
abbrev columnSegal (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}) (m : ℕ) :
    column Q m ⟶ piColumn fun _ : Fin m => column Q (1 : ℕ) :=
  piLift fun j => (Functor.curry.obj Q).map (SegalGamma.segalMorphism m j)

/-- Edges of a special diagram are families of edges. -/
theorem IsSpecialDiagram.isEquivalence_stringsLift (hQ : IsSpecialDiagram Q) (m : ℕ)
    (x y : (column Q m).obj (op ⦋0⦌)) : (stringsLift (columnSegal Q m)
      (forall_fin_two_eq (x := x) (y := y) rfl rfl)).IsEquivalence where
  faithful := ⟨fun {s t} u v h => ObjectProperty.hom_ext _ ((hQ.existsUnique_hom m x y s t
    fun j => (columnMap Q (SegalGamma.segalMorphism m j) _).map u.hom).unique (fun _ => rfl)
      fun j => (congrFun (congrArg (fun t => t.hom) h) j).symm)⟩
  full := ⟨fun {s t} u => by
    obtain ⟨v, hv, -⟩ := hQ.existsUnique_hom m x y s t u.hom
    exact ⟨⟨v⟩, ObjectProperty.hom_ext _ (funext hv)⟩⟩
  essSurj := ⟨fun e => by
    obtain ⟨g, hg⟩ := hQ.exists_edge m x y fun j => ⟨e.obj j, Fin.forall_fin_two.2
      ⟨congrFun (e.property 0) j, congrFun (e.property 1) j⟩⟩
    exact ⟨g, ⟨ObjectProperty.isoMk _ (Pi.isoMk fun j => (hg j).some)⟩⟩⟩

/-- The space of a special diagram is a symmetric monoidal 2-fold Segal space. -/
theorem IsSpecialDiagram.isSymmetricMonoidalSegal (hQ : IsSpecialDiagram Q) :
    IsSymmetricMonoidalSegal (nerveGamma Q) := by
  refine ⟨fun m => isNFoldSegal_nerveGamma m (hQ.isStringColumn m), fun m => ?_⟩
  let C := fun _ : Fin m => column Q (1 : ℕ)
  have hC : IsStringColumn (piColumn C) := isStringColumn_piColumn fun _ => hQ.isStringColumn _
  have hd : ∀ x y : (piColumn C).obj (op ⦋0⦌), (x ⟶ y) → x = y := fun x y f =>
    funext fun j => hQ.eq_of_hom _ _ _ (f j)
  have := hC.isThin
  have := (hQ.isStringColumn m).isThin
  have hK := kanComplex_pi_obj (fun j => columnNerve.obj (C j)) fun j =>
    kanComplex_columnNerve (C j)
  have e : (Pi.lift fun β : Fin m => (nerveGamma Q).map (SegalGamma.segalMorphism m β)) =
      columnNerve.map (columnSegal Q m) ≫ Pi.lift fun j => columnNerve.map (piEval (C := C) j) :=
    Pi.hom_ext _ _ fun j => (Pi.lift_π _ j).trans ((Category.assoc _ _ _).trans
      (congrArg (columnNerve.map (columnSegal Q m) ≫ ·)
        (Pi.lift_π (fun j => columnNerve.map (piEval (C := C) j)) j))).symm
  rw [e]
  refine IsDwyerKanEquivalence.comp_of_isNFoldSegal ⟨fun y => ?_, fun x y => ?_⟩
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kanComplex_columnNerve _) hK
      isWeakEquivalence_columnNerve_piEval) ((isNFoldSegal_iff_of_levelwise _
        (kanComplex_columnNerve _) hK isWeakEquivalence_columnNerve_piEval).1
          (isNFoldSegal_columnNerve hC))
  · obtain ⟨y, rfl⟩ := chainVertex_surjective (A := (piColumn C).obj (op ⦋0⦌)) y
    obtain ⟨x, hx⟩ := hQ.exists_point m y
    choose f hf using hx
    exact ⟨point _ x, (objMap_point (columnSegal Q m) (x := x) rfl).symm ▸
      isEquivalentObj_point_of_isInvertibleString hC hd ⟨fun j => (f j).obj, Fin.forall_fin_two.2
        ⟨funext fun j => (f j).property 0, funext fun j => (f j).property 1⟩⟩
          (isInvertibleString_piColumn hf)⟩
  · obtain ⟨x, rfl⟩ := chainVertex_surjective (A := (column Q m).obj (op ⦋0⦌)) x
    obtain ⟨y, rfl⟩ := chainVertex_surjective (A := (column Q m).obj (op ⦋0⦌)) y
    have := hQ.isEquivalence_stringsLift m x y
    exact isDwyerKanEquivalence_homSpaceMap_columnNerve (columnSegal Q m) rfl rfl
      (hQ.eq_of_hom m) hd

end FurtherProofs.CatC
