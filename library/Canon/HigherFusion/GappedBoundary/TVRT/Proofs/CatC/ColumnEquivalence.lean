import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringClasses

/-!
# Equivalences of spaces of simplicial categories

A map of simplicial categories with discrete categories of points that is an equivalence on the
categories of edges with given ends is a Dwyer–Kan equivalence on the spaces of arrows.

## Main results

* `FurtherProofs.CatC.isDwyerKanEquivalence_chainNerve_map`
* `FurtherProofs.CatC.isDwyerKanEquivalence_homSpaceMap_columnNerve`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
open BraidedDualizability.BrTensModel.Universe (kanComplex_coreNerve)

universe w

namespace FurtherProofs.CatC

/-- An equivalence of categories gives a Dwyer–Kan equivalence of nerves. -/
theorem isDwyerKanEquivalence_chainNerve_map {A B : Cat.{w, w}} (F : A ⟶ B)
    [F.toFunctor.IsEquivalence] : IsDwyerKanEquivalence (chainNerve.map F) := by
  refine isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun K => kanComplex_coreNerve _)
    (fun K => kanComplex_coreNerve _) fun K => ?_
  have : (F.toFunctor.mapComposableArrows (K.unop 0).len).core.IsEquivalence :=
    (F.toFunctor.asEquivalence.congrRight
      (E := Fin ((K.unop 0).len + 1))).core.isEquivalence_functor
  exact isWeakEquivalence_nerveMap_of_isEquivalence
    (F.toFunctor.mapComposableArrows (K.unop 0).len).core

variable {C C' : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}} [Quiver.IsThin (C.obj (op ⦋0⦌))]
  [Quiver.IsThin (C'.obj (op ⦋0⦌))] (φ : C ⟶ C') {x y : C.obj (op ⦋0⦌)} {x' y' : C'.obj (op ⦋0⦌)}
  (hx : (φ.app (op ⦋0⦌)).toFunctor.obj x = x') (hy : (φ.app (op ⦋0⦌)).toFunctor.obj y = y')

/-- Edges with given ends are natural in the simplicial category. -/
theorem edgesMap_homSpaceMapOfEq :
    edgesMap x y ≫ homSpaceMapOfEq (columnNerve.map φ) (objMap_point φ hx) (objMap_point φ hy) =
      chainNerve.map (stringsLift φ (forall_fin_two_eq hx hy)).toCatHom ≫ edgesMap x' y' :=
  lift_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (stringsSpace_map φ (forall_fin_two_eq hx hy))
    (toPoint_ext _ _)

/-- Equivalences of the categories of edges with given ends give Dwyer–Kan equivalences of the
spaces of arrows. -/
theorem isDwyerKanEquivalence_homSpaceMap_columnNerve
    (hC : ∀ x y : C.obj (op ⦋0⦌), (x ⟶ y) → x = y) (hC' : ∀ x y : C'.obj (op ⦋0⦌), (x ⟶ y) → x = y)
    [(stringsLift φ (forall_fin_two_eq hx hy)).IsEquivalence] :
    IsDwyerKanEquivalence (homSpaceMap (columnNerve.map φ) (point C x) (point C y)) := by
  have key : ∀ {a b : (columnNerve.obj C').Obj} (ha : objMap (columnNerve.map φ) (point C x) = a)
      (hb : objMap (columnNerve.map φ) (point C y) = b),
      IsDwyerKanEquivalence (homSpaceMapOfEq (columnNerve.map φ) ha hb) →
        IsDwyerKanEquivalence (homSpaceMap (columnNerve.map φ) (point C x) (point C y)) := by
    rintro _ _ rfl rfl
    exact id
  have := isIso_edgesMap hC x y
  have := isIso_edgesMap hC' x' y'
  have : (stringsLift φ (forall_fin_two_eq hx hy)).toCatHom.toFunctor.IsEquivalence :=
    inferInstanceAs (stringsLift φ (forall_fin_two_eq hx hy)).IsEquivalence
  refine key (objMap_point φ hx) (objMap_point φ hy) (IsDwyerKanEquivalence.of_isIso_comp
    (edgesMap x y) ?_)
  rw [edgesMap_homSpaceMapOfEq φ hx hy]
  exact (isDwyerKanEquivalence_chainNerve_map _).comp_isIso _

end FurtherProofs.CatC
