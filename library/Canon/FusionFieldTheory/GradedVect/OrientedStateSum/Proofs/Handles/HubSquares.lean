/-
Edges of a hub of vector spaces from the components of their cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutEdgeReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SquarePaths
import Canon.Lemmas.HigherCat.ClosedCells

/-!
# Edges of a hub from their cells

Let the 1-morphisms of vector spaces go to the relative arrows of a map of spaces by weak
equivalences over a map of the spaces of cells.  The arrows at the units of a target in a model
of its resolution are so.  Over an algebraically closed field an edge of the hub whose cell has
the component of the image of the square of `s` then lies at the place of the arrow of `s`.

## Main results

* `FusionFieldTheory.Handles.homSpaceToRelHom_relHomMap_fst`: the hubs of circles keep the cells.
* `FusionFieldTheory.Handles.π₀_mk_edge_eq_edgePlace`: **an edge from the component of its cell.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat
open TensorCat.FinTensorCat (vect)
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Handles

/-- The arrows at two points, in the relative arrows of a map and moved along a square, keep their
cells. -/
theorem homSpaceToRelHom_relHomMap_fst {U X U' X' : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)
    {u' : U' ⟶ X'} (e e' : U.Obj) (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    (homSpaceToRelHom u e e' ≫ relHomMap a b h) ≫ hoPullbackFunctor.fst _ _ =
      homSpaceArrow X (objMap u e) (objMap u e') ≫ (curryMap b).app (op ⦋1⦌) :=
  (Category.assoc _ _ _).trans ((whisker_eq _ (hoPullbackFunctor.map_fst _ _ _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans
      (eq_whisker ((hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)) _)))

variable {k : Type} [Field k] [IsAlgClosed k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {U X : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ relHom u)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) (η : A.obj (1 : ℕ) ⟶ X)
  (hη : ∀ K, IsWeakEquivalence (η.app K))
  (hcell : Φ ≫ hoPullbackFunctor.fst _ _ =
    homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ≫
      (curryMap η).app (op ⦋1⦌))

include hΦ hη hcell in
/-- **An edge whose cell has the component of the square of `s` is at the place of the arrow
of `s`.** -/
theorem π₀_mk_edge_eq_edgePlace {M N : FinBimodCat k (vect k) (vect k)} (s : M ⟶ N)
    (w : ((((relHom u).cells 1).obj (op ⦋1⦌)).obj (op ⦋0⦌)) _⦋0⦌)
    (h : SSet.π₀.mk (((hoPullbackFunctor.fst _ _ : relHom u ⟶ X.curry _⦋1⦌).app
        (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) w) =
      SSet.π₀.mk (((X.curry _⦋1⦌).map ((cellPlaceIso (n := 0) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor 1).map
          ((𝟙 ⦋1⦌, toZero ((onePlace 0).obj ⦋0⦌)) :
            (⦋1⦌, (onePlace 0).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌)
        ((((curryMap η).app (op ⦋1⦌)).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
          (op ⦋0⦌) (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two s))))) :
    ∃ z : ((relHom u).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌,
      SSet.π₀.mk w = edgePlace z ∧ SSet.π₀.mk z = arrowComponent P Φ s := by
  let K₀ := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
  let p := ((cellPlaceIso (n := 0) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor 1).map
    ((𝟙 ⦋1⦌, toZero ((onePlace 0).obj ⦋0⦌)) :
      (⦋1⦌, (onePlace 0).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex 1))).op
  let Y := oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))
  let a := homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))
  let e₀ : (Y.obj K₀) _⦋0⦌ :=
    ((homSpaceArrow Y (P.one M) (P.one N)).app (op (zeroIndex 1))).app (op ⦋0⦌) (P.two s)
  refine ⟨(Φ.app K₀).app (op ⦋0⦌) e₀, ?_, rfl⟩
  refine (π₀_mk_eq_of_π₀_mk_square P Φ hΦ _ (((curryMap η).app (op ⦋1⦌)).app _) (hη _)
    (NatTrans.congr_app hcell _) w ((Y.map p).app (op ⦋0⦌) e₀) (h.trans ?_)).trans ?_
  · refine congrArg SSet.π₀.mk ?_
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      ((a ≫ (curryMap η).app (op ⦋1⦌)).naturality p) (op ⦋0⦌)) e₀)).symm
  · exact congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.naturality p) (op ⦋0⦌)) e₀)

end FusionFieldTheory.Handles
