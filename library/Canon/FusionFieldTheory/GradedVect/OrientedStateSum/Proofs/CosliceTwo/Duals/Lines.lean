import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Levels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Object
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.VerticalArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Realisation

/-!
# Lines of the cells of a family, and the two pins of the levels

For a simplicial family of functors to bisimplicial spaces, a line is the bisimplicial space of
one label which runs through the family and through one of the two directions. The strict line
maps to the total spaces of the family by the vertical line of each member. The levels of the
two-level lax coslice map to the undercategories over grids and to the bases over strict grids,
the two factors of the pins.

## Main definitions

* `FusionFieldTheory.CosliceTwo.lineCells`, `lineMap`: the lines and their maps.
* `FusionFieldTheory.CosliceTwo.strictTotal`: the strict line in the total spaces.
* `FusionFieldTheory.CosliceTwo.underLevels`, `baseLevels`, `toUnder`, `toBase`: the two factors.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index model)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- The lines of the cells of a family at a label: the first index runs through the family, the
second through one direction. -/
def lineCells (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : SegalGamma)
    (i : Fin 2) : SimplicialObject (SimplicialObject SSet.{0}) :=
  T ⋙ (evaluation _ _).obj r ⋙
    (Functor.whiskeringLeft _ _ _).obj (sliceFunctor i (zeroIndex 2)).op

/-- A map of families on lines. -/
def lineMap (α : T ⟶ T') (r : SegalGamma) (i : Fin 2) : lineCells T r i ⟶ lineCells T' r i :=
  Functor.whiskerRight α ((evaluation _ _).obj r ⋙
    (Functor.whiskeringLeft _ _ _).obj (sliceFunctor i (zeroIndex 2)).op)

/-- The vertical line as a line of the indices. -/
def verSlice : Codiagonal.verIndex ⟶ sliceFunctor (1 : Fin 2) (zeroIndex 2) where
  app m := Codiagonal.entriesHom (k := Codiagonal.verIndex.obj m)
    (k' := (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj m) (𝟙 _) (𝟙 _)
  naturality _ _ _ := Codiagonal.entries_ext rfl rfl

/-- The vertical line of a target in its total simplicial space. -/
def strictLine (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    (C.obj (r : SegalGamma)).slice 1 (zeroIndex 2) ⟶ Codiagonal.total C r :=
  Functor.whiskerRight (NatTrans.op verSlice) (C.obj (r : SegalGamma)) ≫
    Functor.whiskerLeft Codiagonal.verIndex.op (Codiagonal.toLevels C r) ≫
      Codiagonal.verticalTotal C r

/-- The strict line in the total spaces is natural in the target. -/
theorem strictLine_naturality {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D)
    (r : ℕ) (m : SimplexCategory) :
    (α.app (r : SegalGamma)).app (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj m)) ≫
        (strictLine D r).app (op m) =
      (strictLine C r).app (op m) ≫ (Codiagonal.diagramMap α).app
        ((r : SegalGamma), op (Codiagonal.lineFunctor.obj m)) := by
  let d : Index 2 := Index.mk r (Codiagonal.pairIndex ⦋0⦌ m)
  let u := (NatTrans.op verSlice).app (op m)
  have h₁ : (α.app (r : SegalGamma)).app _ ≫ (D.obj (r : SegalGamma)).map u =
      (C.obj (r : SegalGamma)).map u ≫ (α.app (r : SegalGamma)).app _ :=
    ((α.app (r : SegalGamma)).naturality u).symm
  have h₂ : (α.app (r : SegalGamma)).app (Codiagonal.verIndex.op.obj (op m)) ≫
      (Codiagonal.toLevels D r).app (Codiagonal.verIndex.op.obj (op m)) =
      (Codiagonal.toLevels C r).app (Codiagonal.verIndex.op.obj (op m)) ≫
        (Codiagonal.modelMap α).app d :=
    (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α)) d).symm
  have h₃ : (Codiagonal.modelMap α).app d ≫ (CobordismLow.Local.evalModel D d).inv =
      (CobordismLow.Local.evalModel C d).inv ≫
        Canon.mapSpace.postcomp (CobordismLow.Local.corep d) (Codiagonal.modelMap α) :=
    (Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Canon.mapSpace.postcomp_evalCorep d (Codiagonal.modelMap α))).trans
        (Iso.inv_hom_id_assoc _ _))).symm)
  have h₄ : Canon.mapSpace.postcomp (CobordismLow.Local.corep d) (Codiagonal.modelMap α) ≫
      Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model D) =
      Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model C) ≫
        (Codiagonal.diagramMap α).app ((r : SegalGamma), op (Codiagonal.lineFunctor.obj m)) := by
    ext l x
    rfl
  change (α.app (r : SegalGamma)).app _ ≫ (D.obj (r : SegalGamma)).map u ≫
      (Codiagonal.toLevels D r).app _ ≫ (CobordismLow.Local.evalModel D d).inv ≫
        Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model D) =
    ((C.obj (r : SegalGamma)).map u ≫ (Codiagonal.toLevels C r).app _ ≫
      (CobordismLow.Local.evalModel C d).inv ≫
        Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model C)) ≫ _
  have h₃₄ : (Codiagonal.modelMap α).app d ≫ (CobordismLow.Local.evalModel D d).inv ≫
      Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model D) =
      (CobordismLow.Local.evalModel C d).inv ≫
        Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model C) ≫
          (Codiagonal.diagramMap α).app ((r : SegalGamma), op (Codiagonal.lineFunctor.obj m)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₄)))
  have h₂₃ : (α.app (r : SegalGamma)).app (Codiagonal.verIndex.op.obj (op m)) ≫
      (Codiagonal.toLevels D r).app (Codiagonal.verIndex.op.obj (op m)) ≫
        (CobordismLow.Local.evalModel D d).inv ≫
          Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model D) =
      (Codiagonal.toLevels C r).app (Codiagonal.verIndex.op.obj (op m)) ≫
        (CobordismLow.Local.evalModel C d).inv ≫
          Canon.mapSpace.precomp (Codiagonal.verticalShape r m) (model C) ≫
            (Codiagonal.diagramMap α).app ((r : SegalGamma), op (Codiagonal.lineFunctor.obj m)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃₄)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg ((C.obj (r : SegalGamma)).map u ≫ ·) h₂₃).trans ?_)))
  exact Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

/-- **The strict line in the total spaces of a family.** -/
def strictTotal (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : ℕ) :
    lineCells T (r : SegalGamma) 1 ⟶ ((familyObj T).obj (r : SegalGamma)).cells 1 where
  app n :=
    { app := fun m => (strictLine (T.obj n) r).app m
      naturality := fun m m' u => by
        refine ((strictLine (T.obj n) r).naturality u).trans
          (congrArg ((strictLine (T.obj n) r).app m ≫ ·) ?_)
        refine Eq.trans ?_ (congrArg (· ≫ ((T ⋙ diagramFunctor).obj n).map
          (Codiagonal.lineMap r u.unop)) (NatTrans.congr_app ((T ⋙ diagramFunctor).map_id n)
            (Codiagonal.lineIndex r m.unop)).symm)
        exact (Category.id_comp _).symm }
  naturality n n' u := by
    refine NatTrans.ext (funext fun m => ?_)
    refine (strictLine_naturality (T.map u) r m.unop).trans
      (congrArg ((strictLine (T.obj n) r).app m ≫ ·) ?_)
    refine Eq.trans ?_ (congrArg (((T ⋙ diagramFunctor).map u).app
      (Codiagonal.lineIndex r m.unop) ≫ ·)
        (((T ⋙ diagramFunctor).obj n').map_id (Codiagonal.lineIndex r m.unop))).symm
    exact (Category.comp_id _).symm

variable (Z : Canon.GammaSpace.{0} 3)

/-- The undercategories over grids, as a family. -/
def underLevels : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  (byLength.obj (gridUnder Z)).flip

/-- The bases over the strict grids, as a family. -/
def baseLevels : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  (byLength.obj (Codiagonal.colLevels.op ⋙ gridBase Z)).flip

/-- The first factor of the base pin, then of the object pin. -/
def toUnder : levels Z ⟶ underLevels Z :=
  (flipFunctor _ _ _).map
    (Functor.whiskerLeft (basePinned Z) (restrictObjectsι 2) ≫ (Functor.rightUnitor _).hom ≫
      Functor.curry.map (Functor.curry.map (hoPullbackFunctor.fst _ _)) ≫
        Functor.curry.map (Functor.currying.unitIso.inv.app
          (Functor.uncurry.obj (byLength.obj (gridUnder Z)))) ≫
          Functor.currying.unitIso.inv.app (byLength.obj (gridUnder Z)))

/-- The second factor of the base pin: the strict base. -/
def toBase : levels Z ⟶ baseLevels Z :=
  (flipFunctor _ _ _).map
    (Functor.whiskerLeft (basePinned Z) (restrictObjectsι 2) ≫ (Functor.rightUnitor _).hom ≫
      Functor.curry.map (Functor.curry.map (hoPullbackFunctor.snd _ _)) ≫
        Functor.curry.map (Functor.currying.unitIso.inv.app
          (Functor.uncurry.obj (byLength.obj (Codiagonal.colLevels.op ⋙ gridBase Z)))) ≫
          Functor.currying.unitIso.inv.app (byLength.obj (Codiagonal.colLevels.op ⋙ gridBase Z)))

end FusionFieldTheory.CosliceTwo
