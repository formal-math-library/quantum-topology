import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.JoinTranspose
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Levels
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PinnedValue
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairTransfer

/-!
# Theories of curves with given boxes

Shifted cells with first column exactly the unit and outer faces exactly one family of rows are, by
constant paths, cells of the décalage of the functor of the model. Read at the joins, they are
theories of curves in the undercategory whose values on each rectangle are those cells and whose
projection to the base is one theory, whatever the parameter.

## Main definitions

* `FusionFieldTheory.CircleValue.rowsAt`: the rows, as cells of the first row.
* `FusionFieldTheory.CircleValue.strictCells`: the cells of the décalage.
* `FusionFieldTheory.CircleValue.strictTheories`: the theories of curves.

## Main results

* `FusionFieldTheory.CircleValue.strictTheories_proj`: **one theory in the base.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Extension (toModel)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels rowLevels shiftTail shiftHead
  rowCollapse cellsAt cellsMap decalage decalageLeg decalageProj decalageProjDiagram unitLeg
  unitColumn constantColumns rowCells joinIndex joinRight joinTranspose lifts)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The cells of the model as those of its functor, at moved indices. -/
abbrev cellsOfModel (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) :
    onLevels K ⋙ model C ⟶ cellsAt (modelCells C) K :=
  Functor.whiskerLeft (onLevels K) (Functor.currying.counitIso.app (model C)).inv

variable {C}

/-- The cells of the model map to those of its functor naturally in the moved indices. -/
theorem cellsOfModel_cellsMap
    {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)} (τ : K ⟶ K') :
    cellsOfModel C K' ≫ cellsMap (modelCells C) τ =
      Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op τ)) (model C) ≫
        cellsOfModel C K :=
  NatTrans.ext (funext fun _ ↦
    ((Functor.currying.counitIso.app (model C)).inv.naturality _).symm)

/-- The unit in the first columns of the model, in those of its functor. -/
theorem unitVertices_cellsOfModel (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    unitVertices C p ≫ cellsOfModel C colLevels =
      (Functor.const (Index 2)).map (SSet.const (modelUnit p) : 𝟙_ SSet.{0} ⟶ _) ≫
        unitColumn (modelCells C) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change (SSet.const p ≫ (unitColumn C).app d ≫
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app ((onLevels colLevels).obj d)) ≫
      𝟙 _ = _
  rw [Category.comp_id, ← uncurry_map_toModel_app]
  refine (congrArg (SSet.const p ≫ ·)
    ((Functor.uncurry.map (toModel C)).naturality _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  rw [SSet.const_comp]
  rfl

/-- The first row of an index has the same index in one direction. -/
def rowForget : forgetLast ⟶ onLevels rowLevels ⋙ forgetLast where
  app d := (𝟙 d.1, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 (d.2.unop 0))
  naturality _ _ u := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ match i with
      | 0 => (Category.id_comp (u.2.unop 0)).trans (Category.comp_id (u.2.unop 0)).symm))

/-- The rows of strict values over the rectangles, as cells of the first rows. -/
def rowsAt (φ : forgetLast ⋙ curves ⟶ model C) :
    joinCurves ⟶ cellsAt (modelCells C) rowLevels :=
  Functor.whiskerRight (joinRight ≫ rowForget) curves ≫ Functor.whiskerLeft (onLevels rowLevels) φ ≫
    cellsOfModel C rowLevels

/-- Degenerate in the second direction the rows are the rows of strict values. -/
theorem rowsAt_rowCollapse (φ : forgetLast ⋙ curves ⟶ model C) :
    rowsAt φ ≫ cellsMap (modelCells C) rowCollapse = rowTrack φ ≫ cellsOfModel C (𝟭 _) := by
  have h : Functor.whiskerRight rowForget curves ≫ Functor.whiskerLeft (onLevels rowLevels) φ ≫
      Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op rowCollapse)) (model C) =
        φ := by
    refine NatTrans.ext (funext fun d ↦ ?_)
    refine (congrArg (_ ≫ ·) (φ.naturality _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ?_).trans (Category.id_comp _)))
    refine (curves.map_comp _ _).symm.trans ((congrArg curves.map ?_).trans (curves.map_id _))
    exact Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i; rfl))
  rw [rowsAt, Functor.whiskerRight_comp, Category.assoc, Category.assoc, Category.assoc,
    cellsOfModel_cellsMap, rowTrack, Category.assoc]
  refine congrArg (Functor.whiskerRight joinRight curves ≫ ·) ?_
  refine NatTrans.ext (funext fun d ↦ ?_)
  conv_rhs => rw [← h]
  simp only [NatTrans.comp_app, Category.assoc]

variable {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {K : SSet.{0}}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ)

include hh ht in
/-- The cells lie over the rows and the unit. -/
theorem strictCells_spec :
    (W ≫ cellsOfModel C shiftLevels) ≫ decalageLeg (modelCells C) =
      lift (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ)
          (pointFrom _ ≫ (Functor.const (Index 2)).map (SSet.const (modelUnit p))) ≫
        unitLeg (modelCells C) := by
  have e : decalageLeg (modelCells C) = lift (cellsMap _ shiftTail) (cellsMap _ shiftHead) := rfl
  have e' : unitLeg (modelCells C) =
      (cellsMap _ rowCollapse ⊗ₘ unitColumn (modelCells C)) := rfl
  rw [e, e', comp_lift, lift_map, Category.assoc, Category.assoc, cellsOfModel_cellsMap,
    cellsOfModel_cellsMap, Category.assoc, Category.assoc, rowsAt_rowCollapse,
    ← unitVertices_cellsOfModel]
  refine congrArg₂ lift ?_ ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ht)).trans (Category.assoc _ _ _)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hh)).trans (Category.assoc _ _ _)

/-- **The cells of the décalage**, by constant paths. -/
def strictCells : joinCurves ⋙ tensorRight K ⟶ Functor.uncurry.obj (decalage (modelCells C)) :=
  hoPullbackFunctor.lift (strictCells_spec W hh ht) ≫
    (Functor.currying.counitIso.app (hoPullbackFunctor _ _)).inv

/-- Their projection is the rows, whatever the parameter. -/
theorem strictCells_decalageProj :
    strictCells W hh ht ≫ Functor.uncurry.map (decalageProj (modelCells C)) =
      Canon.mapSpace.proj joinCurves K ≫ rowsAt φ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change (_ ≫ 𝟙 _) ≫ (hoPullback.snd _ _ ≫ fst _ _) ≫ 𝟙 _ = _
  refine (congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.comp_id _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _)
    (hoPullback.lift_snd (NatTrans.congr_app (strictCells_spec W hh ht) d))).trans ?_)
  exact lift_fst _ _

section Families

variable {K : SSet.{0}} {G G' : Local.Index 1 ⥤ SSet.{0}}

/-- A natural map out of the curves with parameters, as a family of theories. -/
def familyOfHom (ψ : curves ⋙ tensorRight K ⟶ G) : K ⟶ coherentNat curves G :=
  Canon.mapSpace.homEquiv.symm (ψ ≫ Canon.InjectiveReplacement.unit _) ≫
    (Bridge.coherentNatIso _ _).inv

/-- A natural map out of the curves, as a theory. -/
def theoryOfHom (ψ : curves ⟶ G) : (coherentNat curves G) _⦋0⦌ :=
  (Bridge.coherentNatIso _ _).inv.app (op ⦋0⦌)
    (Canon.mapSpace.ofHom (ψ ≫ Canon.InjectiveReplacement.unit _))

/-- Its strict value is the map itself. -/
theorem strictHom_familyOfHom (ψ : curves ⋙ tensorRight K ⟶ G) :
    strictHom (familyTheory (familyOfHom ψ)) = ψ ≫ Canon.InjectiveReplacement.unit _ := by
  rw [strictHom_familyTheory, familyOfHom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Equiv.apply_symm_apply]

/-- Families of natural maps are natural in the target. -/
theorem familyOfHom_postcomp (ψ : curves ⋙ tensorRight K ⟶ G) (β : G ⟶ G') :
    familyOfHom ψ ≫ coherentNat.postcomp curves β = familyOfHom (ψ ≫ β) := by
  rw [familyOfHom, familyOfHom, ← cancel_mono (Bridge.coherentNatIso _ _).hom, Category.assoc,
    Category.assoc, Bridge.postcomp_coherentNatIso, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  refine Canon.mapSpace.homEquiv.injective
    ((congrArg (· ≫ Canon.InjectiveReplacement.map β) (Equiv.apply_symm_apply
      Canon.mapSpace.homEquiv (ψ ≫ Canon.InjectiveReplacement.unit G))).trans ?_)
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, Canon.InjectiveReplacement.unit_map]

/-- A family pulled back along the projection is constant. -/
theorem familyOfHom_proj (ψ : curves ⟶ G) :
    familyOfHom (Canon.mapSpace.proj curves K ≫ ψ) = SSet.const (theoryOfHom ψ) := by
  rw [familyOfHom, theoryOfHom, ← SSet.const_comp]
  refine congrArg (· ≫ _) (Canon.mapSpace.homEquiv.injective
    ((Equiv.apply_symm_apply _ _).trans ?_))
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  rfl

end Families

/-- **The theories of curves of the cells.** -/
def strictTheories : K ⟶ coherentNat curves
    (Functor.uncurry.obj (Codiagonal.obj (decalage (modelCells C)))) :=
  familyOfHom (joinTranspose (F := curves ⋙ tensorRight K)
    (strictCells W hh ht ≫ Canon.InjectiveReplacement.unit _) ≫ toTotal _)

/-- The one theory in the base of the cells. -/
def rowsBase (φ : forgetLast ⋙ curves ⟶ model C) : (baseTheories (modelCells C)) _⦋0⦌ :=
  theoryOfHom (joinTranspose (F := curves) (rowsAt φ ≫ Canon.InjectiveReplacement.unit
    (Functor.uncurry.obj (constantColumns (rowCells (modelCells C))))) ≫ toTotal _)

/-- The strict map of the cells lies over the one of the rows. -/
theorem joinTranspose_strictCells_proj :
    (joinTranspose (F := curves ⋙ tensorRight K)
        (strictCells W hh ht ≫ Canon.InjectiveReplacement.unit _) ≫ toTotal _) ≫
      Functor.uncurry.map (Codiagonal.proj (modelCells C)) =
    Canon.mapSpace.proj curves K ≫ joinTranspose (F := curves)
      (rowsAt φ ≫ Canon.InjectiveReplacement.unit
        (Functor.uncurry.obj (constantColumns (rowCells (modelCells C))))) ≫ toTotal _ := by
  have hn : toTotal (decalage (modelCells C)) ≫
      Functor.uncurry.map (Codiagonal.proj (modelCells C)) =
        Codiagonal.diagramMap (decalageProj (modelCells C)) ≫ toTotal _ :=
    (Functor.currying.counitIso.inv.naturality _).symm
  rw [Category.assoc, hn, ← Category.assoc, ← Category.assoc,
    Codiagonal.joinTranspose_diagramMap, Codiagonal.comp_joinTranspose]
  refine congrArg (fun Φ ↦ joinTranspose Φ ≫ toTotal _) ?_
  rw [Category.assoc, Canon.InjectiveReplacement.unit_map, ← Category.assoc,
    strictCells_decalageProj]
  rfl

/-- **They lie over one theory in the base.** -/
theorem strictTheories_proj :
    strictTheories W hh ht ≫ projTheories (modelCells C) = SSet.const (rowsBase φ) := by
  rw [strictTheories, projTheories, familyOfHom_postcomp, joinTranspose_strictCells_proj,
    familyOfHom_proj]
  rfl

end FusionFieldTheory.CircleValue
