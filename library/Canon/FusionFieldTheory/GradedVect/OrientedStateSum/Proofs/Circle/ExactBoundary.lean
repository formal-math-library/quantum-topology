/-
The universal boundaries at lifts with exact boxes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.UniversalBoundary
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactBase

/-!
# Universal boundaries at exact lifts

Shifted cells in the model with first column at the unit and outer faces one family of rows,
pushed along a map out of the model, are cells of the décalage with constant paths over rows.
So the boundaries of their theories under universal boundaries are the pushed cells themselves,
up to homotopies over rows which
stand still.

## Main results

* `FusionFieldTheory.CircleValue.exactRawLifts`: the theories of exact lifts before the replacement,
  `exactRawLifts_proj` over the pushed rows.
* `FusionFieldTheory.CircleValue.exists_exactBoundary`: **boundaries exact on exact lifts.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels rowLevels decalage decalageMap decalageLeg
  unitLeg cellsAt cellsOf unitOf pairOf pointIndex joinIndex joinRight joinTranspose joinRestrict
  rowCells baseFunctor baseUnit proj)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Theories of natural maps determine them. -/
theorem theoryOfHom_injective {G : Local.Index 1 ⥤ SSet.{0}} {ψ ψ' : curves ⟶ G}
    (h : theoryOfHom ψ = theoryOfHom ψ') : ψ = ψ' := by
  have := Canon.InjectiveReplacement.mono_unit G
  have h' := congrArg strictHom h
  rw [strictHom_theoryOfHom, strictHom_theoryOfHom] at h'
  exact (cancel_mono _).1 h'

/-- The maps of the cells of the model to the pushed cells. -/
theorem cellsOfModel_pushModel (ρ : model C ⟶ Functor.uncurry.obj B)
    (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) :
    cellsOfModel C K ≫ cellsOf (pushModel ρ) K = Functor.whiskerLeft (onLevels K) ρ :=
  NatTrans.ext (funext fun _ ↦ (Category.id_comp _).trans (pushModel_app ρ _ _))

variable (ρ : model C ⟶ Functor.uncurry.obj B)
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K : SSet.{0}}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ)

variable (p) in
/-- The point over no labels, pushed. -/
abbrev pushedUnit : ((B.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌ :=
  (ρ.app (((0 : ℕ) : SegalGamma), op pointIndex)).app (op ⦋0⦌) (modelUnit p)

omit hh ht W in
/-- The rows and the unit, pushed. -/
theorem rowsUnit_pushed (φ : forgetLast ⋙ curves ⟶ model C) :
    lift (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ)
        (pointFrom _ ≫ (Functor.const (Index 2)).map (SSet.const (modelUnit p))) ≫
      pairOf (cellsOf (pushModel ρ) rowLevels) (unitOf (pushModel ρ)) =
      lift (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ ≫ cellsOf (pushModel ρ) rowLevels)
        (pointFrom _ ≫ (Functor.const (Index 2)).map (SSet.const (pushedUnit ρ p))) := by
  rw [pairOf, lift_map, Category.assoc, Category.assoc, unitOf, ← Functor.map_comp,
    SSet.const_comp]
  refine congrArg (fun t ↦ lift _ (pointFrom _ ≫ (Functor.const _).map (SSet.const t))) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (pushModel_app ρ _ _) (op ⦋0⦌)) _

include hh ht in
/-- The pushed cells lie over the pushed rows and the pushed point. -/
theorem pushedCells_spec :
    (W ≫ Functor.whiskerLeft (onLevels shiftLevels) ρ) ≫ decalageLeg B =
      lift (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ ≫ cellsOf (pushModel ρ) rowLevels)
          (pointFrom _ ≫ (Functor.const (Index 2)).map (SSet.const (pushedUnit ρ p))) ≫
        unitLeg B := by
  rw [← cellsOfModel_pushModel ρ shiftLevels, Category.assoc, Category.assoc,
    ← Codiagonal.decalageLeg_cellsOf, ← Category.assoc (cellsOfModel C shiftLevels),
    ← Category.assoc W, ← Category.assoc W, strictCells_spec W hh ht, Category.assoc,
    Codiagonal.unitLeg_cellsOf, ← Category.assoc, rowsUnit_pushed]

/-- Pushed, the cells with constant paths are those of the pushed cells. -/
theorem strictCells_pushed :
    strictCells W hh ht ≫ Functor.uncurry.map (decalageMap (pushModel ρ)) =
      constantPathCells (pushedCells_spec ρ W hh ht) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change (hoPullback.lift (NatTrans.congr_app (strictCells_spec W hh ht) d) ≫ 𝟙 _) ≫
    hoPullback.map _ _ _
      (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf (pushModel ρ)) d)
      (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf (pushModel ρ)) d) =
    hoPullback.lift (NatTrans.congr_app (pushedCells_spec ρ W hh ht) d) ≫ 𝟙 _
  refine (congrArg (· ≫ _) (Category.comp_id _)).trans
    ((hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans ?_ (Category.comp_id _).symm))
  refine hoPullback.lift_congr _ ?_ ?_
  · exact (Category.assoc _ _ _).trans
      (congrArg (W.app d ≫ ·) (NatTrans.congr_app (cellsOfModel_pushModel ρ shiftLevels) d))
  · exact NatTrans.congr_app (rowsUnit_pushed ρ φ) d

/-- The theory of the pushed rows is their image under the unit of the base. -/
theorem joinTranspose_rowsAt_pushed :
    (joinTranspose (F := curves) (rowsAt φ ≫ Canon.InjectiveReplacement.unit _) ≫ toTotal _) ≫
        Functor.uncurry.map (baseFunctor.map (pushModel ρ)) =
      rowsOf (φ ≫ ρ) ≫ Functor.uncurry.map (baseUnit (rowCells B)) :=
  theoryOfHom_injective ((theoryOfHom_postcomp _ _).symm.trans (exactBase_eq ρ φ))

/-- The theories of the exact lifts, before the replacement. -/
def exactRawLifts : curves ⋙ tensorRight K ⟶
    Functor.uncurry.obj (Codiagonal.obj (decalage B)) :=
  (joinTranspose (F := curves ⋙ tensorRight K)
      (strictCells W hh ht ≫ Canon.InjectiveReplacement.unit _) ≫ toTotal _) ≫
    Functor.uncurry.map (Codiagonal.map (decalageMap (pushModel ρ)))

/-- The theory of the exact lifts is that of the raw ones. -/
theorem strictHom_exactLifts :
    strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _)) =
      exactRawLifts ρ W hh ht ≫ Canon.InjectiveReplacement.unit _ := by
  rw [exactLifts_ι, strictTheories, pushUnder, familyOfHom_postcomp, strictHom_familyOfHom]
  rfl

/-- The raw lifts lie over the pushed rows in the base. -/
theorem exactRawLifts_proj :
    exactRawLifts ρ W hh ht ≫ Functor.uncurry.map (proj B) =
      (Canon.mapSpace.proj curves K ≫ rowsOf (φ ≫ ρ)) ≫
        Functor.uncurry.map (baseUnit (rowCells B)) := by
  have hn : Functor.uncurry.map (Codiagonal.map (decalageMap (pushModel ρ))) ≫
      Functor.uncurry.map (proj B) =
      Functor.uncurry.map (proj (modelCells C)) ≫
        Functor.uncurry.map (baseFunctor.map (pushModel ρ)) :=
    (Functor.uncurry.map_comp _ _).symm.trans
      ((congrArg Functor.uncurry.map (Codiagonal.projNat.naturality (pushModel ρ))).trans
        (Functor.uncurry.map_comp _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (joinTranspose_strictCells_proj W hh ht)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (joinTranspose_rowsAt_pushed ρ)).trans
          (Category.assoc _ _ _).symm)))))

/-- **Boundaries exact on exact lifts.** A target has rows and shifted cells on the replacement of
its undercategory, with first column at the pushed unit and outer faces exactly these rows, at
every element in the component of shifted cells of its restrictions to the rectangles, which on
the theories of lifts with exact boxes are the pushed boxes, up to homotopies over rows which
stand still. -/
theorem exists_exactBoundary (hB : IsTarget B) (hrows : IsSymmetricMonoidal (rowCells B)) :
    ∃ (e : joinIndex ⋙ underDiagram B ⟶ model (decalage B))
      (g : model (decalage B) ⟶ onLevels shiftLevels ⋙ model B)
      (φb : forgetLast ⋙ baseDiagram B ⟶ model B)
      (WB : joinIndex ⋙ underDiagram B ⟶ onLevels shiftLevels ⋙ model B),
      Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft joinIndex (fromTotal (decalage B)) ≫ joinRestrict (decalage B) ∧
        g ≫ headRestrict (model B) = pointFrom _ ≫ unitVertices B (pushedUnit ρ p) ∧
        IsShiftedUpToPath g ∧
        WB ≫ headRestrict (model B) = pointFrom _ ≫ unitVertices B (pushedUnit ρ p) ∧
        WB ≫ tailRestrict (model B) = Functor.whiskerRight joinRight (underDiagram B) ≫
          Functor.whiskerLeft forgetLast (underProj B) ≫ φb ∧
        Functor.whiskerLeft forgetLast (baseRows B) ≫ φb = firstRowCells B ∧
        (∀ m a b z, SSet.π₀.mk ((shiftedValue WB m a b).app (op ⦋0⦌) z) =
          SSet.π₀.mk ((shiftedValue (e ≫ g) m a b).app (op ⦋0⦌) z)) ∧
        ∀ {K : SSet.{0}} (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
          {φ : forgetLast ⋙ curves ⟶ model C}
          (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
          (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ),
          Relation.EqvGen (IsJoinedStill (X := curves ⋙ tensorRight K) (pushedUnit ρ p)
              (Functor.whiskerLeft forgetLast
                (strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))) ≫
                  Functor.whiskerLeft forgetLast (underProj B) ≫ φb))
            (Functor.whiskerLeft joinIndex
              (strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))) ≫ WB)
            (W ≫ Functor.whiskerLeft (onLevels shiftLevels)
              (ρ ≫ Canon.InjectiveReplacement.unit _)) := by
  obtain ⟨e, g, φb, WB, he, hgh, hg, hWh, hWt, hφb, hW, hex⟩ :=
    exists_universalBoundary hB hrows (pushedUnit ρ p)
  refine ⟨e, g, φb, WB, he, hgh, hg, hWh, hWt, hφb, hW, fun {K} W {φ} hh ht ↦ ?_⟩
  let α := decalageMap (pushModel ρ)
  let Φ := joinTranspose (F := curves ⋙ tensorRight K)
    (strictCells W hh ht ≫ Canon.InjectiveReplacement.unit _)
  rw [strictHom_exactLifts, Functor.whiskerLeft_comp (onLevels shiftLevels) ρ, ← Category.assoc W]
  refine hex (exactRawLifts ρ W hh ht) (Canon.mapSpace.proj curves K ≫ rowsOf (φ ≫ ρ))
    (pushedCells_spec ρ W hh ht) (exactRawLifts_proj ρ W hh ht) ?_
  let ψ₀ := (Φ ≫ toTotal _) ≫ Functor.uncurry.map (Codiagonal.map α)
  change Functor.whiskerLeft joinIndex ψ₀ ≫ _ = _
  have h : Functor.whiskerLeft joinIndex ψ₀ ≫ Functor.whiskerLeft joinIndex
      (fromTotal (decalage B)) =
      Functor.whiskerLeft joinIndex (Φ ≫ Codiagonal.diagramMap α) := by
    refine (Functor.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (Functor.whiskerLeft joinIndex) ?_)
    rw [Category.assoc, Category.assoc, uncurry_map_fromTotal, ← Category.assoc (toTotal _),
      toTotal_fromTotal, Category.id_comp]
  rw [← Category.assoc, h, Codiagonal.joinTranspose_diagramMap,
    Codiagonal.joinTranspose_joinRestrict, Category.assoc, Canon.InjectiveReplacement.unit_map,
    ← Category.assoc, strictCells_pushed ρ W hh ht]

end FusionFieldTheory.CircleValue
