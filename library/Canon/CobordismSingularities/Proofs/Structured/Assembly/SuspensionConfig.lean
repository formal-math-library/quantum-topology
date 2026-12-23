import Canon.CobordismSingularities.Proofs.Structured.Assembly.PointConfig
import Canon.CobordismSingularities.Proofs.Structured.Assembly.SuspensionAction
import Canon.CobordismSingularities.Structured.Proofs.Looping.PointTowerAction

/-!
# The suspended bordisms as configurations of the point

Suspended `k` times, the framed bordisms of dimension `d + 1` and the bordisms with free boundary
go to the configurations of the datum of the point of codimension `k + 1`, without and with top
stratum.  The maps are the isomorphism with the iterated suspension, the map of the tower to the
bordisms of the point datum and the encoding.  They commute with the inclusions and with the
rotations, and targets with duals see both as equivalences.

## Main definitions

* `CobordismSingularities.Structured.suspensionConfig`, `suspensionBelowConfig`: the maps.

## Main results

* `CobordismSingularities.Structured.cubeProductMap_suspensionConfig`: the square of inclusions.
* `CobordismSingularities.Structured.isModHom_suspensionConfig`, `isModHom_suspensionBelowConfig`
* `CobordismSingularities.Structured.isEquivFor_suspensionConfig`,
  `isEquivFor_suspensionBelowConfig`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Collar (pointShape configModObj lowerModObj blockMatrix
  isRotationStable_pointShape)
open CobordismSingularities.Excision (configSub lowerSub)
open CobordismSingularities.Looping
  (orthSimplices suspensionIso pointTower pointBelowTower pointBlockModObj
  pointBelowModObj)

noncomputable section

namespace CobordismSingularities.Structured

variable {n k d : ℕ}

/-- The suspension of the framed bordisms. -/
abbrev framedDiagram (d : ℕ) (e : k + (d + 1) = n) : Local.Diagram n :=
  cubeProductUnitOnBoundaryMod (orthSimplices d) k e (Functor.uncurry.obj (framedBlockMod d)) ⋙
    Mod.forget _

/-- The suspension of the bordisms with free boundary. -/
abbrev boundaryDiagram (d : ℕ) (e : k + (d + 1) = n) : Local.Diagram n :=
  cubeProductUnitOnBoundaryMod (orthSimplices d) k e (Functor.uncurry.obj (halfIntervalEndMod d)) ⋙
    Mod.forget _

/-- The suspension of the inclusion of the framed bordisms. -/
abbrev diagramInclusion (d : ℕ) (e : k + (d + 1) = n) :
    framedDiagram d e ⟶ boundaryDiagram d e :=
  Functor.whiskerRight (cubeProductModMap (orthSimplices d) k e
    (Functor.uncurry.map (halfIntervalEndModInclusion d))) (Mod.forget _)

/-- The map of the suspended bordisms with free boundary in the directions of the tower. -/
def towerConfig (d k : ℕ) : boundaryDiagram d (show k + (d + 1) = d + 1 + k by omega) ⟶
    (configSub (pointShape (d + 1 + k) k)).toDiagram :=
  (suspensionIso _ (Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _)).inv ≫
    pointTower d k ≫ pointConfig (show k + 1 ≤ d + 1 + k by omega)

/-- The map of the suspended framed bordisms in the directions of the tower. -/
def towerBelowConfig (d k : ℕ) : framedDiagram d (show k + (d + 1) = d + 1 + k by omega) ⟶
    (lowerSub (pointShape (d + 1 + k) k)).toDiagram :=
  (suspensionIso _ (Functor.uncurry.obj (framedBlockMod d) ⋙ Mod.forget _)).inv ≫
    pointBelowTower d k ≫ pointBelowConfig (show k + 1 ≤ d + 1 + k by omega)

/-- The suspended bordisms with free boundary as configurations of the point. -/
def suspensionConfig (hn : n = d + 1 + k) (e : k + (d + 1) = n) :
    boundaryDiagram d e ⟶ (configSub (pointShape n k)).toDiagram :=
  match n, hn, e with
  | _, rfl, _ => towerConfig d k

/-- The suspended framed bordisms as configurations of the point without top stratum. -/
def suspensionBelowConfig (hn : n = d + 1 + k) (e : k + (d + 1) = n) :
    framedDiagram d e ⟶ (lowerSub (pointShape n k)).toDiagram :=
  match n, hn, e with
  | _, rfl, _ => towerBelowConfig d k

/-- **The square of the inclusions.** -/
theorem cubeProductMap_suspensionConfig (hn : n = d + 1 + k) (e : k + (d + 1) = n) :
    diagramInclusion d e ≫ suspensionConfig hn e =
      suspensionBelowConfig hn e ≫
        Sub.homOfLE (Excision.lowerSub_le_configSub (pointShape n k)) := by
  subst hn
  let hc : k + 1 ≤ d + 1 + k := by omega
  let A := Functor.uncurry.obj (framedBlockMod d) ⋙ Mod.forget _
  let B := Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _
  let a : A ⟶ B :=
    Functor.whiskerRight (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _)
  have h₁ : cubeProductMap e a ≫ (suspensionIso e B).inv =
      (suspensionIso e A).inv ≫ (Looping.iterSusp k).map a := by
    rw [Iso.comp_inv_eq, Category.assoc, Looping.suspensionIso_naturality, Iso.inv_hom_id_assoc]
  show cubeProductMap e a ≫ (suspensionIso e B).inv ≫ pointTower d k ≫ pointConfig hc =
    ((suspensionIso e A).inv ≫ pointBelowTower d k ≫ pointBelowConfig hc) ≫ _
  rw [← Category.assoc (cubeProductMap e a), h₁]
  exact (Category.assoc _ _ _).trans ((congrArg ((suspensionIso e A).inv ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pointConfig hc)
      (Looping.iterSusp_map_frInclusion_pointTower d k)).trans ((Category.assoc _ _ _).trans
        (congrArg (pointBelowTower d k ≫ ·) (inclusion_pointConfig hc)))))).trans
    ((congrArg ((suspensionIso e A).inv ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm))

/-- The group `O(d)` acts through `O(n - (k + 1))` on the suspended bordisms with free boundary
seen as configurations. -/
theorem suspensionConfig_smulApp (hn : n = d + 1 + k) (e : k + (d + 1) = n)
    (hd : d ≤ n - (k + 1)) (hk : k < n) (X : Local.Index n) (L : SimplexCategoryᵒᵖ)
    (g : (orthSimplices d).obj L) (p : ((boundaryDiagram d e).obj X).obj L) :
    letI : ModObj (orthSimplices d) ((boundaryDiagram d e).obj X) :=
      ((cubeProductUnitOnBoundaryMod (orthSimplices d) k e
        (Functor.uncurry.obj (halfIntervalEndMod d))).obj X).mod
    letI := configModObj (isRotationStable_pointShape hk) X
    ((suspensionConfig hn e).app X).app L (smulApp (orthSimplices d) _ g p) =
      smulApp (orthSimplices (n - (k + 1))) _ ((extSing.map (blockMatrix hd)).app L g)
        (((suspensionConfig hn e).app X).app L p) := by
  subst hn
  let F := Functor.uncurry.obj (halfIntervalEndMod d)
  let _ : ModObj (orthSimplices d) ((boundaryDiagram d e).obj X) := ((cubeProductUnitOnBoundaryMod
      (orthSimplices d) k e F).obj X).mod
  let _ : ModObj (orthSimplices d) ((cubeProductUnitOnBoundary e (F ⋙ Mod.forget _)).obj X) :=
    ((cubeProductUnitOnBoundaryMod (orthSimplices d) k e F).obj X).mod
  let _ : ∀ Y, ModObj (orthSimplices d) ((F ⋙ Mod.forget _).obj Y) := fun Y ↦ (F.obj Y).mod
  have _ : ∀ (Y Y' : Local.Index (d + 1)) (f : Y ⟶ Y'),
      IsModHom (orthSimplices d) ((F ⋙ Mod.forget _).map f) := fun _ _ f ↦ (F.map f).isModHom
  let _ := Looping.iterSuspModObj (orthSimplices d) (F ⋙ Mod.forget _) k X
  let _ := configModObj (isRotationStable_pointShape hk) X
  let _ := Looping.iterSuspModObj (orthSimplices d) (Functor.uncurry.obj
      (Looping.halfEndDatum d).bord) k X
  let _ := pointBlockModObj hk hd X
  let _ : ModObj (extComplex (Matrix.orthogonalGroup (Fin (d + 1 + k - (k + 1))) ℝ))
      ((Functor.uncurry.obj (Collar.pointDatum (d + 1 + k) k hk).bord).obj X) :=
    Collar.shapeModObj (Collar.isRotationStableGraphs_pointShape hk) X
  refine (congrArg (fun q => ((pointTower d k ≫ pointConfig hk).app X).app L q)
    ((isModHom_iff_smulApp (orthSimplices d) _ _ _).1
      (Looping.isModHom_suspensionIso_inv (orthSimplices d) F e X) L g p)).trans ?_
  refine (congrArg (fun q => ((pointConfig hk).app X).app L q)
    ((isModHom_iff_smulApp (orthSimplices d) _ _ _).1
        (Looping.isModHom_pointTower_app d k X) L g _)).trans ?_
  exact (isModHom_iff_smulApp _ _ _ _).1 (isModHom_pointConfig hk X) L _ _

/-- The group `O(d)` acts through `O(n - (k + 1))` on the suspended framed bordisms seen as
configurations. -/
theorem suspensionBelowConfig_smulApp (hn : n = d + 1 + k) (e : k + (d + 1) = n)
    (hd : d ≤ n - (k + 1)) (hk : k < n) (X : Local.Index n) (L : SimplexCategoryᵒᵖ)
    (g : (orthSimplices d).obj L) (p : ((framedDiagram d e).obj X).obj L) :
    letI : ModObj (orthSimplices d) ((framedDiagram d e).obj X) :=
      ((cubeProductUnitOnBoundaryMod (orthSimplices d) k e
        (Functor.uncurry.obj (framedBlockMod d))).obj X).mod
    letI := lowerModObj (isRotationStable_pointShape hk) X
    ((suspensionBelowConfig hn e).app X).app L (smulApp (orthSimplices d) _ g p) =
      smulApp (orthSimplices (n - (k + 1))) _ ((extSing.map (blockMatrix hd)).app L g)
        (((suspensionBelowConfig hn e).app X).app L p) := by
  subst hn
  let F := Functor.uncurry.obj (framedBlockMod d)
  let _ : ModObj (orthSimplices d) ((framedDiagram d e).obj X) := ((cubeProductUnitOnBoundaryMod
      (orthSimplices d) k e F).obj X).mod
  let _ : ModObj (orthSimplices d) ((cubeProductUnitOnBoundary e (F ⋙ Mod.forget _)).obj X) :=
    ((cubeProductUnitOnBoundaryMod (orthSimplices d) k e F).obj X).mod
  let _ : ∀ Y, ModObj (orthSimplices d) ((F ⋙ Mod.forget _).obj Y) := fun Y ↦ (F.obj Y).mod
  have _ : ∀ (Y Y' : Local.Index (d + 1)) (f : Y ⟶ Y'),
      IsModHom (orthSimplices d) ((F ⋙ Mod.forget _).map f) := fun _ _ f ↦ (F.map f).isModHom
  let _ := Looping.iterSuspModObj (orthSimplices d) (F ⋙ Mod.forget _) k X
  let _ := lowerModObj (isRotationStable_pointShape hk) X
  let _ := Looping.framedModObj (blockInclusion d) (d + 1)
  have _ := fun (Y Y' : Local.Index (d + 1)) (f : Y ⟶ Y') ↦
    Looping.isModHom_framed_map (blockInclusion d) (d + 1) f
  let _ := Looping.iterSuspModObj (orthSimplices d)
    (Functor.uncurry.obj (PBordFrGamma (d + 1) (d + 1))) k X
  let _ := pointBelowModObj hk hd X
  let _ : ModObj (extComplex (Matrix.orthogonalGroup (Fin (d + 1 + k - (k + 1))) ℝ))
      ((Functor.uncurry.obj (Collar.pointDatum (d + 1 + k) k hk).below.bord).obj X) :=
    Collar.shapeModObj (Collar.isRotationStableGraphs_pointBelow hk) X
  refine (congrArg (fun q => ((pointBelowTower d k ≫ pointBelowConfig hk).app X).app L q)
    ((isModHom_iff_smulApp (orthSimplices d) _ _ _).1
      (Looping.isModHom_suspensionIso_inv (orthSimplices d) F e X) L g p)).trans ?_
  refine (congrArg (fun q => ((pointBelowConfig hk).app X).app L q)
    ((isModHom_iff_smulApp (orthSimplices d) _ _ _).1
      (Looping.isModHom_pointBelowTower_app d k X) L g _)).trans ?_
  exact (isModHom_iff_smulApp _ _ _ _).1 (isModHom_pointBelowConfig hk X) L _ _

/-- Rotations through the identity of blocks are rotations. -/
theorem extSing_map_blockMatrix_self (h : d ≤ d) (L : SimplexCategoryᵒᵖ) (g :
    (orthSimplices d).obj L) :
    (extSing.map (blockMatrix h)).app L g = g :=
  ContinuousMap.ext fun _ => Looping.blockMatrix_self h _

/-- **The suspended bordisms with free boundary go equivariantly to configurations.** -/
theorem isModHom_suspensionConfig (hk : k < n) (hn : n = n - (k + 1) + 1 + k)
    (e : k + (n - (k + 1) + 1) = n) (X : Local.Index n) :
    letI : ModObj (orthSimplices (n - (k + 1))) ((boundaryDiagram (n - (k + 1)) e).obj X) :=
      ((cubeProductUnitOnBoundaryMod (orthSimplices (n - (k + 1))) k e
        (Functor.uncurry.obj (halfIntervalEndMod (n - (k + 1))))).obj X).mod
    letI := configModObj (isRotationStable_pointShape hk) X
    IsModHom (orthSimplices (n - (k + 1))) ((suspensionConfig hn e).app X) := by
  let _ : ModObj (orthSimplices (n - (k + 1))) ((boundaryDiagram (n - (k + 1)) e).obj X) :=
    ((cubeProductUnitOnBoundaryMod (orthSimplices (n - (k + 1))) k e
      (Functor.uncurry.obj (halfIntervalEndMod (n - (k + 1))))).obj X).mod
  let _ := configModObj (isRotationStable_pointShape hk) X
  refine (isModHom_iff_smulApp (orthSimplices (n - (k + 1))) _ _ _).2 fun L g p => ?_
  exact (suspensionConfig_smulApp hn e le_rfl hk X L g p).trans
    (congrArg (fun h => smulApp (orthSimplices (n - (k + 1))) _ h
        (((suspensionConfig hn e).app X).app L p))
      (extSing_map_blockMatrix_self _ L g))

/-- **The suspended framed bordisms go equivariantly to configurations.** -/
theorem isModHom_suspensionBelowConfig (hk : k < n) (hn : n = n - (k + 1) + 1 + k)
    (e : k + (n - (k + 1) + 1) = n) (X : Local.Index n) :
    letI : ModObj (orthSimplices (n - (k + 1))) ((framedDiagram (n - (k + 1)) e).obj X) :=
      ((cubeProductUnitOnBoundaryMod (orthSimplices (n - (k + 1))) k e
        (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))).obj X).mod
    letI := lowerModObj (isRotationStable_pointShape hk) X
    IsModHom (orthSimplices (n - (k + 1))) ((suspensionBelowConfig hn e).app X) := by
  let _ : ModObj (orthSimplices (n - (k + 1))) ((framedDiagram (n - (k + 1)) e).obj X) :=
    ((cubeProductUnitOnBoundaryMod (orthSimplices (n - (k + 1))) k e
      (Functor.uncurry.obj (framedBlockMod (n - (k + 1))))).obj X).mod
  let _ := lowerModObj (isRotationStable_pointShape hk) X
  refine (isModHom_iff_smulApp (orthSimplices (n - (k + 1))) _ _ _).2 fun L g p => ?_
  exact (suspensionBelowConfig_smulApp hn e le_rfl hk X L g p).trans
    (congrArg
      (fun h => smulApp (orthSimplices (n - (k + 1))) _ h
          (((suspensionBelowConfig hn e).app X).app L p))
      (extSing_map_blockMatrix_self _ L g))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Targets with duals see the suspended bordisms with free boundary as configurations.** -/
theorem isEquivFor_suspensionConfig (hn : n = d + 1 + k) (e : k + (d + 1) = n)
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (suspensionConfig hn e) := by
  subst hn
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  exact (IsEquivFor.of_isLocal (@isLocal_of_isIso _ _ _ _ (Iso.isIso_inv _)) hT).comp
    ((Looping.isEquivFor_pointTower d k hC hD).comp (isEquivFor_pointConfig _ hT))

/-- **Targets with duals see the suspended framed bordisms as configurations without top
stratum.** -/
theorem isEquivFor_suspensionBelowConfig (hn : n = d + 1 + k) (e : k + (d + 1) = n)
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (suspensionBelowConfig hn e) := by
  subst hn
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  exact (IsEquivFor.of_isLocal (@isLocal_of_isIso _ _ _ _ (Iso.isIso_inv _)) hT).comp
    ((Looping.isEquivFor_pointBelowTower d k hC hD).comp (isEquivFor_pointBelowConfig _ hT))

end CobordismSingularities.Structured
