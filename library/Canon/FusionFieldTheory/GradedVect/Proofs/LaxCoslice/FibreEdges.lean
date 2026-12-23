/-
The edges over an object at the point, and the squares at the point in the undercategory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StrictShift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderComplete

/-!
# Edges over an object at the point

An edge of the first row of a target with a path from its target to an object `z` and one from
its source to the unit is a point of the décalage over `z`.

## Main definitions

* `FusionFieldTheory.Codiagonal.edgesOver`: the edges with the two paths.
* `FusionFieldTheory.Codiagonal.ofPoint`: the squares at the point in the undercategory.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra
open CobordismLow.Local (Index IsTarget model levelMap part)
open FusionFieldTheory.CircleValue (decalageShift)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The index of the point in two directions. -/
abbrev pointLevel : Index 2 := Index.mk 1 (plane ⦋0⦌)

/-- The edges with paths from their target to `z` and from their source to the unit `e`. -/
abbrev edgesOver (z : ((cellsAt C rowLevels).obj pointLevel) _⦋0⦌)
    (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) : SSet.{0} :=
  hoPullback ((decalageLeg C).app pointLevel)
    (lift (SSet.const z) (SSet.const e) ≫ (unitLeg C).app pointLevel :
      Δ[0] ⟶ (cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel)

/-- The squares at the point in the undercategory. -/
abbrev ofPoint (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (Functor.uncurry.obj D).obj pointLevel ⟶
      ((obj D).obj (1 : ℕ)).obj (op (zeroIndex 1)) :=
  ((ofSquares D).app (1 : ℕ)).app (op (zeroIndex 1))

/-- The square at the point of a point of the total simplicial space is the point. -/
theorem ofPoint_restrict (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    ofPoint D ≫ restrict D 1 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) =
      (D.obj (1 : ℕ)).map (planeHom (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op ≫
        (toLevels D 1).app (op (pairIndex ⦋0⦌ ⦋0⦌)) := by
  let d : Index 2 := Index.mk 1 (pairIndex ⦋0⦌ ⦋0⦌)
  let u := CobordismLow.Local.vertexIndex 1 (planeHom (𝟙 ⦋0⦌) (𝟙 ⦋0⦌))
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (levelMap D pointLevel ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (CobordismLow.Local.evalModel D d).hom)
      ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (fun t ↦ Canon.mapSpace.precomp t _)
          (boxLift_ι (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))))))) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (CobordismLow.Local.evalModel D d).hom)
    (CobordismLow.Local.levelMap_naturality u)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg₂ (· ≫ ·) (CobordismLow.Local.uncurry_map_vertexIndex (C := D) 1 _) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- A square at the point is weakly equivalent to a point of the total simplicial space. -/
theorem isWeakEquivalence_ofPoint (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    IsWeakEquivalence (ofPoint D) := by
  have : IsIso (planeHom (n := ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) :=
    (isIso_pi_iff _).2 fun i ↦ by fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
  have hr := @isWeakEquivalence_of_isIso _ _
    (restrict D 1 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)) (isIso_restrict_zero D 1)
  exact IsWeakEquivalence.of_comp_right hr ((congrArg IsWeakEquivalence (ofPoint_restrict D)).mpr
    ((isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_toLevels D 1 _)))

/-- Squares at the point are natural in the target. -/
theorem ofPoint_map {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : D ⟶ D') :
    (Functor.uncurry.map α).app pointLevel ≫ ofPoint D' =
      ofPoint D ≫ ((map α).app (1 : ℕ)).app (op (zeroIndex 1)) := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans (congrArg (· ≫ _) (?_ : _ = levelMap D pointLevel ≫
    Canon.mapSpace.postcomp (CobordismLow.Local.corep pointLevel) (modelMap α)))
    (Category.assoc _ _ _)
  refine (cancel_mono (CobordismLow.Local.evalModel D' pointLevel).hom).1 ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (levelMap D pointLevel ≫ ·)
    (Canon.mapSpace.postcomp_evalCorep pointLevel (modelMap α))).symm
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Iso.inv_hom_id_assoc (CobordismLow.Local.evalModel D pointLevel) _))).symm
  exact congrArg (fun t ↦ NatTrans.app t pointLevel)
    (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α)).symm

end FusionFieldTheory.Codiagonal
