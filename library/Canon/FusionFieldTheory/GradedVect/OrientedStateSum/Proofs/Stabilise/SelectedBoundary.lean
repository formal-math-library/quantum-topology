/-
The selected fixed point of space, restricted along the stabilisation.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.FixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.Agreement
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.FixedPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.PlaneReading

/-!
# The selected fixed point along the stabilisation

A fixed point of the rotations of space restricts along the stabilisation to a fixed point of the
rotations of the plane: read on framed families of the plane in space, this is its restriction to
the plane.  For a selected fixed point it shares a component with the image of the constant fixed
point of the positive half of its oriented theory, as a fixed point.

## Main results

* `FusionFieldTheory.Stabilise.stabFixedPoints_targetFixedPoints`: **the restriction of fixed
  points is their restriction to the plane.**
* `FusionFieldTheory.Stabilise.π₀_mk_stabFixedPoints_selected`: **the selected fixed point of
  space restricts to the selected one of the plane.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow (Opens.fieldBord)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Extension (planeFixedPoints planeRestriction orientedBoundary flatInclusion
  flatSource Signs)
open FusionFieldTheory.TwoDim (pointDiagram planeRotations)

noncomputable section

namespace FusionFieldTheory.Stabilise

attribute [local instance] Extension.fieldTheoryModObj Extension.flatTheoryModObj

/-- The rotations about the last axis translate those of space. -/
local instance : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) := rotationLeftModObj 2

/-- The embedding of the rotations of the plane lies over the stabilisation of matrices. -/
theorem inclusion_rotationHom (n : ℕ) (g : Matrix.rotationGroup n) :
    Matrix.rotationGroup.inclusion (n + 1) (Stabilisation.rotationHom n g) =
      Stabilisation.orthogonalHom n (Matrix.rotationGroup.inclusion n g) :=
  rfl

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)

/-- **Restriction of fixed points along the stabilisation is restriction to the plane**, read in
the truncated target. -/
theorem stabFixedPoints_targetFixedPoints
    (a : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
      (Extension.fieldTheories D)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    haveI := isModHom_planeReading D
    (stabFixedPoints A (Matrix.rotationGroup.inclusion 2) (Matrix.rotationGroup.inclusion 3)
        (Stabilisation.rotationHom 2) (inclusion_rotationHom 2)).app (op ⦋0⦌)
          ((targetFixedPoints ι).app (op ⦋0⦌) a) =
      (postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
          (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))).app (op ⦋0⦌)
        ((mapFixedPoints (planeReading D)).app (op ⦋0⦌)
          ((planeFixedPoints D).app (op ⦋0⦌) a)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  let e' := (universalSpaceMap (extSing.map (Stabilisation.rotationHom 2 :
    C(Matrix.rotationGroup 2, Matrix.rotationGroup 3)))).app c e
  have he : subgroupFamily (H := ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 2)) (G := ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup 3)) e = e' :=
    funext fun i => ContinuousMap.ext fun s => mul_one _
  have hq : ((planeFixedPoints D).app (op ⦋0⦌) a).1.app c b e =
      (planeRestriction D).app c (a.1.app c b e') := by
    refine (congrArg (fun t => t.app c (a.1.app c b (subgroupFamily e)))
      (coinducedOrbit_comp_coinducedEval (planeRestriction D)
        (Extension.planeRestriction_smulApp D))).trans ?_
    rw [he]
  refine Eq.trans ?_ (congrArg (fun y => (TwoDim.postcompTheories 2
    (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))).app c
      ((planeReading D).app c y)) hq).symm
  have h := congrArg (· ≫ TwoDim.postcompTheories 2
      (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1)))
    (fromFieldModel_truncationPrecomp D)
  exact congrArg (fun t => t.app c (a.1.app c b e'))
    (((congrArg (TwoDim.fromFieldModel D ≫ ·) (truncationPrecomp_postcompTheories ι).symm).trans
      (Category.assoc _ _ _).symm).trans h)

/-- The boundaries of oriented theories, read on the plane, are fixed by its rotations. -/
theorem smulApp_planeBoundary_family (L : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)).obj L)
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))).obj L) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (coherentNat flatSource (Functor.uncurry.obj D)) g
        ((orientedBoundary D ≫ coherentNat.precomp flatInclusion _).app L W) =
      (orientedBoundary D ≫ coherentNat.precomp flatInclusion _).app L W := by
  let _ := Extension.spatialSlicedTheoryModObj D
  have e := Extension.precomp_flatInclusion_smulApp D L g
    (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) L)
    ((orientedBoundary D).app L W)
  rw [Extension.smulApp_orientedBoundary, Extension.smulApp_orientedBoundary] at e
  exact e.symm

/-- **The selected fixed point of space restricts to the selected one of the plane**: along the
stabilisation it shares a component with the image of the constant fixed point of its positive
half. -/
theorem π₀_mk_stabFixedPoints_selected
    {u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {π : pointDiagram ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {t : Opens.fieldBord (frameType 2 2) ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {ht : (RotationSphere.restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom t)) =
      (RotationSphere.forgetColourTheory _).app (op ⦋0⦌) u}
    {x : (A.obj (1 : ℕ)).Obj} (S : SelectedFixedPoint ι u π t ht x) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (A ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    SSet.π₀.mk ((stabFixedPoints A (Matrix.rotationGroup.inclusion 2)
        (Matrix.rotationGroup.inclusion 3) (Stabilisation.rotationHom 2)
        (inclusion_rotationHom 2)).app (op ⦋0⦌) ((targetFixedPoints ι).app (op ⦋0⦌) S.spatial)) =
      SSet.π₀.mk ((postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
        (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))).app (op ⦋0⦌)
          S.positive) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (A ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  have := isModHom_planeReading D
  let _ : ModObj planeRotations (coherentNat flatSource (Functor.uncurry.obj D)) :=
    Extension.flatTheoryModObj D
  let K := fixedFamily (G := planeRotations)
    (orientedBoundary D ≫ coherentNat.precomp flatInclusion (Functor.uncurry.obj D))
    smulApp_planeBoundary_family
  let M := mapFixedPoints (G := planeRotations) (planeReading D) ≫
    postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
      (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))
  have hmoved : constantFixedPoint _ (Extension.smulApp_planeBoundary D S.moved) =
      K.app (op ⦋0⦌) S.moved := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    exact congrArg (fun b => (coherentNat flatSource (Functor.uncurry.obj D)).map b
      ((orientedBoundary D ≫ coherentNat.precomp flatInclusion _).app (op ⦋0⦌) S.moved))
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hpositive : (mapFixedPoints (G := planeRotations) (planeReading D)).app (op ⦋0⦌)
      (K.app (op ⦋0⦌) S.oriented) = S.positive := by
    refine Subtype.ext (S.positive_eq.symm ▸ ?_)
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext e
    refine (NatTrans.naturality_apply (planeReading D) b _).trans ?_
    refine congrArg₂ (fun b v => (symmMonoidalFun (PBordFrGamma 2 2)
      (D ⋙ NUpleSimplicialSpace.truncation 2 1)).core.map b v)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) ?_
    exact congrArg (fun t => t.app (op ⦋0⦌) S.oriented) (orientedBoundary_planeReading D)
  rw [stabFixedPoints_targetFixedPoints, ← hpositive]
  refine (SSet.mapπ₀_mk M _).symm.trans (Eq.trans (congrArg (SSet.mapπ₀ M) ?_)
    (SSet.mapπ₀_mk M _))
  refine S.spatial_plane.trans ((congrArg SSet.π₀.mk hmoved).trans ?_)
  exact (SSet.mapπ₀_mk K _).symm.trans ((congrArg (SSet.mapπ₀ K) S.moved_class).trans
    (SSet.mapπ₀_mk K _))

end FusionFieldTheory.Stabilise
