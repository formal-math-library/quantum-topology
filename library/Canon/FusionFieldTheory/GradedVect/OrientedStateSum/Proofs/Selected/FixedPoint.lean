/-
The fixed point of space selected by a cap, with its restriction to the plane.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.BoundaryFixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.SpatialLift
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Selection

/-!
# The selected fixed point

A selected cap over a theory of curves whose loop of one turn is null gives a homotopy fixed point
of the rotations of space in the target together with the fixed theory of the plane under it: the
restriction of the fixed point to the plane is, as a fixed point, the constant one of an oriented
theory which has the cuts of the theory of curves, the cap as positive half and the class of the
fixed theory of the cap.

* `FusionFieldTheory.targetFixedPoints`: fixed points among theories with frames as fixed points
  among framed theories in the target.
* `FusionFieldTheory.SelectedFixedPoint`: the fixed point with its data.
* `FusionFieldTheory.nonempty_selectedFixedPoint_of_cap`: **the selected fixed point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism TensorCat
open HigherCat hiding cellIndex mapSpace
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat.Bridge (levelPoint pinned pinnedι startOf endOf vertexApp)
open CobordismLow (Opens.fieldBord)
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model part pairCorner cornerBoundary)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values
open FusionFieldTheory.RotationSphere (fieldsFibre fieldsFibreModObj fibreComparison smoothTheory
  restrictFields forgetColourTheory)
open FusionFieldTheory.TwoDim (constantFibre constantFibreModObj planeRotations fixedTheories
  fromFieldModel planeRegular planeInclusion planeSlice emptyPlane orientedEmpty pointDiagram
  emptyCurves)
open FusionFieldTheory.Extension (lowerEdge upperEdge boundarySlices)
open Canon (mapSpace)
open CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

attribute [local instance] Extension.fieldTheoryModObj

/-- A homotopy fixed point of the rotations of space among theories with frames in `D` as one
among framed theories in `A`. -/
def targetFixedPoints {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (Extension.fieldTheories D) ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (symmMonoidalFun (PBordFrGamma 3 3) A).core :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 D (Matrix.rotationGroup.inclusion 3)
  haveI : IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
      (TwoDim.fromFieldModel D) :=
    TwoDim.isModHom_fromFieldModel_compHom D (Matrix.rotationGroup.inclusion 3)
  haveI := TwoDim.isModHom_postcompTheories ι (Matrix.rotationGroup.inclusion 3)
  mapFixedPoints (TwoDim.fromFieldModel D) ≫ mapFixedPoints (TwoDim.postcompTheories 3 ι)

/-- The value at the point of a fixed point carried to the target is the image of its value. -/
theorem evalPoint_targetFixedPoints {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
    (h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
      (Extension.fieldTheories D)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    (PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
        ((targetFixedPoints ι).app (op ⦋0⦌) h)) =
      ((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
        ((coherentNat.evalAt (G := Functor.uncurry.obj D) (CobordismLow.objectIndex 3)
          (CobordismGeneral.Assembly.framesPoint 3)).app (op ⦋0⦌)
            ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 D (Matrix.rotationGroup.inclusion 3)
  have : IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
      (TwoDim.fromFieldModel D) :=
    TwoDim.isModHom_fromFieldModel_compHom D (Matrix.rotationGroup.inclusion 3)
  have := TwoDim.isModHom_postcompTheories ι (Matrix.rotationGroup.inclusion 3)
  have hnat : TwoDim.fromFieldModel D ≫ TwoDim.postcompTheories 3 ι ≫ PBordFrGamma.evalPoint 3 A =
      coherentNat.evalAt (G := Functor.uncurry.obj D) (CobordismLow.objectIndex 3)
          (CobordismGeneral.Assembly.framesPoint 3) ≫
        (ι.app (1 : ℕ)).app (op (zeroIndex 3)) :=
    ((congrArg (TwoDim.fromFieldModel D ≫ ·) (TwoDim.postcompTheories_evalPoint ι)).trans
      (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ (ι.app (1 : ℕ)).app (op (zeroIndex 3)))
          (TwoDim.fromFieldModel_evalPoint D))
  refine (congrArg ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌))
    ((forget_app_mapFixedPoints (TwoDim.postcompTheories 3 ι) _).trans
      (congrArg ((TwoDim.postcompTheories 3 ι).app (op ⦋0⦌))
        (forget_app_mapFixedPoints (TwoDim.fromFieldModel D) h)))).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌))
    ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)

/-- A homotopy fixed point of the rotations of space on theories with frames in `D`, at `x` in the
target, over the cap `t` of a theory of curves `u`: the fixed cap of `t`, an oriented theory with
the class of its fixed theory and one in its component with the cuts of `u` and the cap `t`, such
that the fixed point restricts on the plane to the constant fixed point of that theory. -/
structure SelectedFixedPoint {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
    (u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (π : pointDiagram ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1))
    (t : Opens.fieldBord (frameType 2 2) ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1))
    (ht : (restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory _).app (op ⦋0⦌) u)
    (x : (A.obj (1 : ℕ)).Obj) where
  /-- The fixed cap of the plane. -/
  plane :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
      ((smoothTheory _).app (op ⦋0⦌) u)
    (homotopyFixedPoints planeRotations
      (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1)
        ((smoothTheory _).app (op ⦋0⦌) u))) _⦋0⦌
  /-- The fixed cap lies over `t`. -/
  plane_forget :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
      ((smoothTheory _).app (op ⦋0⦌) u)
    (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) plane =
      (fibreComparison _ u).app (op ⦋0⦌) (strictVertex (restrictFields _) _ ht)
  /-- The oriented theory of the fixed theory. -/
  oriented : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
    (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌
  /-- The constant fixed point of the positive half of the oriented theory. -/
  positive :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2)
      (D ⋙ NUpleSimplicialSpace.truncation 2 1)).core) _⦋0⦌
  /-- It is constant. -/
  positive_eq : positive.1 = Functor.HomObj.ofNatTrans (SSet.const
    ((fromFieldModel _).app (op ⦋0⦌) ((coherentNat.precomp (Extension.frameAt (n := 2)
      (QuotientGroup.mk 1 : Extension.Signs 2)) _).app (op ⦋0⦌) oriented)))
  /-- It is the fixed theory of the fixed cap up to a path. -/
  positive_class :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
      ((smoothTheory _).app (op ⦋0⦌) u)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    SSet.π₀.mk positive = SSet.π₀.mk
      ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) plane)
  /-- The oriented theory with the cuts of `u` and the cap `t`. -/
  moved : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
    (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌
  /-- It lies in the component of the oriented theory of the fixed theory. -/
  moved_class : SSet.π₀.mk moved = SSet.π₀.mk oriented
  /-- It reads the cuts of `u`. -/
  moved_cuts : (mapSpace.precomp Extension.levelInclusion (model _)).app (op ⦋0⦌)
      ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) moved) =
    (mapSpace.precomp (Functor.whiskerLeft forgetLast Extension.orientedSlice) (model _)).app
      (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u)
  /-- It is the point on bordisms without points. -/
  moved_empty : (mapSpace.precomp orientedEmpty.ι (model _)).app (op ⦋0⦌)
      ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) moved) =
    (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model _)).app (op ⦋0⦌)
      (mapSpace.ofHom π)
  /-- Its positive half over `u`. -/
  half : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌
  /-- The positive half is that of the moved theory. -/
  half_eq : (fibreInclusion (restrictFields _) (forgetColourTheory _) u).app (op ⦋0⦌) half =
    (TwoDim.positiveVertices _).app (op ⦋0⦌) moved
  /-- The positive half is the cap `t` up to a path. -/
  half_class : SSet.π₀.mk half = SSet.π₀.mk (strictVertex (restrictFields _) _ ht)
  /-- The fixed point of the rotations of space. -/
  spatial : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.rotationGroup 3)) (Extension.fieldTheories D)) _⦋0⦌
  /-- On slices it is the boundary of the moved theory up to a path. -/
  spatial_slices : SSet.π₀.mk ((Extension.restrictSlices D).app (op ⦋0⦌)
      ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) spatial)) =
    SSet.π₀.mk ((Extension.orientedBoundary D).app (op ⦋0⦌) moved)
  /-- On the plane it is, as a fixed point, that boundary with its constant structure. -/
  spatial_plane :
    letI := Extension.flatTheoryModObj D
    SSet.π₀.mk ((Extension.planeFixedPoints D).app (op ⦋0⦌) spatial) =
      SSet.π₀.mk (constantFixedPoint _ (Extension.smulApp_planeBoundary D moved))
  /-- Its value at the point in the target is `x`. -/
  value :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
      (Matrix.rotationGroup.inclusion 3)
    IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
      ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
        ((targetFixedPoints ι).app (op ⦋0⦌) spatial))) x

/-- **The selected fixed point.** A selected cap with null loop of one turn over a theory of curves
of value `d` gives a fixed point of the rotations of space at the image of `d` together with a
fixed cap, the oriented theory of its fixed theory and the boundary to which the fixed point
restricts on the plane. -/
theorem nonempty_selectedFixedPoint_of_cap {K : Type} [Field K] [PerfectField K]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation K A)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
    (hA : IsSymmetricMonoidalComplete A)
    (hι : ∀ m L, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app L))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    {u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {g : planeRegular.toDiagram ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {π : pointDiagram ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    (hg : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    {t : Opens.fieldBord (frameType 2 2) ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    (htg : planeRegular.ι ≫ t = g)
    {x : (A.obj (1 : ℕ)).Obj} (d : (D.obj (1 : ℕ)).Obj)
    (hdx : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) = SSet.π₀.mk x)
    (hval : SSet.π₀.mk ((TwoDim.evalBase (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app (op ⦋0⦌)
        ((TwoDim.constantColour _).app (op ⦋0⦌) ((smoothTheory _).app (op ⦋0⦌) u))) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d))
    (ht : (restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory _).app (op ⦋0⦌) u)
    {β : (mapSpace (part cornerBoundary).toDiagram
      (model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {y : (mapSpace (part pairCorner).toDiagram
      (model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {hc : (cornerBoundaryMap _).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap planeVertex) _).app (op ⦋0⦌) (mapSpace.ofHom t)) = β}
    {hy : (cornerBoundaryMap _).app (op ⦋0⦌) y = β}
    (hcap : SSet.π₀.mk (strictVertex (cornerBoundaryMap _) _ hc) =
      SSet.π₀.mk (strictVertex (cornerBoundaryMap _) y hy))
    {k : ((pinned (diagramCells (model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌)
      _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι _) k = cornerBox y)
    (hselect : ∀ (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
        (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌),
      (mapSpace.precomp Extension.levelInclusion (model _)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast Extension.orientedSlice)
          (model _)).app (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) →
      (mapSpace.precomp orientedEmpty.ι (model _)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model _)).app (op ⦋0⦌)
          (mapSpace.ofHom π) →
      ∀ (k' : ((pinned (diagramCells (model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌)
          _⦋1⦌) _⦋0⦌),
      imageAt (pinnedι _) k' =
        cornerBox (oldCorner (oldPart (Extension.minimumConfiguration W))) →
      (squareColumns (pinned (diagramCells (model
          (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) k' =
        (squareColumns (pinned (diagramCells (model
          (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) k →
      HoArrow.ofEdge
          (X := pinned (diagramCells (model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌) k' =
        HoArrow.ofEdge
          (X := pinned (diagramCells (model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌) k →
      ∀ (hend : endOf (upperEdge (boundarySlices W)) = startOf (lowerEdge (boundarySlices W))),
      Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (lowerEdge (boundarySlices W)) rfl rfl ⊣
        valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (upperEdge (boundarySlices W)) (Extension.startOf_upperEdge (boundarySlices W)) hend))
    (hnull : letI := fieldsFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) u
      RotationSphere.IsNullTurn (orbitAt planeRotations
        (strictVertex (restrictFields _) _ ht) ≫ RotationSphere.discFibreEvaluation _ u)) :
    Nonempty (SelectedFixedPoint ι u π t ht x) := by
  let C := D ⋙ NUpleSimplicialSpace.truncation 2 1
  have hC : IsSymmetricMonoidalComplete C :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  have hd₂ : HasDuals C := CobordismGeneral.Slices.hasDuals_truncation one_le_two hd
  let z := (smoothTheory C).app (op ⦋0⦌) u
  let v := strictVertex (restrictFields C) _ ht
  let _ := fieldsFibreModObj C u
  let m := RotationSphere.discFibreEvaluation C u
  have h₁ : (orbitAt planeRotations v ≫ m).app (op ⦋0⦌) (oneApp planeRotations (op ⦋0⦌)) =
      m.app (op ⦋0⦌) v := by
    rw [NatTrans.comp_app_apply, orbitAt_app_zero, oneApp_smulApp]
  have h₁' : (orbitAt planeRotations v ≫ m).app (op ⦋1⦌) rotationLoop =
      m.app (op ⦋1⦌) (smulApp planeRotations _ rotationLoop ((fieldsFibre C u).σ 0 v)) := by
    refine congrArg (m.app _) (congrArg (smulApp planeRotations _ _) ?_)
    exact congrArg (fun j ↦ (fieldsFibre C u).map j v) (congrArg Quiver.Hom.op
      (Subsingleton.elim (α := (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))
  obtain ⟨s, hs₀, hs₁, hs₂⟩ := (RotationSphere.isNullTurn_iff _).1 hnull
  rw [h₁] at hs₀ hs₂
  have hK : ∀ i, SSet.KanComplex ((Functor.uncurry.obj C).obj i) :=
    fun i ↦ (hC.2 i.1).2.1 i.2.unop
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C)) := Bridge.kanComplex_coherentNat X hK
  have := kanComplex_stdSimplex_zero.{0}
  have (X Y : CobordismLow.Local.Diagram 2) (f : Y ⟶ X) : SSet.KanComplex (hoPullback
      (coherentNat.precomp f (Functor.uncurry.obj C))
      (𝟙 (coherentNat Y (Functor.uncurry.obj C)))) := kanComplex_hoPullback _ _
  let r := (CobordismLow.Local.part
    (CobordismLow.Local.boundary 1 CobordismLow.Local.unitIndex)).ι
  have (b : (coherentNat _ (Functor.uncurry.obj C)) _⦋0⦌) : SSet.KanComplex (hoPullback
      (hoPullback.snd (coherentNat.precomp r (Functor.uncurry.obj C)) (𝟙 _))
      (SSet.const b : Δ[0] ⟶ _)) := kanComplex_hoPullback _ _
  have hA₃ := Core.isTruncatedSpace_core P
  obtain ⟨h₂, hh⟩ := TwoDim.exists_constantFibreFixedPoint_of_fieldsFibre hι hA₃ hC hd₂ u v m
    (RotationSphere.liftsFrom_discFibreEvaluation hC hd₂ u) ⟨s, hs₀, hs₁.trans h₁', hs₂⟩
  let _ := constantFibreModObj C z
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  obtain ⟨W, b, hb, hclass, hfirst⟩ := Extension.exists_orientedFieldTheory _ hC
    ((fixedTheories C z).app (op ⦋0⦌) h₂)
  obtain ⟨W', v', Y, hW, hcut, hempty, hvertex, hv, hY⟩ :=
    exists_boundaryLift_of_selectedCap P ι hι hD hd hu hg he htg ht hcap hk hselect h₂ hh W b hb
      hclass
  have hN : ∀ m, 5 ≤ m → ∀ F : (∂Δ[m] : SSet.{0}) ⟶ (D.obj (1 : ℕ)).core,
      ∃ s : Δ[m] ⟶ (D.obj (1 : ℕ)).core, ∂Δ[m].ι ≫ s = F := fun m hm F ↦ by
    let e : (D.obj (1 : ℕ)).core ⟶
        (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2) :=
      (D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op
    have : IsIso e := Stabilisation.isIso_map_toZero (D.obj (1 : ℕ))
    obtain ⟨s, hs⟩ := TwoDim.exists_filler_objectIndex hι hA₃ m hm (F ≫ e)
    exact ⟨s ≫ inv e, by
      rw [← Category.assoc, hs, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  obtain ⟨hf, hfY, hplane⟩ :=
    Extension.exists_fixedPoint_over_orientedBoundary D hD hd hN W' Y hY
  have hrestr : SSet.π₀.mk ((Extension.restrictSlices D).app (op ⦋0⦌)
      ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) hf)) =
      SSet.π₀.mk ((Extension.orientedBoundary D).app (op ⦋0⦌) W') :=
    ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (Extension.restrictSlices D))
      hfY).trans (SSet.mapπ₀_mk _ _))).trans hY
  have hw : SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj C)
      (CobordismLow.objectIndex 2) (CobordismGeneral.Assembly.framesPoint 2)).app (op ⦋0⦌)
        ((hoPullback.fst (TwoDim.restrictCurves C) (SSet.const _)).app (op ⦋0⦌)
          ((fibreComparison C u).app (op ⦋0⦌) v))) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d) := by
    refine Eq.trans (congrArg SSet.π₀.mk (congrArg _ ?_))
      ((π₀_mk_value_fieldsFibre u v).trans hval)
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) v)
      ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))
  have hW'd : SSet.π₀.mk ((Extension.boundaryValue D).app (op ⦋0⦌) W') = SSet.π₀.mk d :=
    ((SSet.mapπ₀_mk (Extension.boundaryValue D) _).symm.trans
      ((congrArg (SSet.mapπ₀ (Extension.boundaryValue D)) hW).trans (SSet.mapπ₀_mk _ _))).trans
        (π₀_mk_boundaryValue_of_fixedTheories d z _ hw W ⟨h₂, hh, hfirst⟩)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
  refine ⟨⟨h₂, hh, W, b, hb, hclass, W', hW, hcut, hempty, v', hvertex, hv, hf, hrestr, hplane,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2 ?_⟩⟩
  refine (congrArg SSet.π₀.mk (evalPoint_targetFixedPoints ι hf)).trans (Eq.trans ?_ hdx)
  let g := (ι.app (1 : ℕ)).app (op (zeroIndex 3))
  exact (SSet.mapπ₀_mk g _).symm.trans ((congrArg (SSet.mapπ₀ g)
    ((Extension.π₀_mk_evalAt_eq_of_boundary D W' _ hrestr).trans hW'd)).trans (SSet.mapπ₀_mk g d))

end FusionFieldTheory
