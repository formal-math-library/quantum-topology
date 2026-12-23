/-
Oriented theories over a selected cap with lifts of their boundaries to theories in space.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.AdjointPath
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedSides
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.StrongStep
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SpatialFixedPoint

/-!
# The boundary lift over a selected cap

An oriented theory with the class of the fixed theory of a fixed point over a selected cap can be
moved, in its component, to one which reads the cuts of the theory of curves, is the point on
bordisms without points, has the cap as positive half and whose boundary is, up to a path, the
restriction to slices of a theory of bordisms in space.

* `FusionFieldTheory.exists_boundaryLift_of_selectedCap`: **the lift.**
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

/-- **The lift over a selected cap.** Let the theory `t` of the plane have the selected cap and
let the selection make the lower edges of boundaries left adjoint to the upper ones. An oriented
theory with the class of the fixed theory of a fixed point over `t` has in its component one with
the cuts of `u` and the cap of `t` whose boundary lifts to a theory in space. -/
theorem exists_boundaryLift_of_selectedCap {K : Type} [Field K] [PerfectField K]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation K A)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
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
          (upperEdge (boundarySlices W)) (Extension.startOf_upperEdge (boundarySlices W)) hend)) :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
      ((smoothTheory _).app (op ⦋0⦌) u)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    ∀ (h : (homotopyFixedPoints planeRotations
        (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1)
          ((smoothTheory _).app (op ⦋0⦌) u))) _⦋0⦌),
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h =
        (fibreComparison _ u).app (op ⦋0⦌) (strictVertex (restrictFields _) _ ht) →
      ∀ (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
          (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
        (b : (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2)
          (D ⋙ NUpleSimplicialSpace.truncation 2 1)).core) _⦋0⦌),
        b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel _).app (op ⦋0⦌)
          ((coherentNat.precomp (Extension.frameAt (n := 2)
            (QuotientGroup.mk 1 : Extension.Signs 2)) _).app (op ⦋0⦌) W))) →
        SSet.π₀.mk b = SSet.π₀.mk
          ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) h) →
        ∃ (W' : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
            (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
          (v' : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌)
          (Y : (Extension.fieldTheories D) _⦋0⦌),
          SSet.π₀.mk W' = SSet.π₀.mk W ∧
          (mapSpace.precomp Extension.levelInclusion (model _)).app (op ⦋0⦌)
              ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W') =
            (mapSpace.precomp (Functor.whiskerLeft forgetLast Extension.orientedSlice)
              (model _)).app (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) ∧
          (mapSpace.precomp orientedEmpty.ι (model _)).app (op ⦋0⦌)
              ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W') =
            (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model _)).app (op ⦋0⦌)
              (mapSpace.ofHom π) ∧
          (fibreInclusion (restrictFields _) (forgetColourTheory _) u).app (op ⦋0⦌) v' =
            (TwoDim.positiveVertices _).app (op ⦋0⦌) W' ∧
          SSet.π₀.mk v' = SSet.π₀.mk (strictVertex (restrictFields _) _ ht) ∧
          SSet.π₀.mk ((Extension.restrictSlices D).app (op ⦋0⦌) Y) =
            SSet.π₀.mk ((Extension.orientedBoundary D).app (op ⦋0⦌) W') := by
  intro h hh W b hb hclass
  have hp : (mapSpace.precomp emptyCurves.ι (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) =
      (mapSpace.precomp (toPoint emptyCurves.toDiagram) (model _)).app (op ⦋0⦌)
        (mapSpace.ofHom π) := by
    rw [← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, hu]
  obtain ⟨W', v', hW, hcut, hempty, hvertex, hv⟩ := TwoDim.exists_positiveLift_empty
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD)
    (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd) u hp _ W h hh b hb hclass
  obtain ⟨hW', hWcap⟩ := Extension.π₀_mk_strictVertex_selectedCap_eq W' hD hg he htg ht hcut
    hempty hvertex hv hcap
  obtain ⟨k', hk', hcol, harr⟩ := Extension.exists_selectedMinimum W' hD hWcap hk
  have hend := Extension.endOf_upperEdge_eq W' hempty
  obtain ⟨adjd⟩ := hselect W' hcut hempty k' hk' hcol harr hend
  obtain ⟨z, hU⟩ := Extension.exists_isUnitSquare_lowerEdge W' hD hd
  obtain ⟨Y, hY⟩ := Extension.exists_coherentLift Extension.sliceInclusion
    ((Extension.orientedBoundary D).app (op ⦋0⦌) W')
    (Extension.exists_theory_of_rightSide (j := 0) hD hd _ fun c hc hl ↦
      Extension.exists_rightEdge_of_counit hD hd (boundarySlices W') rfl rfl
        (Extension.startOf_upperEdge (boundarySlices W')) hend
        (SSet.const (upperEdge (boundarySlices W')))
        (SSet.comp_const _ _) (SSet.comp_const _ _)
        ((SSet.const_comp _ _).trans (congrArg SSet.const
          ((edgeSource_zeroColumn _).1.trans
            (Extension.startOf_upperEdge (boundarySlices W')))))
        hU (fun e hey hex _ adje ↦ adje.elim fun adj ↦
          Extension.exists_squarePath_of_adjunctions (Z := lastThree 0 ⋙ model D)
            (hZs := isSymmetricMonoidalComplete_edge_model hD)
            (CobordismLow.Local.isInjectivelyFibrant_model
              (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hD)) adj adjd)
        (Extension.loopsConnected_fibrePoint_upperEdge_end hD
          (Extension.loopsConnected_idHom_unit P hι) _) c hc hl)
  exact ⟨W', v', Y, hW, hcut, hempty, hvertex, hv, hY⟩

end FusionFieldTheory
