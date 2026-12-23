/-
Fixed points of the rotations of space over the fixed theories of a selected cap.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.AdjointPath
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedSides
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.StrongStep

/-!
# The selected cap in space

Let a cap over a theory of curves have, at the straight direction, the component of a corner with
a selected pinned square. The oriented theories over the fixed theories of the cap carry the
selected square to the boxes of their minima. So if in every such theory these squares make the
lower edge left adjoint to the upper edge, all of them give fixed points of the rotations of space
over their boundary: the squares of right adjoints of one edge are joined.

* `FusionFieldTheory.exists_spatialFixedPoint_of_selectedCap`: **the selected cap in space.**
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

/-- **The selected cap in space.** Let the theory `t` of the plane extend the theory `g` without
critical points and have, at the straight direction, the cap of the component of `y` relative to
their boundary, and let `k` be a pinned square over `y`. If in every oriented theory which reads
the cuts of `u` and is the point on bordisms without points every pinned square over the box of the
minimum with the sides and the arrow of `k` makes the lower edge of the boundary left adjoint to
the upper edge, then every oriented theory with the class of the fixed theory
of a fixed point over `t` has a fixed point of the rotations of space over its boundary. -/
theorem exists_spatialFixedPoint_of_selectedCap {K : Type} [Field K] [PerfectField K]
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
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
      (Matrix.rotationGroup.inclusion 3)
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
        ∃ h₃ : (homotopyFixedPoints
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
            (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
          SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
              ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h₃)) =
            SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
              ((Extension.boundaryValue D).app (op ⦋0⦌) W)) := by
  refine exists_spatialFixedPoint_of_sides P ι hι hD hd u (p := mapSpace.ofHom π) ?_ _ ?_
  · rw [← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, hu]
  intro W v' hcut hempty hvertex hv z _ e hey hex _ adje
  obtain ⟨hW, hWcap⟩ := Extension.π₀_mk_strictVertex_selectedCap_eq W hD hg he htg ht hcut hempty
    hvertex hv hcap
  obtain ⟨k', hk', hcol, harr⟩ := Extension.exists_selectedMinimum W hD hWcap hk
  obtain ⟨adj⟩ := adje
  obtain ⟨adjd⟩ := hselect W hcut hempty k' hk' hcol harr
    (Extension.endOf_upperEdge_eq W hempty)
  exact Extension.exists_squarePath_of_adjunctions (Z := lastThree 0 ⋙ model D)
    (hZs := isSymmetricMonoidalComplete_edge_model hD)
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hD)) adj adjd

end FusionFieldTheory
