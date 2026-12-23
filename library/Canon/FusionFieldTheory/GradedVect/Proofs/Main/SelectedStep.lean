/-
The rotation fixed point from a selected point of every theory of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Selection
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedSpatial

/-!
# The selected step

Let a part of the target have duals and contain an object in the component of `x`. If every theory
of curves with value in the component of the object has a selected point, that is, extends to the
plane with a cap of a pinned square whose loop of one turn bounds and which selects the lower edge
as left adjoint to the upper edge in every oriented theory, then `x` has a rotation fixed point.

* `FusionFieldTheory.hasRotationFixedPoint_of_selectedPoints`: **the selected step.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism TensorCat
open HigherCat hiding cellIndex mapSpace
open HigherCat.Bridge (levelPoint pinned pinnedι startOf endOf)
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow (Opens.fieldBord)
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model part pairCorner cornerBoundary)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values
open FusionFieldTheory.RotationSphere (fieldsFibre fieldsFibreModObj fibreComparison smoothTheory
  restrictFields forgetColourTheory discFibreEvaluation IsNullTurn)
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Extension (lowerEdge upperEdge boundarySlices)
open Canon (mapSpace)
open CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

/-- **The selected step.** Selected points of the theories of curves with value in the component
of `d` give a rotation fixed point at the component of the image of `d`. -/
theorem hasRotationFixedPoint_of_selectedPoints {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)
    (P : TCPresentation k A) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
    (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) {x : (A.obj (1 : ℕ)).Obj}
    (d : (D.obj (1 : ℕ)).Obj)
    (hdx : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) =
      SSet.π₀.mk x)
    (hpoint : ∀ (u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
          (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌)
        (p : (mapSpace pointDiagram (model (D ⋙ truncation 2 1))) _⦋0⦌),
      (mapSpace.precomp emptyCurves.ι (model _)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) =
        (mapSpace.precomp (toPoint emptyCurves.toDiagram) (model _)).app (op ⦋0⦌) p →
      SSet.π₀.mk ((evalBase (D ⋙ truncation 2 1)).app (op ⦋0⦌)
          ((constantColour _).app (op ⦋0⦌) ((smoothTheory _).app (op ⦋0⦌) u))) =
        SSet.π₀.mk (((D.obj (1 : ℕ)).map
          (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d) →
      ∃ (g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1))
        (π : pointDiagram ⟶ model (D ⋙ truncation 2 1))
        (y : (mapSpace (part pairCorner).toDiagram (model (D ⋙ truncation 2 1))) _⦋0⦌)
        (k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌)
        (t : Opens.fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1))
        (β : (mapSpace (part cornerBoundary).toDiagram (model (D ⋙ truncation 2 1))) _⦋0⦌)
        (hc : (cornerBoundaryMap _).app (op ⦋0⦌)
          ((mapSpace.precomp (planeCap planeVertex) _).app (op ⦋0⦌) (mapSpace.ofHom t)) = β)
        (hy : (cornerBoundaryMap _).app (op ⦋0⦌) y = β)
        (ht : (restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
            (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
          (forgetColourTheory _).app (op ⦋0⦌) u),
        (emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π ∧
          planeInclusion ≫ g =
            Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫
              strictHom u ∧
          emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π ∧
          planeRegular.ι ≫ t = g) ∧
        SSet.π₀.mk (strictVertex (cornerBoundaryMap _) _ hc) =
          SSet.π₀.mk (strictVertex (cornerBoundaryMap _) y hy) ∧
        (letI := fieldsFibreModObj (D ⋙ truncation 2 1) u
         IsNullTurn (orbitAt planeRotations (strictVertex (restrictFields _) _ ht) ≫
           discFibreEvaluation _ u)) ∧
        imageAt (pinnedι _) k₀ = cornerBox y ∧
        ∀ (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
            (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌),
          (mapSpace.precomp Extension.levelInclusion (model _)).app (op ⦋0⦌)
              ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
            (mapSpace.precomp (Functor.whiskerLeft forgetLast Extension.orientedSlice)
              (model _)).app (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) →
          (mapSpace.precomp orientedEmpty.ι (model _)).app (op ⦋0⦌)
              ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
            (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model _)).app (op ⦋0⦌)
              (mapSpace.ofHom π) →
          ∀ (k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
              _⦋1⦌) _⦋0⦌),
          imageAt (pinnedι _) k' =
            cornerBox (oldCorner (oldPart (Extension.minimumConfiguration W))) →
          (squareColumns (pinned (diagramCells (model
              (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) k' =
            (squareColumns (pinned (diagramCells (model
              (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) k₀ →
          HoArrow.ofEdge
              (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
            HoArrow.ofEdge
              (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀ →
          ∀ (hend : endOf (upperEdge (boundarySlices W)) = startOf (lowerEdge (boundarySlices W))),
          Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
              (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
              (lowerEdge (boundarySlices W)) rfl rfl ⊣
            valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
              (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
              (upperEdge (boundarySlices W)) (Extension.startOf_upperEdge (boundarySlices W))
              hend)) :
    HasRotationFixedPoint A x := by
  refine hasRotationFixedPoint_of_selection P hA ι hι hD hd d hdx fun u p hp hu => ?_
  obtain ⟨g, π, y, k₀, t, β, hc, hy, ht, ⟨hπu, hcut, hgπ, htg⟩, hcap, hnull, hk, hselect⟩ :=
    hpoint u p hp hu
  exact ⟨_, hnull, exists_spatialFixedPoint_of_selectedCap P ι hι hD hd hπu hcut hgπ htg ht hcap
    hk fun W hWl hWe k' hk' hcol harr => hselect W hWl hWe k' hk' hcol harr⟩

end FusionFieldTheory
