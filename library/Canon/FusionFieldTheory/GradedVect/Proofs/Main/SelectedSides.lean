/-
A selected square carried to the box of the minimum of an oriented theory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MinimumTransfer
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CapValue
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CornerFillers

/-!
# The selected square at the minimum

The box of the minimum of the first births of an oriented theory of surfaces is the square of the
cap of its framed theory at the positive sign. So when that cap shares a component with a corner
relative to the boundary, every pinned square over the corner has a companion over the box with
the same sides and the same arrow of the row.

## Main results

* `FusionFieldTheory.Extension.oldCorner_minimumConfiguration`: the box is that of the cap.
* `FusionFieldTheory.Extension.exists_selectedMinimum`: **the selected square at the minimum.**
* `FusionFieldTheory.Extension.π₀_mk_strictVertex_selectedCap_eq`: the cap of a positive lift is
  the selected corner.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.DimensionTwo.Generation (birthSub birthSub_le saddleSub_le maximumSub_le)
open CobordismLow.DimensionTwo.Framed (forgetLabels framedSub)
open CobordismLow.Local (part pairRegion pairCorner unitIndex insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (directionSimplices)
open CobordismGeneral.Values
open Canon (mapSpace)
open HigherCat.Bridge (pinned pinnedι)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.RotationSphere (fieldsFibre restrictFields forgetColourTheory)
open FusionFieldTheory.TwoDim (planeInclusion planeSlice emptyPlane planeRegular orientedEmpty
  pointDiagram positiveVertices)

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
    (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)

/-- The corner of the box of the minimum is the cap of the framed theory at the positive sign. -/
theorem oldCorner_minimumConfiguration :
    oldCorner (oldPart (minimumConfiguration W)) =
      (mapSpace.precomp (planeCap planeVertex) _).app (op ⦋0⦌)
        ((mapSpace.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _
            (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom.app
              (op ⦋0⦌) W)) := by
  obtain ⟨f, hf⟩ := mapSpace.ofHom_surjective ((Bridge.coherentNatIso _
    (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom.app (op ⦋0⦌) W)
  simp only [minimumConfiguration, oldCorner, oldPart, ← hf, mapSpace.precomp_ofHom]
  congr 1

/-- **The selected square at the minimum.** When the cap of the framed theory of `W` at the
positive sign lies in the component of a corner `y` relative to their boundary, a pinned square
`k` over `y` has a companion over the box of the minimum of `W` with the same sides and the same
arrow of the row. -/
theorem exists_selectedMinimum (hD : IsSymmetricMonoidalComplete D)
    {β : (mapSpace (part Local.cornerBoundary).toDiagram
      (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {y : (mapSpace (part pairCorner).toDiagram
      (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {hW : (cornerBoundaryMap _).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap planeVertex) _).app (op ⦋0⦌)
        ((mapSpace.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ (Functor.uncurry.obj
            (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom.app (op ⦋0⦌) W))) = β}
    {hy : (cornerBoundaryMap _).app (op ⦋0⦌) y = β}
    (he : SSet.π₀.mk (strictVertex (cornerBoundaryMap _) _ hW) =
      SSet.π₀.mk (strictVertex (cornerBoundaryMap _) y hy))
    {k : ((pinned (diagramCells (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌)
      _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι _) k = cornerBox y) :
    ∃ k' : ((pinned (diagramCells (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌)
        _⦋1⦌) _⦋0⦌,
      imageAt (pinnedι _) k' = cornerBox (oldCorner (oldPart (minimumConfiguration W))) ∧
      (squareColumns (pinned (diagramCells (Local.model
          (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) k' =
        (squareColumns (pinned (diagramCells (Local.model
          (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) k ∧
      HoArrow.ofEdge
          (X := pinned (diagramCells (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌)
          k' =
        HoArrow.ofEdge
          (X := pinned (diagramCells (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌)
          k := by
  obtain ⟨k', hk', hc, ha⟩ := TwoDim.exists_pinned_cornerFiller
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD))) he.symm hk
  exact ⟨k', hk'.trans (congrArg cornerBox (oldCorner_minimumConfiguration W).symm), hc, ha⟩

/-- **The cap of a positive lift is the selected corner.** An oriented theory which reads the cuts
of `u`, is the point on bordisms without points and has its vertex in the component of the selected
theory `t` has, at the positive sign, a cap in the component of the selected corner `y` relative to
their boundary. -/
theorem π₀_mk_strictVertex_selectedCap_eq
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    (hD : IsSymmetricMonoidalComplete D)
    {g : planeRegular.toDiagram ⟶ Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {π : pointDiagram ⟶ Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    (hg : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    {t : fieldBord (frameType 2 2) ⟶ Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    (htg : planeRegular.ι ≫ t = g)
    (ht : (restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory _).app (op ⦋0⦌) u)
    {v' : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌}
    (hcut : (mapSpace.precomp levelInclusion (Local.model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (Local.model _)).app
        (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u))
    (hempty : (mapSpace.precomp orientedEmpty.ι (Local.model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (Local.model _)).app (op ⦋0⦌)
        (mapSpace.ofHom π))
    (hvertex : (fibreInclusion (restrictFields _) (forgetColourTheory _) u).app (op ⦋0⦌) v' =
      (positiveVertices _).app (op ⦋0⦌) W)
    (hv : SSet.π₀.mk v' = SSet.π₀.mk (strictVertex (restrictFields _) _ ht))
    {β : (mapSpace (part Local.cornerBoundary).toDiagram
      (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {y : (mapSpace (part pairCorner).toDiagram
      (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {hc : (cornerBoundaryMap _).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap planeVertex) _).app (op ⦋0⦌) (mapSpace.ofHom t)) = β}
    {hy : (cornerBoundaryMap _).app (op ⦋0⦌) y = β}
    (hcap : SSet.π₀.mk (strictVertex (cornerBoundaryMap _) _ hc) =
      SSet.π₀.mk (strictVertex (cornerBoundaryMap _) y hy)) :
    ∃ hW : (cornerBoundaryMap _).app (op ⦋0⦌)
        ((mapSpace.precomp (planeCap planeVertex) _).app (op ⦋0⦌)
          ((mapSpace.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj
              (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom.app (op ⦋0⦌) W))) = β,
      SSet.π₀.mk (strictVertex (cornerBoundaryMap _) _ hW) =
        SSet.π₀.mk (strictVertex (cornerBoundaryMap _) y hy) := by
  obtain ⟨hW, h⟩ := TwoDim.π₀_mk_strictVertex_positiveCap_eq
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD) hg he htg ht hcut hempty
    hvertex hv planeVertex hc
  exact ⟨hW, h.trans hcap⟩

end FusionFieldTheory.Extension
