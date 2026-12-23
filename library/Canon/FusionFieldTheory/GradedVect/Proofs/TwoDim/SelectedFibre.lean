/-
The cap of a selected corner over a theory of curves constant on empty curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CapExtension
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner
import Canon.FusionFieldTheory.Proofs.Components.StrictHom
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex

/-!
# The cap of a selected corner

A theory of curves that is a point on empty curves gives a theory of bordisms without critical
points that is the same point on bordisms without points, and the marks and lower side of the
boundaries of discs are then that point. A universal cap on the boundary of this theory extends
it to a theory of the plane, which on the nose lies in the fibre over the theory of curves.

* `FusionFieldTheory.TwoDim.exists_selectedTheory`: the theory without critical points.
* `FusionFieldTheory.TwoDim.endMark_eq_pointCell`, `emptyArrow_eq_pointCell`: the marks.
* `FusionFieldTheory.TwoDim.exists_selectedFibre`: **the point of the fibre.**
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part pairCorner model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (directionSimplices forgetLast colouredFrameType Directions)
open CobordismGeneral.Values (planeCap planeCapBoundary)
open FusionFieldTheory.RotationSphere (fieldsFibre restrictFields forgetColourTheory forgetColour
  regularFields endMark emptyArrow emptyCurve)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- The empty curves at the faces of the disc have no points. -/
theorem mem_emptyCurves_emptyCurve {d : Local.Index 2} (f : RotationSphere.discIndex ⟶ d) :
    emptyCurves.Mem (emptyCurve f) :=
  Rotation.total_emptyFamily (D := colouredFrameType Directions)
    (RotationSphere.discRim.curveValue f RotationSphere.standardDiscVertex).family.intervals

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}

/-- **The theory without critical points** of a theory of curves which is a point on the empty
curves. -/
theorem exists_selectedTheory (hC : IsSymmetricMonoidalComplete C)
    {p : (mapSpace pointDiagram (model C)) _⦋0⦌}
    (hp : (mapSpace.precomp emptyCurves.ι (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u) =
      (mapSpace.precomp (toPoint emptyCurves.toDiagram) (model C)).app (op ⦋0⦌) p) :
    ∃ (g : planeRegular.toDiagram ⟶ model C) (π : pointDiagram ⟶ model C),
      mapSpace.ofHom π = p ∧
      emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π ∧
      emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π ∧
      planeInclusion ≫ g =
        Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u ∧
      regularFields ≫ g = forgetColour ≫ strictHom u := by
  obtain ⟨π, rfl⟩ := mapSpace.ofHom_surjective p
  rw [← ofHom_strictHom u] at hp
  obtain ⟨r, hr, hre⟩ := exists_sliceTheory_empty hC hp
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective r
  have hg := precomp_regularFields_sliceTheory hr
  simp only [mapSpace.precomp_ofHom] at hp hr hre hg
  exact ⟨g, π, rfl, mapSpace.ofHom_injective hp, mapSpace.ofHom_injective hre,
    mapSpace.ofHom_injective hr, mapSpace.ofHom_injective hg⟩

variable {π : pointDiagram ⟶ model C}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)

include hu in
/-- The strict value on an empty curve at a face of the disc is the point. -/
theorem strictValue_emptyCurve {a b : ℕ}
    (f : RotationSphere.discIndex ⟶ Local.Index.mk 1 (cellIndex a b)) :
    (strictValue u (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) (emptyCurve f) =
      pointCell π a b :=
  (congrArg (fun t ↦ (t.app _).app (op ⦋0⦌)
      (⟨_, mem_emptyCurves_emptyCurve f⟩ :
        (emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex a b))) _⦋0⦌)) hu).trans
    (congrArg ((π.app _).app (op ⦋0⦌))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))

include hu in
/-- Both corners of the boundaries of discs are the point. -/
theorem endMark_eq_pointCell (i : Fin 2) : endMark C u i = pointCell π 0 0 :=
  strictValue_emptyCurve hu _

include hu in
/-- The lower side of the boundaries of discs is the point. -/
theorem emptyArrow_eq_pointCell : emptyArrow C u = pointCell π 1 0 :=
  strictValue_emptyCurve hu _

/-- **The point of the fibre at a selected corner**: a universal cap on the boundary of the cap of
the theory without critical points extends it to a theory of the plane, over the theory of curves
on the nose. -/
theorem exists_selectedFibre (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {g : planeRegular.toDiagram ⟶ model C}
    (hg : regularFields ≫ g = forgetColour ≫ strictHom u) (s : directionSimplices _⦋0⦌)
    (y : (mapSpace (part pairCorner).toDiagram (model C)) _⦋0⦌)
    (hy : SSet.π₀.mk y ∈ Local.capClasses hC)
    (hyg : (cornerBoundaryMap (model C)).app (op ⦋0⦌) y =
      (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)) :
    ∃ (t : fieldBord (frameType 2 2) ⟶ model C) (_ : planeRegular.ι ≫ t = g)
      (hc : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
          ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))
      (ht : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
          (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (forgetColourTheory C).app (op ⦋0⦌) u)
      (v : (fieldsFibre C u) _⦋0⦌),
      v = strictVertex (restrictFields C) _ ht ∧
        SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ hc) =
          SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) y hyg) := by
  obtain ⟨t, htr, hc, he⟩ := exists_planeExtension hC hD s (mapSpace.ofHom g) y hy hyg
  obtain ⟨t, rfl⟩ := mapSpace.ofHom_surjective t
  have hr : (mapSpace.precomp regularFields (model C)).app (op ⦋0⦌) (mapSpace.ofHom g) =
      (mapSpace.precomp forgetColour (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u) := by
    rw [← ofHom_strictHom u, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, hg]
  rw [mapSpace.precomp_ofHom] at htr
  refine ⟨t, mapSpace.ofHom_injective htr, hc,
    restrictFields_planeExtension hr (mapSpace.ofHom t) ?_, _, rfl, he⟩
  rw [mapSpace.precomp_ofHom, htr]

end FusionFieldTheory.TwoDim
