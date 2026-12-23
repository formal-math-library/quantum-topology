/-
A universal cap over a regular theory is the cap of a theory extending it on the nose.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CapSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SliceTheory
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex

/-!
# Theories of the plane extending a regular theory by a cap

A universal cap whose boundary is the one a theory of bordisms without critical points prescribes
shares a component, relative to that boundary, with the cap of a theory of the plane which
restricts to it on the nose. When the regular theory reads slices of a theory of curves without
colours, this theory of the plane lies on the nose over that theory.

* `FusionFieldTheory.TwoDim.exists_planeExtension`: the extension by a cap.
* `FusionFieldTheory.TwoDim.restrictFields_planeExtension`: its place over the curves.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  Canon.Bordism CobordismLow HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Local (Sub part part_mono cornerBoundary cornerBoundary_le pairCorner)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (directionSimplices forgetLast)
open CobordismGeneral.Values (planeCap planeCapBoundary planeCapBoundary_ι)
open CobordismLow.DimensionTwo.DualPart (cornerBoundaryMap)
open FusionFieldTheory.RotationSphere (regularFields restrictFields forgetColourTheory forgetColour)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory

namespace TwoDim

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The extension of a regular theory by a cap**: a universal cap with the boundary prescribed
by a theory of bordisms without critical points shares a component, relative to that boundary,
with the cap of a theory of the plane restricting to it on the nose. -/
theorem exists_planeExtension (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    (r : (mapSpace planeRegular.toDiagram (Local.model C)) _⦋0⦌)
    (y : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
    (hy : SSet.π₀.mk y ∈ Local.capClasses hC)
    (hyr : (cornerBoundaryMap (Local.model C)).app (op ⦋0⦌) y =
      (mapSpace.precomp (planeCapBoundary s) (Local.model C)).app (op ⦋0⦌) r) :
    ∃ (t : (mapSpace (fieldBord (frameType 2 2)) (Local.model C)) _⦋0⦌)
      (_ : (mapSpace.precomp planeRegular.ι (Local.model C)).app (op ⦋0⦌) t = r)
      (hc : (cornerBoundaryMap (Local.model C)).app (op ⦋0⦌)
          ((mapSpace.precomp (planeCap s) (Local.model C)).app (op ⦋0⦌) t) =
        (mapSpace.precomp (planeCapBoundary s) (Local.model C)).app (op ⦋0⦌) r),
      SSet.π₀.mk (strictVertex (cornerBoundaryMap (Local.model C)) _ hc) =
        SSet.π₀.mk (strictVertex (cornerBoundaryMap (Local.model C)) y hyr) := by
  have hZ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have (X : Local.Diagram 2) : SSet.KanComplex (mapSpace X (Local.model C)) :=
    Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp planeRegular.ι (Local.model C)) :=
    Canon.mapSpace.fibration_precomp _ hZ
  let κ := strictVertex (cornerBoundaryMap (Local.model C)) y hyr
  have hfst : (hoPullback.fst _ _).app (op ⦋0⦌) κ = y := by
    change (hoPullback.fst _ _).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift _)) = y
    rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst, SSet.yonedaEquiv_const]
  obtain ⟨η, hη⟩ := exists_regularFibre_planeCap hC hD s r κ (by rwa [hfst])
  obtain ⟨t, ht, hte⟩ := exists_strictVertex (mapSpace.precomp planeRegular.ι (Local.model C)) r η
  have hc : (cornerBoundaryMap (Local.model C)).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap s) (Local.model C)).app (op ⦋0⦌) t) =
      (mapSpace.precomp (planeCapBoundary s) (Local.model C)).app (op ⦋0⦌) r := by
    rw [← ht, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, planeCapBoundary_ι]
  refine ⟨t, ht, hc, Eq.trans ?_ hη⟩
  have h := congrArg (SSet.mapπ₀ (hoPullback.map (g := (SSet.const r : Δ[0] ⟶ _))
    (g' := (SSet.const ((mapSpace.precomp (planeCapBoundary s) (Local.model C)).app (op ⦋0⦌) r) :
      Δ[0] ⟶ _)) (mapSpace.precomp (planeCap s) (Local.model C)) (𝟙 _)
    (mapSpace.precomp (planeCapBoundary s) (Local.model C))
    (CobordismGeneral.Values.precomp_comp_precomp (planeCapBoundary_ι s))
    (by simp [SSet.const_comp]))) hte
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans (congrArg SSet.π₀.mk ?_) h
  exact (map_strictVertex _ _ _ _ t ht hc).symm

/-- A theory of the plane over a regular theory with the values of a theory of curves without
colours on the products lies on the nose over that theory. -/
theorem restrictFields_planeExtension
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    {r : (mapSpace planeRegular.toDiagram (Local.model C)) _⦋0⦌}
    (hr : (mapSpace.precomp regularFields (Local.model C)).app (op ⦋0⦌) r =
      (mapSpace.precomp forgetColour (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u))
    (t : (mapSpace (fieldBord (frameType 2 2)) (Local.model C)) _⦋0⦌)
    (ht : (mapSpace.precomp planeRegular.ι (Local.model C)).app (op ⦋0⦌) t = r) :
    (restrictFields C).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) t) =
      (forgetColourTheory C).app (op ⦋0⦌) u := by
  refine ((CategoryTheory.Iso.app (Bridge.coherentNatIso _ (Functor.uncurry.obj C))
    (op ⦋0⦌)).toEquiv).injective ?_
  change (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) _ =
    (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) _
  have hu := congrArg (fun φ ↦ φ.app (op ⦋0⦌) u)
    (Bridge.precomp_coherentNatIso forgetColour (Functor.uncurry.obj C))
  have hi := congrArg (fun φ ↦ φ.app (op ⦋0⦌)
      ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) t))
    (Bridge.precomp_coherentNatIso RotationSphere.fieldProduct (Functor.uncurry.obj C))
  refine hi.trans (Eq.trans ?_ hu.symm)
  refine Eq.trans (congrArg ((mapSpace.precomp RotationSphere.fieldProduct
    (Local.model C)).app (op ⦋0⦌)) (a₂ := t) ?_) (Eq.trans ?_ hr)
  · exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) t)
      (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv_hom_id
  · rw [← ht, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      RotationSphere.regularFields_ι]

end TwoDim

end FusionFieldTheory
