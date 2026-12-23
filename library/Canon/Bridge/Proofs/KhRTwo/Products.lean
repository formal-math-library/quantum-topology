/-
Maps that agree along stacks, isotopies of the plane and products.
-/
import Canon.Bridge.Proofs.KhRTwo.Agreement
import Canon.Bridge.Proofs.KhRTwo.Comparison
import Canon.Bridge.Proofs.KhRTwo.Planar
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.Picture.Proofs.DrawnSlices
import Canon.Lemmas.FloerLinks.PlanarStep.Proofs.Step
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Assembly

/-!
# Maps that agree along products and isotopies of the plane

Having a map of movies that agrees passes along isotopies and stacks; it holds of isotopies of the
plane, and so of products and of isotopy steps.

## Main results

* `KhRTwo.isStackClosed_hasAgreeingMap`
* `KhRTwo.holdsOnProducts_hasAgreeingMap`, `KhRTwo.hasAgreeingSteps_isotopy`
-/

noncomputable section

open FoamCat
open FloerLinks (FoamKom)
open FloerLinks.MovieExist

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Having a map of movies that agrees passes along isotopies and stacks. -/
theorem isStackClosed_hasAgreeingMap : IsStackClosed fun _ _ S => HasAgreeingMap S where
  isotopic hiso := fun ⟨d, F, n, hF, h⟩ => ⟨d, F, n, fun k _ =>
    FloerLinks.Ball.isMovieMap_of_isotopicB (hF k) hiso, h.of_isotopicB hiso.symm⟩
  stack := fun ⟨d, F, n, hF, h⟩ ⟨d', F', n', hF', h'⟩ =>
    ⟨d + d', FoamKom.compose F F', n' * n, fun k _ => by
      rw [FoamKom.homologyMap_compose, mul_smul, ← LinearMap.comp_smul, ← LinearMap.smul_comp]
      exact FloerLinks.Ball.isMovieMap_stack (hF k) (hF' k), h.stack h'⟩

/-- Isotopies of the plane have maps that agree. -/
theorem holdsOnPlanarEvents_hasAgreeingMap :
    HoldsOnPlanarEvents (fun _ _ S => HasAgreeingMap S) 2 := fun _ Y E _ h =>
  let ⟨ψ, σ, F, Φ, H, hF, _, hE, hH, hdraw, h0, h1⟩ := isPlanarEvent_iff.1 h
  ⟨0, F, 1, fun _ _ => .event (.inl
      ⟨ψ, σ, F, Φ, H, hF.isIsotopyMap, one_smul _ _, hE, hH, hdraw, h0, h1⟩)
    (Knot.LinkCobordism.SameFrames.refl E).isotopicB,
    agrees_of_planar (exists_isComparison Y).choose_spec hF hE hH hdraw h0 h1⟩

/-- Products have maps that agree. -/
theorem holdsOnProducts_hasAgreeingMap : HoldsOnProducts fun _ _ S => HasAgreeingMap S :=
  FloerLinks.SameLink.holdsOnProducts 2 isStackClosed_hasAgreeingMap
    holdsOnPlanarEvents_hasAgreeingMap

/-- Isotopy steps have maps that agree. -/
theorem hasAgreeingSteps_isotopy : HasAgreeingSteps .isotopy :=
  FloerLinks.PlanarStep.holdsOnSteps_isotopy holdsOnPlanarEvents_hasAgreeingMap
    fun _ _ _ hP => FloerLinks.Picture.exists_drawnLink_of_isProjectionOf hP

end KhRTwo

end
