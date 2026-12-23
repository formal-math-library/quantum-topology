/-
Surgery on a framed link in symmetric position gives a three-fold model over a knot.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.Surgery
import Canon.Lemmas.BranchedCover.ThreeFold.KnotModel

/-!
# From a presentation on a lifted link to a three-fold model

A space homeomorphic to a surgery on a framed link that is isotopic, up to orientations, to the
image in space of a lifted link is a simple three-fold model over a knot in the sphere.

## Main results

* `BranchedCover.LiftedLink.exists_threeFoldModel_of_presentation`.
-/

open Metric Set Function Canon
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-- A space homeomorphic to a surgery on a lifted link is a three-fold model over a knot. -/
theorem LiftedLink.exists_threeFoldModel_of_presentation {M : Type*} [TopologicalSpace M]
    (L : LiftedLink) {N : ClosedOrientedManifold 3} (g : M ≃ₜ N.carrier) {G : SpatialFramedLink}
    (hG : G.IsSurgeryPresentation N.orientation) {L₁ : Canon.Link}
    (e : Fin L.numComponents ≃ Fin L₁.numComponents)
    (hcurve : ∀ i t, L₁.curve (e i) t = boxToSpace (L.curve i t))
    (hiso : G.toLink.IsIsotopicUnoriented L₁) :
    ∃ (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsThreeFoldModel p K.carrier := by
  obtain ⟨p, K, hp⟩ := L.exists_threeFoldModel_knot (M := N.carrier) fun T ρ hρ =>
    Tubes.exists_isOpenFilling e hρ hG hcurve hiso
  exact ⟨p ∘ g, K, hp.comp_homeomorph g⟩

end BranchedCover
