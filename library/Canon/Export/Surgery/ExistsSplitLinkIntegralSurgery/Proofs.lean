import Canon.Bridge.Proofs.Export.Surgery.SplitPresentation
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Export.Surgery.ExistsSplitLinkIntegralSurgery.Statements
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior

/-!
# Homology spheres as unit-framed surgeries, up to homeomorphism: proof
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- An oriented integral homology sphere is, up to orientation-preserving homeomorphism, surgery
on a link with vanishing linking numbers and framings `±1`.

Route: `Export.exists_isAdmissible_isSurgery`, which is the diagonal presentation
`Canon.OrientedHomologySphere.exists_splitLink_integralSurgery` carried to framed links of the
sphere, applies to the sphere itself, with the identity as the homeomorphism. -/
theorem exists_splitLink_integralSurgery_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : M.IsIntegralHomologySphere) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ i j, i ≠ j → L.toLink.sphereLinkingNumber i j = 0) ∧ L.toLink.IsAlgebraicallySplit ∧
        (∀ i, L.framing i = 1 ∨ L.framing i = -1) ∧
        ∃ N : BordismB.ClosedOrientedManifold 3,
          Kirby.IsSurgery L N.carrier N.orientation ∧
            ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h := by
  obtain ⟨n, L, ⟨hs, hf⟩, hL⟩ := exists_isAdmissible_isSurgery M.orientation
    ((Manifold3.isIntegralHomologySphere_iff_other_of_bundled M).2 hM.toOther)
  exact ⟨n, L, hs, hs, hf, M, hL, Homeomorph.refl _,
    Manifold.Orientation.homeomorphPreserves_id _⟩

end Export

end
