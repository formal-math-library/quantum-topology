import Canon.Bridge.Proofs.Export.Surgery.SplitPresentation
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Export.Surgery.ExistsSplitLinkFramedSurgery.Statements

/-!
# Homology spheres as unit-framed surgeries, up to diffeomorphism: proof
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- An oriented integral homology sphere is, up to orientation-preserving diffeomorphism, surgery
on an algebraically split link with framings `±1`.

Route: `Export.exists_isAdmissible_isSurgery`, which is the diagonal presentation
`Canon.OrientedHomologySphere.exists_splitLink_integralSurgery` carried to framed links of the
sphere, applies to the sphere itself, with the identity as the diffeomorphism. -/
theorem exists_splitLink_framedSurgery_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : M.IsIntegralHomologySphere) :
    ∃ (d : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) d),
      L.toLink.IsAlgebraicallySplit ∧ (∀ i, L.framing i = 1 ∨ L.framing i = -1) ∧
        ∃ N : BordismB.ClosedOrientedManifold 3,
          Kirby.IsSurgery L N.carrier N.orientation ∧
            N.orientation.Diffeomorphic M.orientation := by
  obtain ⟨d, L, ⟨hs, hf⟩, hL⟩ := exists_isAdmissible_isSurgery M.orientation
    ((Manifold3.isIntegralHomologySphere_iff_other_of_bundled M).2 hM.toOther)
  exact ⟨d, L, hs, hf, M, hL,
    ⟨Diffeomorph.refl _ _ ∞, M.orientation.preserves_diffeomorph_refl⟩⟩

end Export

end
