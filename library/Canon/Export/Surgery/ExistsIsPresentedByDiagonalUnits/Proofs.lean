import Canon.Bridge.Proofs.Export.Surgery.SplitPresentation
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Export.Surgery.ExistsIsPresentedByDiagonalUnits.Statements
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior

/-!
# Diagonal unit presentations of homology spheres: proof
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- An integral homology sphere is surgery on a framed link whose linking matrix is diagonal with
entries `±1`.

Route: `Export.exists_isAdmissible_isSurgery`, which is the diagonal presentation
`Canon.OrientedHomologySphere.exists_splitLink_integralSurgery` carried to framed links of the
sphere; vanishing linking numbers make the linking matrix the diagonal matrix of the framings. -/
theorem exists_isPresentedBy_diagonal_units_proved (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (hM : M.IsIntegralHomologySphere) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (w : Fin n → ℤ),
      (∀ i, w i = 1 ∨ w i = -1) ∧ L.toLink.linkingMatrix L.framing = Matrix.diagonal w ∧
        L.toLink.IsAlgebraicallySplit ∧ (∀ i, L.framing i = 1 ∨ L.framing i = -1) ∧
        ∃ N : BordismB.ClosedOrientedManifold 3,
          Kirby.IsSurgery L N.carrier N.orientation ∧
            ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h := by
  obtain ⟨n, L, ⟨hs, hf⟩, hL⟩ := exists_isAdmissible_isSurgery M.orientation
    ((Manifold3.isIntegralHomologySphere_iff_other_of_bundled M).2 hM.toOther)
  refine ⟨n, L, L.framing, hf, ?_, hs, hf, M, hL, Homeomorph.refl _,
    Manifold.Orientation.homeomorphPreserves_id _⟩
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [Knot.Link.linkingMatrix]
  · simp [Knot.Link.linkingMatrix, h, hs i j h]

end Export

end
