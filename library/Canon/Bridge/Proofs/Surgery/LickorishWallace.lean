/-
Surgery presentations of integral homology spheres in any universe.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# Surgery presentations of integral homology spheres

## Main results

* `Kirby.exists_isSurgery_of_isIntegralHomologySphere`: an integral homology sphere, in any
  universe, is surgery on a framed link.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

universe u

namespace Kirby

/-- An oriented smooth integral homology sphere, in any universe, is surgery on a framed link in
the sphere, by the theorem of Lickorish and Wallace. -/
theorem exists_isSurgery_of_isIntegralHomologySphere (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      IsSurgery L M o := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  have : ConnectedSpace T.carrier := T.isIntegralHomologySphere.connectedSpace
  obtain ⟨F, N, hF, hTN⟩ := Canon.lickorish_wallace_proved T.toClosedOrientedManifold
  obtain ⟨g, hg⟩ := hTN.symm
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Ψ, hΨ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ g hg
  exact ⟨_, _, ((hF.isSurgery_ofPeriodOne (Equiv.refl _)).of_diffeomorphic
    ⟨Ψ, (Manifold.Orientation.preserves_ofOther_iff N.orientation T.orientation Ψ).2 hΨ⟩
      ).of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩⟩

end Kirby

end
