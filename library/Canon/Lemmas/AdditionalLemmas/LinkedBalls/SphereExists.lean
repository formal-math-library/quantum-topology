/-
Every link in an oriented 3-sphere is the link in the boundary of a 4-ball.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.SphereRegions
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Marked

/-!
# Links in 3-spheres bound linked balls

A link in an oriented 3-manifold diffeomorphic to the 3-sphere, with its orientation, is the link of
a linked ball, whose boundary that 3-manifold is.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_ballLink_of_sphere`: the linked ball of a link in a 3-sphere.
-/

open FoamCat Manifold FurtherTheorems.LinksInSpheres
open scoped ContDiff

namespace AdditionalLemmas.LinkedBalls

/-- **Every link in an oriented 3-sphere is that of a linked ball.** -/
theorem exists_ballLink_of_sphere (K : LinkInSphere) :
    ∃ (X : BallLink) (i : K.sphere.carrier → X.space), IsSphereOf K X i := by
  obtain ⟨P⟩ : Nonempty (Marking K) := inferInstance
  refine ⟨P.ball, P.toBall, P.contMDiff_toBall, P.isBoundary_toBall, ?_⟩
  have hγ (k) : (fun s => P.toBall (P.toDiffeo (Knot.stereoInv (P.link k s)))) = P.ball.link k :=
    funext fun s => by
      rw [Marking.toBall, P.toDiffeo.symm_apply_apply]
      exact UnitBall.retract_stereoInv _
  have hd {k t} (a : ℝ) : tangentMap (𝓡 3) (𝓡∂ 4) P.toBall
      ⟨P.toDiffeo (Knot.stereoInv (P.link k t)), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s => P.toDiffeo (Knot.stereoInv (P.link k s))) t (1 : ℝ)⟩ =
      ⟨P.ball.link k t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (P.ball.link k) t (1 : ℝ)⟩ := by
    have h1 := mfderiv_comp t (P.contMDiff_toBall.mdifferentiableAt (by simp))
      ((P.toDiffeo.contMDiff.comp (Knot.contMDiff_stereoInv.comp
        (P.link.contMDiff k))).mdifferentiableAt (x := t) (by simp))
    rw [← hγ]
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    exact ((mfderiv (𝓡 3) (𝓡∂ 4) P.toBall _).map_smul a _).trans
      (congrArg (a • ·) (DFunLike.congr_fun h1 (1 : ℝ)).symm)
  rw [P.isLinkSeen']
  ext v
  constructor
  · rintro ⟨_, ⟨k, t, a, ha, rfl⟩, rfl⟩
    exact ⟨k, t, a, ha, hd a⟩
  · rintro ⟨k, t, a, ha, rfl⟩
    exact ⟨_, ⟨k, t, a, ha, rfl⟩, hd a⟩

end AdditionalLemmas.LinkedBalls
