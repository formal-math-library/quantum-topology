/-
The handlebody of genus `g` is the product of any disc with `g` holes and the interval.
-/
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.DiscWithHolesType
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarSubset

/-!
# The choice of the holes of a handlebody

`Manifold3.handlebody g` is the product of the interval and one particular disc with `g` round
holes.  Any other disc with `g` holes gives the same space up to homeomorphism.  The holes need not
be round: each is the image of the open unit disc under an open embedding of the plane.

## Main statement

* `Checks.Handlebody.nonempty_homeomorph_prod`
-/

open Manifold3 Metric Set Surface Topology

namespace Checks.Handlebody

/-- Let `P` be a disc with `g` holes: the closed unit disc of the plane without `g` open discs,
whose closures are disjoint and lie in the open unit disc.  The product of `P` and the interval is
homeomorphic to the standard handlebody of genus `g`. -/
theorem nonempty_homeomorph_prod {g : ℕ}
    (D : Fin g → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hD : ∀ i, IsOpenEmbedding (D i)) (hsub : ∀ i, D i '' closedBall 0 1 ⊆ ball 0 1)
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :
    Nonempty (↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, D i '' ball 0 1) × unitInterval
      ≃ₜ handlebody g) := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType (isOfType_closedBall_diff_discs D hD hsub hdisj)
    (isOfType_discWithHoles g)
  exact ⟨(e.prodCongr (Homeomorph.refl _)).trans (handlebodyProd g).symm⟩

end Checks.Handlebody
