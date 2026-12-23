/-
Isomorphisms onto an oriented cylinder which agree up to segments.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.Unoriented.CylinderSegments

/-!
# Isomorphisms onto oriented cylinders which keep the segments

Whether two isomorphisms of oriented bordisms have one class is decided on the bordisms under
them, so the criterion by segments for isomorphisms onto a cylinder holds for oriented ones.

## Main results

* `BordismB.ofDiffeo_eq_of_segments`: two isomorphisms onto a cylinder read through an
  orientation-preserving diffeomorphism which send each point to points of one segment have the
  same class.
-/

open scoped Manifold ContDiff
open Set

namespace BordismB

open TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Two isomorphisms onto the oriented cylinder over `M` read through an orientation-preserving
diffeomorphism have the same class if they send every point to points of one segment. -/
theorem ofDiffeo_eq_of_segments {S : BordismB M N} {χ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    {hχ : M.orientation.Preserves N.orientation χ}
    (p p' : CollarDiffeo S (BordismB.ofDiffeo χ hχ))
    (h : ∀ c, (cylinderDiffeomorph M (p' c)).2 = (cylinderDiffeomorph M (p c)).2) :
    Class.ofDiffeo p' = Class.ofDiffeo p :=
  Class.ofDiffeo_eq_of_forget (Unoriented.BordismB.ofDiffeo_eq_of_segments (χ := χ)
    (S := S.forget) p.forget p'.forget h)

end BordismB
