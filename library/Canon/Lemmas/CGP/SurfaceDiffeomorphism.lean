/-
The image of a marked point of a decorated surface under a diffeomorphism.
-/
import Canon.CGP.DecoratedSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images of marked points under diffeomorphisms

A diffeomorphism of closed oriented surfaces carries a framed signed coloured point of the first
surface to one of the second, with the same sign and colour, the framing vector being carried by
the differential.  The existence of mapping cylinders of decorated surfaces
(`CGP.DecoratedCobordism.exists_isMappingCylinder`) is stated with these images.

## Main definitions

* `CGP.MarkedPoint.map f p`: the image of a framed signed coloured point under a diffeomorphism.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace CGP

variable {r : ℕ}

/-- The image of a framed signed coloured point under a diffeomorphism `f` of closed oriented
surfaces: the point `f p.pt`, with the sign and the colour of `p`, framed by the image of the
framing vector under the differential of `f`. -/
def MarkedPoint.map {S S' : ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (p : MarkedPoint r S) : MarkedPoint r S' where
  pt := f p.pt
  positive := p.positive
  vec := mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec
  vec_ne_zero := fun h =>
    p.vec_ne_zero ((f.mfderivToContinuousLinearEquiv (by simp) p.pt).map_eq_zero_iff.1 h)
  colour := p.colour
  degree := p.degree
  hasDegree := p.hasDegree

end CGP
