/-
The spaces of the SO(3) theory over the ring of its integers with the prime inverted.
-/
import Canon.WRT.IntegralLattice

/-!
# The spaces of the `SO(3)` theory over `O_p[1/p]`

The spaces `V_p` of the `SO(3)` theory at an odd prime `p` are free modules over the ring `O_p[1/p]`
of `p`-integers of a cyclotomic field, because the invariants of closed 3-manifolds lie in this
ring.  Here this module is the one that the vectors of the 3-manifolds span inside the complex
space, as the form over the field of fractions is.

## Main definitions

* `FurtherNotions.GilmerMasbaum.localizedRing p A`: the ring `O_p[1/p]`.
* `FurtherNotions.GilmerMasbaum.localizedForm p A P`: the module `V_p` over this ring of a surface with
  coloured banded points.
-/

open BordismB WRT

noncomputable section

namespace FurtherNotions.GilmerMasbaum

/-- The ring `O_p[1/p]` inside the complex numbers: the ring `O_p` of the integral `SO(3)` theory
with the inverse of `p` adjoined.

See more: gilmer-masbaum-integral-lattices-tqft p.2
See more: gilmer-masbaum-integral-lattices-tqft p.5
Convention: `O_p` is `WRT.integralRing`; at `p = 0`, outside the source, `0⁻¹ = 0` adds nothing. -/
def localizedRing (p : ℕ) (A : ℂˣ) : Subring ℂ :=
  Subring.closure (insert (p : ℂ)⁻¹ (integralRing p A))

/-- The module `V_p` over `O_p[1/p]` of a surface with the coloured banded points `P`: the
`O_p[1/p]`-submodule of the complex space spanned by the vectors of all the compact oriented
3-manifolds with boundary the surface, with weights and with banded tangles meeting the boundary in
the points. It is the module that the universal construction gives over this ring:
`Checks.CoefficientRings.exists_linearEquiv_localizedForm`.

See more: gilmer-masbaum-integral-lattices-tqft p.2
See more: gilmer-masbaum-integral-lattices-tqft p.6
Convention: the theory of the library has complex scalars; a combination over `O_p[1/p]` of 3-manifolds is zero in `V_p` over this ring exactly if it is zero over `ℂ`, so `V_p` is the span of their vectors. -/
def localizedForm (p : ℕ) (A : ℂˣ) {S : ExtendedSurface} (P : BandedPoints S) :
    Submodule (localizedRing p A) (PointStateSpace p A P) :=
  Submodule.span (localizedRing p A) (Set.range (PointStateSpace.mk p A (P := P)))

end FurtherNotions.GilmerMasbaum
