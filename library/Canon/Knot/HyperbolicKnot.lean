/-
Hyperbolic knots in the 3-sphere and their hyperbolic volume.
-/
import Canon.Knot.Complement
import Canon.Hyperbolic.Manifold
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Hyperbolic knots in the 3-sphere

A knot `K` in the 3-sphere is hyperbolic when the open 3-manifold `S³ ∖ K` admits a complete
hyperbolic structure of finite volume. The volume of such a structure is an invariant of the
knot, its hyperbolic volume `vol(K)`. Both notions are stated for smooth links with any number of
components in the unit sphere of `ℝ⁴`.

## Main definitions

* `Knot.Link.IsHyperbolicKnot K`: the complement of `K` in the 3-sphere has a complete hyperbolic
  structure of finite volume, given by a group of orientation-preserving isometries.
* `Knot.Link.hyperbolicVolume K`: the hyperbolic volume `vol(K)`, in `[0, ∞]`.
-/

open scoped Manifold ENNReal

namespace Knot

namespace Link

variable {n : ℕ}

/-- The knot `K` in the 3-sphere `S³` is hyperbolic: the open 3-manifold `S³ ∖ K`, the complement
of `K`, admits a hyperbolic structure that is complete and has finite volume.  The structure is a
homeomorphism of the complement onto the orbit space of hyperbolic 3-space by a group of
orientation-preserving isometries that acts freely and properly discontinuously.

See more: murakami-intro-volume-conjecture p.16
See more: murakami-intro-volume-conjecture p.1
See more: kashaev-hyperbolic-volume-conjecture p.2
Convention: S³ = unit sphere in ℝ⁴; knot = smooth one-component link, stated for any number of components; complete hyperbolic structure in quotient form, oriented: a homeomorphism onto H³/Γ, Γ orientation-preserving isometries (Poincaré extensions of Möbius maps) acting freely and properly discontinuously. -/
def IsHyperbolicKnot (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ S : Hyperbolic.CompleteStructure ↥K.complement,
    S.Γ ≤ Hyperbolic.orientationPreserving ∧ S.volume < ⊤

/-- The hyperbolic volume `vol(K)` of a knot `K` in the 3-sphere `S³`: the volume of the
complement `S³ ∖ K` with respect to a complete hyperbolic structure, an element of `[0, ∞]`.
It is finite when `K` is hyperbolic, and it is defined with no choice of a structure, as the
infimum of the volumes of the complete hyperbolic structures on `S³ ∖ K`.

See more: kashaev-hyperbolic-volume-conjecture p.2
Convention: S³ is the unit sphere of ℝ⁴; smooth links with any number of components; the value is the infimum over complete hyperbolic structures on the complement, of equal volume if one has finite volume (Mostow–Prasad, not used), and is ⊤ if the complement has no finite-volume complete hyperbolic structure. -/
noncomputable def hyperbolicVolume
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : ℝ≥0∞ :=
  ⨅ S : Hyperbolic.CompleteStructure ↥K.complement, S.volume

end Link

end Knot
