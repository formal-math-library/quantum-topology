/-
Ambient equivalences of knots and links, as relations between subsets of a space.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Coarse equivalence and ambient isotopy of knots and links

A knot or link is often identified with its image, a subset of the ambient space (the `3`-sphere,
Euclidean `3`-space, or a general `3`-manifold). This file defines the two ambient relations that
the literature uses on such subsets:

* `Knot.CoarseEquivalent L₁ L₂`: some self-homeomorphism of the ambient space maps `L₁` onto `L₂`;
* `Knot.AmbientIsotopic K₁ K₂`: such a homeomorphism can be reached from the identity through a
  continuous family of self-homeomorphisms.

Both are stated for subsets of an arbitrary topological space; nothing is assumed of the subsets.
-/

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- Two subsets `L₁`, `L₂` of a space `M` (in the source: two links in a closed oriented
`3`-manifold) are *coarsely equivalent* if some homeomorphism of `M` onto itself maps `L₁` onto
`L₂`. The homeomorphism is not asked to preserve an orientation, nor to be isotopic to the
identity.

See more: kegel-legendrian-knot-complement p.3
Convention: the ambient space is any topological space and the two subsets are arbitrary; in the source they are links in a closed oriented 3-manifold. -/
def CoarseEquivalent (L₁ L₂ : Set M) : Prop :=
  ∃ f : M ≃ₜ M, f '' L₁ = L₂

/-- Two subsets `K₁`, `K₂` of a space `M` (in the sources: knots or links in `ℝ³` or `S³`) are
*ambient isotopic* if there is a homotopy `h t : M → M`, `0 ≤ t ≤ 1`, such that `h 0` is the
identity, each `h t` is a homeomorphism, and `h 1` maps `K₁` onto `K₂`.

See more: hass-lagarias-pippenger-complexity p.7
See more: purcell-hyperbolic-knot-theory p.14
Convention: as in the first source, the homotopy is only continuous (the second source says piecewise linear or smooth) and `h 0` is the identity (the second source asks `h 0 '' K₁ = K₁`, an equivalent condition); the ambient space and the two subsets are arbitrary. -/
def AmbientIsotopic (K₁ K₂ : Set M) : Prop :=
  ∃ h : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => h p.1 p.2) ∧
    h 0 = Homeomorph.refl M ∧ h 1 '' K₁ = K₂

end Knot
