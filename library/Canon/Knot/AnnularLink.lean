/-
Links in the thickened annulus and their isotopy.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Annular links

The thickened annulus `A × I` is realised in `ℝ³`: the annulus `A` consists of the points of the
plane at distance between `1` and `2` from the origin and the interval `I = [0, 1]` is the range
of the height.  An annular link is a link in the interior of `A × I`; two of them are annularly
isotopic when they can be joined by a smooth family of links that stay in this interior.

## Main definitions

* `Knot.thickenedAnnulus`: the interior of `A × I` as an open subset of `ℝ³`.
* `Knot.Link.IsAnnular`: a link lies in the interior of `A × I`.
* `Knot.Link.AnnularIsotopic`: isotopy of oriented annular links.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The interior of the thickened annulus `A × I` in `ℝ³`: the points `(x, y, z)` with
`1 < x² + y² < 4` and `0 < z < 1`. -/
def thickenedAnnulus : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (1 < p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 < 4) ∧ 0 < p 2 ∧ p 2 < 1}

namespace Link

variable {n : ℕ}

/-- A link in `ℝ³` is an annular link if all its points lie in the interior of the thickened
annulus `A × I`, where `A` is the round annulus of radii `1` and `2` about the origin of the plane
and `I = [0, 1]` is the range of the third coordinate.

See more: glw-annular-khovanov-homology p.8
See more: aps-categorification-kauffman-bracket p.4
Convention: the thickened annulus is embedded in ℝ³ as in the source, `1 ≤ r ≤ 2`, `0 ≤ z ≤ 1`; a link is smooth, parametrized, with numbered components, and lies in the interior; it may be empty. -/
def IsAnnular (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i t, L i t ∈ thickenedAnnulus

/-- Two oriented annular links are annularly isotopic: after a renumbering of the components, a
smooth family of links, every one of which lies in the interior of `A × I`, leads from the first
to the second.  The directions of the components are kept.

See more: glw-annular-khovanov-homology p.8
See more: aps-categorification-kauffman-bracket p.8
Convention: an isotopy is a smooth family of links in the interior of A × I; the restriction of a smooth ambient isotopy of A × I to the link is such a family, and by isotopy extension, whose proof is not part of this definition, each such family arises in this way; components are unnumbered. -/
def AnnularIsotopic (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
      F 0 = L.reindex σ ∧ F 1 = L' ∧ ∀ u, (F u).IsAnnular

end Link

end Knot
