/-
Equivalence of links in the 3-sphere under orientation-preserving homeomorphisms.
-/
import Canon.Knot.Sphere
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Hom.Basic

/-!
# Links up to orientation-preserving homeomorphisms of the 3-sphere

The classical classification theorems of knot theory count two links of the 3-sphere as the same
when a self-homeomorphism of the sphere that preserves its orientation carries one onto the other.
Mirror images are thereby kept apart.

## Main definitions

* `Knot.OrientationPreservingEquivalent L L'`: the relation for unoriented links, given as subsets
  of the sphere.
* `Knot.OrientedLinkEquivalent K K'`: the relation for smooth oriented links with unnumbered
  components, in which the direction of each component is part of the link.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The self-homeomorphism `g` of the 3-sphere preserves its orientation: as a map of the whole
sphere to itself it has local degree one everywhere (`Sphere.IsOrientationPreserving`). -/
def PreservesSphereOrientation
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  Sphere.IsOrientationPreserving
    (fun x : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
      (⟨g x, trivial⟩ : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))

/-- Two subsets `L`, `L'` of the 3-sphere (the images of two unoriented links) are *equivalent* if
a homeomorphism of the sphere onto itself that preserves its orientation maps `L` onto `L'`.

See more: standard textbooks
Convention: preserving the orientation of the sphere means local degree one everywhere (`Sphere.IsOrientationPreserving`); nothing is asked of the two subsets, so no tameness is built in. -/
def OrientationPreservingEquivalent
    (L L' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    PreservesSphereOrientation g ∧
      g '' L = L'

variable {l l' : ℕ}

/-- *Equivalence of oriented links with unnumbered components*, the relation of Schubert's oriented
classification.  An oriented link is a link together with a direction of each component; here `K`
and `K'` are smooth embeddings of `l` and of `l'` circles, each run in its direction.  They are
equivalent when an orientation-preserving homeomorphism `g` of the sphere maps `K` onto `K'` and
the direction of every component to the direction of its image: there are a bijection `σ` from the
indices of the components of `K` to those of `K'` and, for each component, an increasing bijection
`θ i` of the line commuting with the translation by `2π`, such that `g (K i t) = K' (σ i) (θ i t)`.
So equivalent links have equally many components, and these are matched in some order; forgetting
the directions gives back `Knot.OrientationPreservingEquivalent` of the point sets.

Two orientations are in play, that of the sphere and that of each component, and `g` respects
both.  For unoriented links only the first exists: "oriented equivalence" of such links, as
opposed to coarse equivalence, is `Knot.OrientationPreservingEquivalent`, a weaker relation on
oriented links.  For a knot the present relation is the ambient equivalence of oriented knots,
where the map of the circle preserves orientation as well as the map of the space.

See more: budney-jsj-knot-complements p.3
See more: standard textbooks
Original citation: Schubert, Knoten mit zwei Brücken.
See more: Kauffman and Lambropoulou, On the classification of rational knots, arXiv:math/0212011,
Theorem 3 and Section 6 (after Schubert, 1956)
Original citation: Burde, Zieschang, Knots.
See more: Kauffman and Lambropoulou, On the classification of rational knots, arXiv:math/0212011,
Theorem 3 and Section 6
Convention: the map also carries each component's direction (set-wise equality is the weaker `OrientationPreservingEquivalent`); sources differ: as in Schubert 1956 and Burde–Zieschang ch. 12, an orientation-preserving homeomorphism, not a diffeomorphism or smooth isotopy; components unnumbered, parameters free. -/
def OrientedLinkEquivalent
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l') : Prop :=
  ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (σ : Fin l ≃ Fin l') (θ : Fin l → ℝ ≃o ℝ),
    PreservesSphereOrientation g ∧
      (∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
      ∀ i t, g (K i t) = K' (σ i) (θ i t)

end Knot
