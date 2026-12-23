/-
Admissible framed links: algebraically split framed links with framings `±1`.
-/
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber

/-!
# Admissible framed links

A framed link in the 3-sphere is admissible when it is algebraically split, any two different
components having linking number `0`, and every component has framing `1` or `-1`.  Its linking
matrix is then diagonal with entries `±1`.  Admissible framed links are the surgery
presentations used for integral homology spheres: the algebraically split `±1`-framed ones.

## Main definition

* `DehnSurgery.IsAdmissible L`: the framed link `L` in the 3-sphere is admissible.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

variable {n : ℕ}

/-- An admissible framed link: the framed link `L` in the 3-sphere is algebraically split, that
is, any two different components of `L` have linking number `0`
(`Knot.Link.sphereLinkingNumber`), and every component of `L` has framing `1` or `-1`.

See more: habiro-unified-wrt p.34
See more: habiro-le-unified-simple-lie p.10
See more: habiro-le-unified-simple-lie p.22
See more: habiro-unified-wrt p.34
See more: habiro-le-unified-simple-lie p.10 -/
def IsAdmissible
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  (∀ i j, i ≠ j → L.toLink.sphereLinkingNumber i j = 0) ∧
    ∀ i, L.framing i = 1 ∨ L.framing i = -1

end DehnSurgery
