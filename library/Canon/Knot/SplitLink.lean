/-
Split links: links that an isotopy brings into a position where a ball contains some of the
components and misses the others, after Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev
knot invariants, §2.4.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Split links, by isotopy and a ball

A link of `ℝ³` is a split link when it is equivalent to a link some of whose components lie
inside a ball while all the others lie outside it, both kinds of components being present.

## Main definition

* `Knot.Link.IsSplitLink L`: the link `L` of `ℝ³` is a split link.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- The link `L` of `ℝ³` is a split link: it is equivalent to a link `L'` for which there is a
ball `B` such that some of the components of `L'` lie inside `B` and all the remaining components
lie outside `B`, at least one component lying inside and at least one outside.  In full: there
are a link `L'` isotopic to `L`, a centre `p`, a radius `r` and a set `S` of components, neither
empty nor everything, such that every point of every component in `S` is at a distance less than
`r` from `p` and every point of every other component at a distance greater than `r`.

See more: cdm-vassiliev-book p.64
See more: cdm-vassiliev-book p.64
Convention: the ambient space is `ℝ³`; equivalence is isotopy of links (`Knot.Link.IsotopicB`), which keeps the numbers and the orientations of the components, and the property depends on neither; the ball is a round ball, and no component meets its boundary sphere. -/
def IsSplitLink {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (S : Set (Fin n)),
    L.IsotopicB L' ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
      (∀ i ∈ S, ∀ t, dist (L' i t) p < r) ∧ ∀ i ∉ S, ∀ t, r < dist (L' i t) p

end Link

end Knot
