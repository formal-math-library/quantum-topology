/-
The split union of two links of Euclidean three-space, after Chmutov, Duzhin and Mostovoy,
Introduction to Vassiliev knot invariants, §2.7.4.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The split union of two links

The split union `L₁ ⊔ L₂` of two links of `ℝ³` is the link made of a copy of `L₁` and a copy of
`L₂` that lie in two disjoint balls.

## Main definition

* `Knot.Link.IsSplitUnion L₁ L₂ L`: the link `L` of `ℝ³` is a split union of the links `L₁` and
  `L₂`.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- The link `L` of `ℝ³`, with `m + n` components, is a split union `L₁ ⊔ L₂` of the links `L₁`,
with `m` components, and `L₂`, with `n` components: it is equivalent to a link `L'` that is the
union of a copy of `L₁` and a copy of `L₂` lying in two balls without common points.  In full:
there are a link `L'` isotopic to `L` and two disjoint closed balls `B₁` and `B₂` such that the
first `m` components of `L'` form a link isotopic to `L₁` and lie in `B₁`, and the last `n`
components of `L'` form a link isotopic to `L₂` and lie in `B₂`.

See more: cdm-vassiliev-book p.59
See more: cdm-vassiliev-book p.59
Convention: the ambient space is `ℝ³`; the positions of the two links and of their union are taken up to isotopy of links (`Knot.Link.IsotopicB`), which keeps the numbers and the orientations of the components; the components of `L₁` are numbered before those of `L₂`; the balls are round closed balls. -/
def IsSplitUnion {m n : ℕ}
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)) : Prop :=
  ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n))
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ),
    L.IsotopicB L' ∧ Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂) ∧
      ((L'.sublink (Fin.castAddEmb n)).IsotopicB L₁ ∧
        ∀ i t, L' (Fin.castAdd n i) t ∈ Metric.closedBall p₁ r₁) ∧
      (L'.sublink (Fin.natAddEmb m)).IsotopicB L₂ ∧
        ∀ j t, L' (Fin.natAdd m j) t ∈ Metric.closedBall p₂ r₂

end Link

end Knot
