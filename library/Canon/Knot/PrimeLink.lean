/-
Connected sum decompositions of links, and prime links.
-/
import Canon.Knot.ConnectedSum
import Canon.Knot.Sphere
import Canon.Knot.Standard

/-!
# Connected sums of links and prime links

A link is a connected sum of two links when a sphere that meets it in two points cuts it into
the two summands: the part of the link on each side of the sphere, closed by an arc, is one of
them.  Only one component of the link crosses the sphere; every other component lies on one of
the two sides and belongs to the summand of that side.

As for knots, the decompositions are presented in `ℝ³` with the plane `x = 0` as the sphere, on
top of the sum position `Knot.IsSumPosition` of three closed curves.  A link of the 3-sphere is
decomposed through the links of `ℝ³` that represent it (`Knot.Link.toSphere`).

## Main definitions

* `Knot.Link.IsConnectedSum L₁ L₂ L`: the link `L` of `ℝ³` is a connected sum of the links `L₁`
  and `L₂`.  This is a relation; the three links may have any numbers of components.
* `Knot.Link.IsPrime L`: the link `L` of the 3-sphere is prime.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

variable {n₁ n₂ n : ℕ}

/-- The link `L` is a *connected sum* of the links `L₁` and `L₂`: the three links of `ℝ³` are
isotopic to links `l₁`, `l₂`, `l` placed as follows with respect to the plane `x = 0`.

* One component of each, say `l₁ i₁`, `l₂ i₂` and `l i`, are in sum position
  (`Knot.IsSumPosition`): `l₁ i₁` contains the right half and `l₂ i₂` the left half of the unit
  circle of the plane `z = 0`, the rest of each lies on its own side of the plane `x = 0`, and
  `l i` is made of the part of `l₁ i₁` in `x ≤ 0` and the part of `l₂ i₂` in `x ≥ 0`.
* Every other component of `l₁` lies in the open half-space `x < 0` and is a component of `l`;
  every other component of `l₂` lies in the open half-space `x > 0` and is a component of `l`.
* The link `l` has no further component.

So the plane, completed by the point at infinity, is a sphere that meets `l` in two points and
cuts it into `l₁` and `l₂`.  Components keep their orientations; for knots this is the relation
`Knot.IsConnectedSum`.  Neither the existence of a sum of two given links along given components
nor its uniqueness is part of the definition.

See more: kindred-geometric-flyping p.4
See more: cdm-vassiliev-book p.25
Convention: the decomposing sphere is the plane `x = 0` of `ℝ³`, the first summand on the side `x ≤ 0`; the links are taken up to isotopy, so this position is no restriction. -/
def IsConnectedSum (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
    (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
    (l₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂)
    (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i₁ : Fin n₁) (i₂ : Fin n₂) (i : Fin n),
    l₁.IsotopicB L₁ ∧ l₂.IsotopicB L₂ ∧ l.IsotopicB L ∧ IsSumPosition (l₁ i₁) (l₂ i₂) (l i) ∧
      (∀ j, j ≠ i₁ → (∀ t, (l₁ j t) 0 < 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₁ j) ∧
      (∀ j, j ≠ i₂ → (∀ t, 0 < (l₂ j t) 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₂ j) ∧
      ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ l₁ j = l j') ∨ ∃ j, j ≠ i₂ ∧ l₂ j = l j'

/-- A link `L` of the 3-sphere is *prime* if

* it is not a trivial link with one or two components, and
* whenever a link of `ℝ³` that represents `L` in `S³ = ℝ³ ∪ {∞}` is a connected sum of two links
  `L₁` and `L₂`, one of `L₁`, `L₂` is an unknot, that is, a trivial link with one component.

Links are not oriented here and their components are not numbered, so `L` is compared with its
representatives, and with the trivial links, up to `Knot.Link.UnorientedEquivalent`.  The second
condition concerns every decomposition, along any component: the trivial link with three
components is the sum of two trivial links with two components, so it is not prime.  A link
without components is neither of the two excluded links and has no decomposition, as a
decomposition runs through a component: the empty link is prime.

See more: kindred-geometric-flyping p.4
Convention: a link of the sphere is decomposed through its representatives in `ℝ³`, the complement of a point; a link without components is prime, being no trivial link with one or two components and having no decomposition. -/
def IsPrime (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ¬(1 ≤ n ∧ n ≤ 2 ∧ L.UnorientedEquivalent (trivialLink n).toSphere) ∧
    ∀ (n₁ n₂ : ℕ) (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
      (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂)
      (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      l.toSphere.UnorientedEquivalent L → L₁.IsConnectedSum L₂ l →
        (n₁ = 1 ∧ L₁.UnorientedEquivalent (trivialLink n₁)) ∨
          (n₂ = 1 ∧ L₂.UnorientedEquivalent (trivialLink n₂))

end Link

end Knot
