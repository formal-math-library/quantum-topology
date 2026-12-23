/-
Seifert links and key-chain links in the 3-sphere, as subsets.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

/-!
# Links of fibres in the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`: a point `x = (x₀, x₁, x₂, x₃)` has the complex
coordinates `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`.  This file gives, as subsets of the 3-sphere,
the links that are unions of fibres of a Seifert fibration of the sphere, and the key-chain
links.

* `Knot.seifertLink p q X`: the set `S(p, q | X)` of the points with `z₁ ^ p = z₂ ^ q`, read as
  the mirror image when `p` and `q` have opposite signs, together with the circle `z₂ = 0` if
  `0 ∈ X` and the circle `z₁ = 0` if `1 ∈ X`.
* `Knot.keyChainLink n`: the circle `z₁ = 0` together with `n` circles that go once around it.
-/

namespace Knot

/-- The subset `S(p, q | X)` of the 3-sphere, for integers `p`, `q` and a subset `X` of `{0, 1}`:
the union of

* the set of the points `(z₁, z₂)` of the unit sphere of `ℂ² = ℝ⁴` with `z₁ ^ p = z₂ ^ q`, the
  integer powers, if `p q ≥ 0`, and with `z₁ ^ |p| = (conj z₂) ^ |q|`, the mirror image of the set
  of `(|p|, |q|)`, if `p q < 0`;
* the circle `z₂ = 0`, if `0 ∈ X`;
* the circle `z₁ = 0`, if `1 ∈ X`.

The elements `0` and `1` of `X` stand for the two marks `∗₁` and `∗₂` of the source.  For non-zero
`p` and `q` the three sets are disjoint, and the first one is a union of `gcd(p, q)` circles on
the torus `|z₁| ^ |p| = |z₂| ^ |q|`.  For coprime `p`, `q` of any signs it is ambient isotopic to
the curve `z ↦ (z ^ q, z ^ p)/√2`, `|z| = 1`, by which the source parametrises it, so that it is
the torus knot `T(p, q)` and its mirror image is `T(p, -q)`.  With integer powers the equation
has no solution on the sphere at all when `p` and `q` have opposite signs, which is why that
case is given by the mirror image.  The source asks for `p ≠ 0` and `q ≠ 0`; the formula is kept
for all integers, and for `p = 0` or `q = 0` the first set is not a link (it is finite, or the
whole sphere when `p = q = 0`).

See more: budney-jsj-knot-complements p.8
See more: budney-jsj-knot-complements p.10
Convention: S₁ is the printed set z₁^p = z₂^q for pq > 0, also for pq = 0, outside the domain; for pq < 0 that has no point, against the page's torus knots (z^q, z^p)/√2, so it is the mirror set z₁^|p| = (conj z₂)^|q|, conj being inverse on S¹; z₁ = x₀+ix₁, z₂ = x₂+ix₃; 0, 1 ∈ X are ∗₁, ∗₂. -/
def seifertLink (p q : ℤ) (X : Set (Fin 2)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | if 0 ≤ p * q then (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q
      else (⟨x.1 0, x.1 1⟩ : ℂ) ^ p.natAbs = starRingEnd ℂ ⟨x.1 2, x.1 3⟩ ^ q.natAbs} ∪
    {x | 0 ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | 1 ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0}

/-- The key-chain link with `n` keys, as a subset of the 3-sphere (the unit sphere of
`ℝ⁴ = ℂ²`, with `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`): the great circle `z₁ = 0`, the ring,
together with the `n` circles `z₂ = j / (j + 1)`, `j = 0, …, n - 1`, the keys.  It has `n + 1`
components; every key goes once around the ring, and two keys are not linked with each other.
For `n = 0` it is an unknot, and for `n = 1` it is the Hopf link formed by the circles `z₁ = 0`
and `z₂ = 0`.

See more: budney-jsj-knot-complements p.8
Convention: unoriented, as a subset of the unit sphere of ℝ⁴; an explicit model, a ring and n keys as in the source's figure, the standard form of the connected sum of n Hopf links; n counts the keys, so n + 1 components; n = 0, outside the source's range, is the ring alone, an unknot. -/
def keyChainLink (n : ℕ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | ∃ j < n, x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0}

end Knot
