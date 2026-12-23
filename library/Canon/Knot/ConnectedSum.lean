/-
Connected sum of knots in Euclidean three-space.
-/
import Canon.Knot.Basic
import Canon.Knot.Standard
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Connected sum of knots

The connected sum of two oriented knots is obtained by cutting each knot open at a point and
joining the two loose ends of one to those of the other.  It is an operation on isotopy classes,
and this file presents it as a relation between knots: `Knot.IsConnectedSum K₁ K₂ K` says that
`K` is a connected sum of `K₁` and `K₂`.  Neither the existence of a sum nor its uniqueness up to
isotopy is built into the definition.

The relation is defined through representatives in a standard position, called sum position: the
two summands share the unit circle of the plane `z = 0`, the first one running along its right
half and the second one along its left half, and the sum is what is left of the two knots when
the circle is removed.

## Main definitions

* `Knot.IsRightCapped k`, `Knot.IsLeftCapped k`: a closed curve in `ℝ³` contains the right half,
  or the left half, of the unit circle and is otherwise on the other side of the plane `x = 0`.
* `Knot.IsSumPosition k₁ k₂ k`: three closed curves in `ℝ³` are in sum position.
* `Knot.IsConnectedSum K₁ K₂ K`: the knot `K` is a connected sum of the knots `K₁` and `K₂`.
* `Knot.IsPrime K`: the knot `K` is not a connected sum of two nontrivial knots.
* `Knot.IsIteratedConnectedSum Ps K`: the knot `K` is a connected sum of the knots of the finite
  list `Ps`.

A knot is trivial when it is isotopic to the round circle `Knot.unknot`.
-/

open scoped Manifold

namespace Knot

/-- A curve `k` in `ℝ³` is *right-capped* if it runs along the unit circle
`t ↦ (cos t, sin t, 0)` of the plane `z = 0` at all parameters `t` with `cos t > c`, for some
`c < 0`, and lies in the open half-space `x < 0` at all parameters with `cos t < 0`.  So `k`
contains the right half of the circle, follows the circle a little beyond its two ends, and its
remaining part stays on the left of the plane `x = 0`.  The coordinates of a point `p` are `p 0`,
`p 1`, `p 2`. -/
def IsRightCapped (k : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ c < 0, (∀ t, c < Real.cos t → k t = !₂[Real.cos t, Real.sin t, 0]) ∧
    ∀ t, Real.cos t < 0 → (k t) 0 < 0

/-- A curve `k` in `ℝ³` is *left-capped* if it runs along the unit circle
`t ↦ (cos t, sin t, 0)` of the plane `z = 0` at all parameters `t` with `cos t < c`, for some
`c > 0`, and lies in the open half-space `x > 0` at all parameters with `cos t > 0`.  So `k`
contains the left half of the circle, follows the circle a little beyond its two ends, and its
remaining part stays on the right of the plane `x = 0`. -/
def IsLeftCapped (k : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ c > 0, (∀ t, Real.cos t < c → k t = !₂[Real.cos t, Real.sin t, 0]) ∧
    ∀ t, 0 < Real.cos t → 0 < (k t) 0

/-- Three curves `k₁`, `k₂`, `k` in `ℝ³`, maps of a common parameter `t`, are in *sum position*
if `k₁` is right-capped, `k₂` is left-capped, and `k` follows `k₂` at the parameters with
`cos t ≥ 0` and `k₁` at the parameters with `cos t ≤ 0`.

So `k₁` and `k₂` share the unit circle of the plane `z = 0`, of which `k₁` contains the right
half and `k₂` the left half, and `k` is made of the part of `k₂` on the right of the plane `x = 0`
and the part of `k₁` on its left, which meet at the two points `(0, ±1, 0)`.  Near these two
points the three curves coincide with the circle. -/
def IsSumPosition (k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsRightCapped k₁ ∧ IsLeftCapped k₂ ∧ (∀ t, 0 ≤ Real.cos t → k t = k₂ t) ∧
    ∀ t, Real.cos t ≤ 0 → k t = k₁ t

/-- The knot `K` is a *connected sum* of the knots `K₁` and `K₂`.  Here a knot is a parametrized
knot in `ℝ³`, which stands for an oriented knot, and the relation only depends on the isotopy
classes: it asks for knots `k₁`, `k₂`, `k`, isotopic to `K₁`, `K₂`, `K`, that are in sum position.
There `k₁` and `k₂` each contain half of the unit circle of the plane `z = 0`, these two arcs are
cut out, and `k` joins the remaining part of `k₁` to the remaining part of `k₂`.  The three knots
are parametrized together, so the orientations of the summands are those induced by the sum.

This is a relation.  That any two knots have a connected sum, and that it is unique up to
isotopy, are statements about it and are not part of the definition.

See more: cdm-vassiliev-book p.25
Convention: a sum is read off a knot cut by the plane `x = 0` in two points: up to isotopy, its left part closed by the right half of the circle `(cos t, sin t, 0)` is the first summand, its right part closed by the left half is the second; knots are parametrized, hence oriented, and the orientations match. -/
def IsConnectedSum
    (K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    k₁.IsotopicB K₁ ∧ k₂.IsotopicB K₂ ∧ k.IsotopicB K ∧ IsSumPosition (k₁ 0) (k₂ 0) (k 0)

/-- A knot `K` in `ℝ³` is *prime* if it is not a connected sum of two nontrivial knots: whenever
`K` is a connected sum of knots `K₁` and `K₂`, one of the two is trivial, that is, isotopic to the
round circle `Knot.unknot`.

Nothing is asked of `K` itself.  That the trivial knot is prime in this sense, and that nontrivial
prime knots exist, are theorems about connected sums, not parts of the definition.

See more: cdm-vassiliev-book p.25
Convention: as in the source, a trivial knot is not excluded by the definition; a statement about nontrivial prime knots says so. -/
def IsPrime (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∀ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    IsConnectedSum K₁ K₂ K → K₁.IsotopicB unknot ∨ K₂.IsotopicB unknot

/-- The knot `K` is a *connected sum of the knots of the list* `Ps = [P₁, …, Pₘ]`, written
`P₁ # ⋯ # Pₘ` in the sources, with any number `m ≥ 0` of summands:

* for the empty list, `K` is trivial, that is, isotopic to `Knot.unknot`;
* for a list with one entry `P`, `K` is isotopic to `P`;
* for a list `P :: Q :: Ps` with at least two entries, `K` is a connected sum of `P` and of some
  knot that is a connected sum of the knots of the shorter list `Q :: Ps`.

Like `Knot.IsConnectedSum` this is a relation, invariant under isotopy of `K`.

See more: cdm-vassiliev-book p.25
See more: murakami-murakami-colored-jones-volume p.15
Convention: the sum of several knots is bracketed from the right, `P₁ # (P₂ # (⋯ # Pₘ))`; the sum of no knots is the trivial knot and the sum of one knot is that knot. -/
def IsIteratedConnectedSum :
    List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Prop
  | [], K => K.IsotopicB unknot
  | [P], K => K.IsotopicB P
  | P :: Q :: Ps, K => ∃ K', IsIteratedConnectedSum (Q :: Ps) K' ∧ IsConnectedSum P K' K

end Knot
