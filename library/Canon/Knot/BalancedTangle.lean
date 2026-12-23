/-
Balanced tangles in the cylinder over the disc, braids among them, and their isotopies.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Balanced tangles in `D × I`

The cylinder `D × I` over the closed unit disc `D` of the plane is the set of the pairs `(z, t)`
of a complex number `z` with `‖z‖ ≤ 1` and a height `t ∈ [0, 1]`.  A balanced tangle on `n`
strands is a properly embedded compact one-dimensional submanifold that has `n` end points in the
interior of each of the discs `D × {0}` and `D × {1}`.

## Main definitions

* `Knot.BalancedTangle n c`: the balanced tangles of `n` arcs and `c` closed components.
* `Knot.BalancedTangle.IsBraid`: every level meets the tangle transversally in `n` points.
* `Knot.BalancedTangle.IsUpwardOriented`: the arcs enter at the bottom and leave at the top.
* `Knot.BalancedTangle.HasMatchedEnds`: the end points at the top are over those at the bottom.
* `Knot.BalancedTangle.Isotopic`: isotopy through tangles, in which the ends may move and keep
  their order.
* `Knot.BalancedTangle.IsotopicRelBoundary`: ambient isotopy fixing the boundary pointwise.
-/

open Set Metric
open scoped ContDiff

namespace Knot

/-- The cylinder `D × I` over the closed unit disc. -/
def cylinder : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc 0 1

/-- The interior of the cylinder `D × I`. -/
def openCylinder : Set (ℂ × ℝ) := ball 0 1 ×ˢ Ioo 0 1

/-- The two open end discs `int D × {0}` and `int D × {1}` of the cylinder. -/
def endDiscs : Set (ℂ × ℝ) := ball 0 1 ×ˢ {0, 1}

/-- The order of the points of the plane from left to right: `z` comes before `w` if its real part
is smaller or, where the real parts agree, if its imaginary part is smaller. -/
def Precedes (z w : ℂ) : Prop :=
  z.re < w.re ∨ z.re = w.re ∧ z.im < w.im

/-- A balanced tangle on `n` strands in `D × I` with `c` closed components: a compact
one-dimensional submanifold, properly and smoothly embedded, whose boundary consists of `n` points
in the interior of `D × {0}` and `n` points in the interior of `D × {1}`.

It is given by parametrisations of its components: `n` arcs, the images of `[0, 1]` under the
maps `arc i`, and `c` circles, the images of the maps `circle j` of period `1`.  They are
immersions, injective and disjoint; the ends of the arcs lie in the open end discs, where the
arcs are transverse to the discs, and all other points lie in the open cylinder.  As there are
`2 n` ends, `n` of them at the bottom leave `n` for the top.  An arc may have both ends in one
disc.

See more: grigsby-ni-sutured-khovanov-homology p.4
Convention: admissible, so no end on the sutures; D the closed unit disc of ℂ, ends anywhere in its interior, not only on the real axis; properly embedded includes transversality at the ends; components are parametrised, of an arc only the parameters from 0 to 1 matter; n = 0 and closed components are allowed. -/
structure BalancedTangle (n c : ℕ) where
  /-- The arcs; only the restriction of `arc i` to `[0, 1]` matters. -/
  arc : Fin n → ℝ → ℂ × ℝ
  /-- The closed components, as maps of period `1`. -/
  circle : Fin c → ℝ → ℂ × ℝ
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Function.Periodic (circle j) 1
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (circle j) t ≠ 0
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    arc i t = arc i' t' → i = i' ∧ t = t'
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    circle j t = circle j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', arc i t ≠ circle j t'
  arc_mem_openCylinder : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ openCylinder
  circle_mem_openCylinder : ∀ j t, circle j t ∈ openCylinder
  arc_zero_mem : ∀ i, arc i 0 ∈ endDiscs
  arc_one_mem : ∀ i, arc i 1 ∈ endDiscs
  arc_zero_transverse : ∀ i, (deriv (arc i) 0).2 ≠ 0
  arc_one_transverse : ∀ i, (deriv (arc i) 1).2 ≠ 0
  balanced : {p : Fin n × Bool | (arc p.1 (bif p.2 then 1 else 0)).2 = 0}.ncard = n

namespace BalancedTangle

variable {n c : ℕ}

/-- The points of a tangle: the union of its arcs and of its closed components. -/
def carrier (T : BalancedTangle n c) : Set (ℂ × ℝ) :=
  (⋃ i, T.arc i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (T.circle j)

/-- A balanced tangle on `n` strands is a braid if every level `D × {u}`, `0 ≤ u ≤ 1`, meets it
transversally and in exactly `n` points.  Equivalently it consists of arcs alone and the height
is monotone along each of them, without critical points.

See more: standard textbooks
Convention: transversally means that the velocity at each meeting is not horizontal; the end levels u = 0 and u = 1 are included; the braid need not have matching ends. -/
def IsBraid (T : BalancedTangle n c) : Prop :=
  (∀ u ∈ Icc (0 : ℝ) 1, {p ∈ T.carrier | p.2 = u}.encard = n) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2 ≠ 0) ∧
    ∀ j t, (deriv (T.circle j) t).2 ≠ 0

/-- The directions of the parametrisations orient `T` upwards: it enters the cylinder at each of
its bottom end points and leaves it at each of its top ones, so that every arc starts at height
`0` and ends at height `1`.  The closed components may run either way.

See more: standard textbooks
Convention: the special orientation of the tangles with closures running once around per strand, not the general oriented tangle, whose arcs may run down or return; the orientation is given by the parametrisations. -/
def IsUpwardOriented (T : BalancedTangle n c) : Prop :=
  ∀ i, (T.arc i 0).2 = 0 ∧ (T.arc i 1).2 = 1

/-- The end points at the top lie exactly over those at the bottom, so that the boundary of the
tangle is `(P × {0}) ∪ (P × {1})` for one set `P` of points of the open disc.

See more: standard textbooks
Convention: equality of the bottom and top sets of end points, with no order or pairing along the arcs asked. -/
def HasMatchedEnds (T : BalancedTangle n c) : Prop :=
  ∀ z : ℂ, (z, 0) ∈ T.carrier ↔ (z, 1) ∈ T.carrier

/-- Throughout the family `F` of balanced tangles the end points in each of the two end discs keep
their order from left to right. -/
def KeepsEndOrder (F : ℝ → BalancedTangle n c) : Prop :=
  ∀ u v, ∀ i j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
    ((F u).arc i s).2 = ((F u).arc j t).2 →
      Precedes ((F u).arc i s).1 ((F u).arc j t).1 → Precedes ((F v).arc i s).1 ((F v).arc j t).1

/-- `T'` is the end of a deformation of `T`: a smooth one-parameter family of balanced tangles,
in which the end points keep their order, runs from a parametrisation of `T` to a parametrisation
of `T'`. -/
def IsDeformation (T T' : BalancedTangle n c) : Prop :=
  ∃ F : ℝ → BalancedTangle n c,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) ∧
    (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) ∧
    (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier ∧ KeepsEndOrder F

/-- Isotopy of balanced tangles, as unoriented submanifolds, through balanced tangles.  The end
points may move, each in the interior of its disc, but those of one disc keep their order from left
to right, so that they do not turn around each other: a half twist of two strands is not isotopic to
vertical strands, `Knot.BalancedTangle.BalancedTangleSanity.crossing_not_isotopic_vertical`.

For tangles with their ends on the real axis, as in the source, this is isotopy through such
tangles, `Knot.BalancedTangle.BalancedTangleSanity.isotopic_iff_realIsotopic`.  For tangles with the
same ends it is isotopy of `D × I` relative to the boundary,
`RefinedNotions.BalancedTangle.isotopicRelBoundary_iff`.  Without the condition on the order more
tangles would be isotopic to each other, but none more to a braid,
`Knot.BalancedTangle.BalancedTangleSanity.isotopic_braid_tfae`.

See more: grigsby-ni-sutured-khovanov-homology p.4
Convention: ends lie anywhere in the open discs, not only on the real axis, ordered by real and then by imaginary part; an isotopy is a smooth family of parametrised tangles, or a chain of such families and their reverses; only sets of points are compared, so numbers, parameters and directions are forgotten. -/
def Isotopic (T T' : BalancedTangle n c) : Prop :=
  Relation.EqvGen IsDeformation T T'

/-- The map `h` restricts to a diffeomorphism of the cylinder `D × I` onto itself: it is smooth
on the cylinder and maps it into itself, and has an inverse there with the same properties. -/
def IsCylinderDiffeomorphism (h : ℂ × ℝ → ℂ × ℝ) : Prop :=
  ContDiffOn ℝ ∞ h cylinder ∧ MapsTo h cylinder cylinder ∧
    ∃ g : ℂ × ℝ → ℂ × ℝ,
      ContDiffOn ℝ ∞ g cylinder ∧ MapsTo g cylinder cylinder ∧ InvOn g h cylinder cylinder

/-- Two balanced tangles are isotopic relative to the boundary: a smooth isotopy `h_u`,
`0 ≤ u ≤ 1`, of `D × I`, which starts at the identity and fixes `∂(D × I)` pointwise at all
times, ends at a diffeomorphism that carries the first tangle onto the second.

See more: standard textbooks
Convention: isotopy of D × I fixing its boundary pointwise; smoothness up to the boundary and the corners is smoothness within the closed sets; the tangles are compared as sets, which keeps the directions of arcs as the ends are fixed. -/
def IsotopicRelBoundary (T T' : BalancedTangle n c) : Prop :=
  ∃ H : (ℂ × ℝ) × ℝ → ℂ × ℝ,
    ContDiffOn ℝ ∞ H (cylinder ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsCylinderDiffeomorphism fun x => H (x, u)) ∧
    (∀ x ∈ cylinder, H (x, 0) = x) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ cylinder \ openCylinder, H (x, u) = x) ∧
    (fun x => H (x, 1)) '' T.carrier = T'.carrier

end BalancedTangle

end Knot
