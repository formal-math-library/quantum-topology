/-
Conway mutation of links in the 3-sphere and in other 3-manifolds.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Conway mutation

A link meets the boundary sphere of a ball in four points.  In coordinates in which the ball is
the unit ball of `ℝ³` and the four points are `(±1/√2, ±1/√2, 0)`, each of the three half turns
about the coordinate axes permutes these points.  Turning the part of the link in the ball by one
of them gives a mutant of the link.  The part outside keeps its orientation; the turned part takes
the orientation that is carried along, or the opposite one, whichever fits at the four points.

## Main definitions

* `Knot.Link.IsMutationAlong L L' φ a`: `L'` is `L` with its part in the ball `φ '' closedBall 0 1`
  turned by the half turn about the `a`-th axis.
* `Knot.Link.IsMutant L L'`: `L'` is a Conway mutant of `L`, both up to isotopy.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- The half turn of `ℝ³` about the `a`-th coordinate axis: it keeps the `a`-th coordinate and
changes the sign of the other two. -/
def halfTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k => if k = a then x k else -x k

/-- The four points `(±1/√2, ±1/√2, 0)` of the unit sphere of `ℝ³`. -/
def mutationPoints : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 0| = (Real.sqrt 2)⁻¹ ∧ |x 1| = (Real.sqrt 2)⁻¹ ∧ x 2 = 0}

namespace Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The velocity of the `i`-th component of a link in a 3-manifold at the parameter `t`. -/
def velocity (L : Link (𝓡 3) M n) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)

/-- The link `L'` is the mutation of the oriented link `L` in the ball `B = φ '' closedBall 0 1`
about the `a`-th axis.  The map `φ` is a smooth open embedding of `ℝ³`, which puts coordinates on
a neighbourhood of `B`.  Near the sphere `∂B` the link `L` consists, in these coordinates, of the
four radial segments through the points `(±1/√2, ±1/√2, 0)`; in particular it meets `∂B`
transversally in exactly these four points, and it may do anything inside.  Outside the interior
of `B` the link `L'` is `L` with the same orientation.  Inside `B` it is the image of `L` under
the half turn, and one sign `ε` says whether its orientation there is the one carried over by the
half turn (`ε = 1`) or the opposite one everywhere in `B` (`ε = -1`).  The four points are common
to both parts, so the sign is `1` exactly when the carried orientation fits there.

The map `φ` may reverse orientation, as the mirror in the plane of the four points commutes with
the three half turns; four points in the plane `x = 0` are the same after permuting coordinates.
The components of `L'` may be numbered and parametrized in any way.

See more: przytycki-search-different-links p.4
See more: bloom-odd-khovanov-homology p.1
Convention: smooth category: the ball is smoothly embedded, its coordinates extended to an open embedding φ of ℝ³, the link radial near the sphere; four points (±1/√2, ±1/√2, 0); any axis; arcs of different components may be exchanged; ambient any 3-manifold, the source's case being S³. -/
structure IsMutationAlong (L L' : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (a : Fin 3) : Prop where
  /-- The coordinates are smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ φ
  /-- The coordinates are injective. -/
  injective : Function.Injective φ
  /-- The differential of the coordinates is everywhere injective. -/
  mfderiv_injective : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ x)
  /-- Near the sphere the link consists of four radial segments through the four points. -/
  radial : ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 3), |‖x‖ - 1| < δ →
    (φ x ∈ L.carrier ↔ ∃ p ∈ mutationPoints, x = ‖x‖ • p)
  /-- Outside the open ball the two links have the same points. -/
  carrier_outside : ∀ q ∉ φ '' ball 0 1, (q ∈ L'.carrier ↔ q ∈ L.carrier)
  /-- In the closed ball the points of `L'` are the turned points of `L`. -/
  carrier_inside : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (φ (halfTurn a x) ∈ L'.carrier ↔ φ x ∈ L.carrier)
  /-- Outside the open ball the orientation is unchanged. -/
  direction_outside : ∀ i t j s, L' j s = L i t → L i t ∉ φ '' ball 0 1 →
    ∃ c : ℝ, 0 < c ∧ L'.velocity j s = c • L.velocity i t
  /-- In the closed ball the orientation is the carried one, or everywhere the opposite one. -/
  direction_inside : ∃ ε : ℤˣ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∀ i t j s, ∀ w : EuclideanSpace ℝ (Fin 3), L i t = φ x → L' j s = φ (halfTurn a x) →
      mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t →
        ∃ c : ℝ, 0 < c ∧ L'.velocity j s =
          (((ε : ℤ) : ℝ) * c) • mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a x) (halfTurn a w)

/-- The oriented link `L'` is a Conway mutant of the oriented link `L`: some link isotopic to `L`
becomes a link isotopic to `L'` when its part in a ball that it meets in four points is turned by
a half turn about one of the three axes (`Knot.Link.IsMutationAlong`).  An orientation of a mutant
is part of the notion; for knots the mutant with the other orientation is `L'.reverse`.

See more: przytycki-search-different-links p.4
See more: bloom-odd-khovanov-homology p.1
See more: wehrli-mutation-invariance-khovanov p.1
Convention: one half turn (no chains, and the identity is not among the turns), up to smooth isotopy of oriented links; numbering and parametrization are forgotten; ambient any 3-manifold, the source's case being S³. -/
def IsMutant (L L' : Link (𝓡 3) M n) : Prop :=
  ∃ (L₁ L₁' : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3),
    L.IsotopicB L₁ ∧ L₁.IsMutationAlong L₁' φ a ∧ L₁'.IsotopicB L'

end Link

end Knot
