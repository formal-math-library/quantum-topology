/-
The domain of a class of Whitney disks, its Euler measure and its point measures, and empty
embedded polygons.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Domains of classes of Whitney disks

Let `a`, `b` be two families of `d` curves on a surface `S`.  A class of Whitney disks between
the two tori in the symmetric product has a multiplicity at every point off the curves.  These
multiplicities are the coefficients of the domain of the class, which is constant on the regions,
the components of the complement of the curves.  Here a domain is a function `f : S → ℤ` of which
only the values off the curves matter.

A crossing is a point common to the two families at which there is a crossing chart, in which
they are the two axes.  Its four quarters are its corners; each lies in one region.  The surface
may have a boundary on which curves end, as the arcs of a bordered Heegaard diagram do.  At such a
boundary crossing the surface has a chart in a half-plane, and its two quarters are corners too.

## Main definitions

* `FloerAnalysis.IsClassMultiplicity a b p φ n`: the class `φ` has multiplicity `n` at `p`.
* `FloerAnalysis.IsWFree a b w φ`: the class `φ` has multiplicity zero at every basepoint.
* `FloerAnalysis.IsDomain a b φ f`: the function `f` is the domain of the class `φ`.
* `FloerAnalysis.eulerMeasure a b f`: the Euler measure of a domain.
* `FloerAnalysis.pointMeasureAt a b f p`, `FloerAnalysis.pointMeasure a b f x`: the mean of the
  four coefficients around a crossing, and its sum over the points of a tuple.
* `FloerAnalysis.IsEmptyPolygon a b w n x y f`: an empty embedded `2n`-gon avoiding the basepoints;
  `FloerAnalysis.IsPolygonDomain a b n x y f` is the same without the condition at basepoints.
-/

noncomputable section

open Set Topology

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The points of a family of curves. -/
def curveUnion (a : Fin d → Set S) : Set S :=
  ⋃ i, a i

/-- The points of the surface off both families of curves. -/
def offCurves (a b : Fin d → Set S) : Set S :=
  (curveUnion a ∪ curveUnion b)ᶜ

/-- The regions of the two families of curves: the connected components of the complement of the
curves. -/
def regions (a b : Fin d → Set S) : Set (Set S) :=
  connectedComponentIn (offCurves a b) '' offCurves a b

open Classical in
/-- The value of a function at one point of a set, zero for the empty set.  For a function that is
constant on the set it is the value at every point of the set. -/
def regionValue (f : S → ℤ) (R : Set S) : ℤ :=
  if h : R.Nonempty then f h.some else 0

/-- The point in the middle of the quarter `j` of a chart of the surface: the preimage of
`(1 + i) / 2 · i ^ j`. -/
def quadrantPoint (c : OpenPartialHomeomorph (Set.univ : Set S) ℂ) (j : ZMod 4) : S :=
  c.symm ((1 + Complex.I) / 2 * Complex.I ^ j.val)

/-- The point `p` is a crossing of the two families: it has a crossing chart for them. -/
def IsCrossing (a b : Fin d → Set S) (p : S) : Prop :=
  ∃ c, Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c

/-- One crossing chart at a crossing. -/
def crossingChart {a b : Fin d → Set S} {p : S} (h : IsCrossing a b p) :
    OpenPartialHomeomorph (Set.univ : Set S) ℂ :=
  Classical.choose h

/-- The chart `c` of the surface is a *boundary crossing chart* at the point `p` for the set `A`:
it maps an open subset of the surface onto the half disc of the points `v` of the closed half-plane
`0 ≤ v 0` with `‖v‖ < 1`, the point `p` to the centre and the points of `A` exactly to the axis
`v 1 = 0`.  So `p` lies on the boundary of the surface, which is the axis `v 0 = 0`, and `A` is,
near `p`, an arc that ends at `p` and meets the boundary only there. -/
def IsBoundaryCrossingChart (A : Set S) (p : S)
    (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) : Prop :=
  c.target = {v | ‖v.val‖ < 1} ∧ c.symm 0 = p ∧
    ∀ v : EuclideanHalfSpace 2, ‖v.val‖ < 1 → (c.symm v ∈ A ↔ v.val 1 = 0)

/-- The point `p` is a crossing of the curves with the boundary of the surface: it has a boundary
crossing chart for the union of the two families. -/
def IsBoundaryCrossing (a b : Fin d → Set S) (p : S) : Prop :=
  ∃ c, IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p c

/-- One boundary crossing chart at a boundary crossing. -/
def boundaryCrossingChart {a b : Fin d → Set S} {p : S} (h : IsBoundaryCrossing a b p) :
    OpenPartialHomeomorph S (EuclideanHalfSpace 2) :=
  Classical.choose h

/-- The point in the middle of one of the two quarters of a chart in the half-plane: the preimage
of `(1 / 2, 1 / 2)` for `j = 0` and of `(1 / 2, -1 / 2)` for `j = 1`. -/
def boundaryQuadrantPoint (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (j : Fin 2) : S :=
  c.symm ⟨!₂[1 / 2, (-1) ^ j.val / 2], by simp⟩

/-- The number of corners of the set `R`: the number of the quarters whose middle lies in `R`, of
which there are four at every crossing of the two families and two at every crossing of a curve
with the boundary of the surface.  A region that has several quarters at one point has as many
corners there. -/
def cornerCount (a b : Fin d → Set S) (R : Set S) : ℕ :=
  Set.ncard {e : {p : S // IsCrossing a b p} × ZMod 4 |
      quadrantPoint (crossingChart e.1.2) e.2 ∈ R} +
    Set.ncard {e : {p : S // IsBoundaryCrossing a b p} × Fin 2 |
      boundaryQuadrantPoint (boundaryCrossingChart e.1.2) e.2 ∈ R}

/-- The Euler measure of a domain `f` of the curves `a`, `b`: the sum over the regions `R` of the
coefficient of `f` on `R` times `χ(R) - c(R) / 4`, where `χ` is the Euler characteristic and
`c(R)` is the number of the corners of `R`, one for each quarter at a crossing of the two families
and at a crossing of a curve with the boundary of the surface.  So it is additive over regions,
and a region that is a disc with `2n` corners has Euler measure `1 - n / 2`.

See more: lot-bordered-heegaard-floer p.52 ; sarkar-wang-algorithm-heegaard-floer p.4
Convention: a coefficient is the value of `f` at one point of the region, harmless as domains are constant on regions; infinite sums and infinitely many corners count as zero, the source's are finite; both families may end on the boundary, in the source only `a` does; the shorter family is padded by `∅`. -/
def eulerMeasure (a b : Fin d → Set S) (f : S → ℤ) : ℚ :=
  ∑ᶠ R ∈ regions a b, (regionValue f R : ℚ) *
    ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (cornerCount a b R : ℚ) / 4)

open Classical in
/-- The point measure at a crossing `p` of a domain `f` of the curves `a`, `b`: the mean of the
coefficients of the four quarters around `p`.

See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: the quarters are read at their middles in one crossing chart, harmless for a function that is constant on regions; at a point without a crossing chart, which is no point of a generator of a diagram, the value is zero. -/
def pointMeasureAt (a b : Fin d → Set S) (f : S → ℤ) (p : S) : ℚ :=
  if h : IsCrossing a b p then (∑ j, (f (quadrantPoint (crossingChart h) j) : ℚ)) / 4 else 0

/-- The point measure `n_x` of a domain `f` at an unordered tuple `x`: the sum, over the points of
`x`, of the means of the four coefficients around the point.

See more: sarkar-wang-algorithm-heegaard-floer p.4
Convention: a point that is repeated in the tuple counts as often as it occurs; a generator has no repeated point. -/
def pointMeasure (a b : Fin d → Set S) (f : S → ℤ) (x : SymmetricProductSpace S d) : ℚ :=
  ((SymmetricProductSpace.points x).map (pointMeasureAt a b f)).sum

variable [ChartedSpace ℂ S]

/-- The integer `n` is the multiplicity `n_p(φ)` at the point `p` of the class `φ` of Whitney disks
between the tori of `a` and `b`: some representative of the class is transverse to the divisor
of the tuples that contain `p` and has algebraic intersection number `n` with it.

See more: ozsvath-szabo-holomorphic-disks p.12
Convention: a relation, as the class is given by its representatives; off the curves there is at most one such number. -/
def IsClassMultiplicity (a b : Fin d → Set S) (p : S) {x y : SymmetricProductSpace S d}
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus a) (HeegaardFloer.torus b) x y) (n : ℤ) :
    Prop :=
  HeegaardFloer.HasClassMultiplicity SymmetricProductSpace.mk a b p φ n

/-- The class `φ` of Whitney disks is *`w`-free*: at every basepoint `w i` its multiplicity is
zero, and it has no other multiplicity there.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: said for a class of disks, whose domain the source's chain is; that zero is the only multiplicity holds by itself for basepoints off the curves. -/
def IsWFree {k : ℕ} (a b : Fin d → Set S) (w : Fin k → S) {x y : SymmetricProductSpace S d}
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus a) (HeegaardFloer.torus b) x y) : Prop :=
  ∀ i n, IsClassMultiplicity a b (w i) φ n ↔ n = 0

/-- The function `f` is the *domain* of the class `φ` of Whitney disks: at every point `p` off
the curves, `f p` is the one multiplicity of `φ` at `p`, the coefficient of the region of `p`.

See more: ozsvath-szabo-holomorphic-disks p.12
Convention: a formal combination of regions is given by the function of its coefficients on the points off the curves; the values of `f` on the curves are arbitrary. -/
def IsDomain (a b : Fin d → Set S) {x y : SymmetricProductSpace S d}
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus a) (HeegaardFloer.torus b) x y)
    (f : S → ℤ) : Prop :=
  ∀ p ∈ offCurves a b, ∀ n, IsClassMultiplicity a b p φ n ↔ n = f p

/-- The function `f` is a polygon domain with `2n` vertices from `x` to `y`: it is the domain of
some class of Whitney disks from `x` to `y`, with no condition at basepoints; its coefficients
are zero and one; the closure of the regions of coefficient one is an embedded closed disc, with
exactly `2n` crossings at which the point measure is `1 / 4` and none at which it is `3 / 4`, so
that it has `2n` vertices, each convex; and no point of `x` or of `y` lies in the interior of
this disc. -/
def IsPolygonDomain (a b : Fin d → Set S) (n : ℕ) (x y : SymmetricProductSpace S d)
    (f : S → ℤ) : Prop :=
  (∃ φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus a) (HeegaardFloer.torus b) x y,
      IsDomain a b φ f) ∧
    (∀ p ∈ offCurves a b, f p = 0 ∨ f p = 1) ∧
    Nonempty (↥(closure {p ∈ offCurves a b | f p = 1}) ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
    {p | IsCrossing a b p ∧ pointMeasureAt a b f p = 1 / 4}.encard = (2 * n : ℕ) ∧
    (∀ p, IsCrossing a b p → pointMeasureAt a b f p ≠ 3 / 4) ∧
    ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      p ∉ interior (closure {q ∈ offCurves a b | f q = 1})

/-- The function `f` is an *empty embedded `2n`-gon* from `x` to `y` of the curves `a`, `b` with
the basepoints `w`: it is a domain in `π⁰₂(x, y)`, the domain of a class of Whitney disks from `x`
to `y` with multiplicity zero at every basepoint; its coefficients are zero and one; it is an
embedded disc with `2n` vertices, at each of which its point measure is `1 / 4`; and it contains
no point of `x` or of `y` in its interior.  An empty embedded bigon is the case `n = 1` and an
empty embedded square the case `n = 2`.

See more: sarkar-wang-algorithm-heegaard-floer p.5 ; sarkar-wang-algorithm-heegaard-floer p.3
Convention: a domain from `x` to `y` is the domain of some class of Whitney disks. -/
def IsEmptyPolygon {k : ℕ} (a b : Fin d → Set S) (w : Fin k → S) (n : ℕ)
    (x y : SymmetricProductSpace S d) (f : S → ℤ) : Prop :=
  IsPolygonDomain a b n x y f ∧
    ∃ φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus a) (HeegaardFloer.torus b) x y,
      IsDomain a b φ f ∧ IsWFree a b w φ

end FloerAnalysis
