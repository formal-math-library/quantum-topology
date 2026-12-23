/-
Closed disoriented one-manifolds and their types.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport
import Canon.Topology.Knot.Khovanov.Disoriented.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Closed disoriented one-manifolds

A disoriented manifold is oriented piece by piece, with a preferred normal direction, the fringe,
along the interface of differently oriented pieces: Clark, Morrison and Walker, p. 8.  A compact one
without boundary and of dimension one has finitely many points of interface, its marks.  They cut it
into circles and intervals, and its type is a `ClarkMorrisonWalker.DisorientedSmoothing`.

## Main definitions

* `ClarkMorrisonWalker.DisorientedCurve`: the closed disoriented one-manifolds.
* `ClarkMorrisonWalker.DisorientedCurve.Homeomorphic`: homeomorphism that keeps marks, orientations
  and fringes.
* `ClarkMorrisonWalker.DisorientedCurve.HasType`: the manifold has this combinatorial type.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

/-- A **closed disoriented one-manifold**: a compact smooth one-manifold without boundary, oriented
piece by piece, with a preferred normal direction, the fringe, at each mark, that is at each point
where pieces of different orientation meet. -/
structure DisorientedCurve where
  /-- The points of the manifold. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- The charts. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) carrier]
  [isManifold : IsManifold (𝓡 1) ∞ carrier]
  /-- The marks, the orientations of the pieces and the fringes. -/
  disorientation : Khovanov.DisorientedManifold (𝓡 1) carrier

namespace DisorientedCurve

variable (X X' : DisorientedCurve) (S : DisorientedSmoothing)

instance : TopologicalSpace X.carrier := X.topologicalSpace

instance : T2Space X.carrier := X.t2Space

instance : CompactSpace X.carrier := X.compactSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) X.carrier := X.chartedSpace

instance : IsManifold (𝓡 1) ∞ X.carrier := X.isManifold

/-- The marks: the points at which pieces of different orientation meet. -/
abbrev mark : Set X.carrier := X.disorientation.seam

/-- The vector `v` at the point `x`, which is no mark, is directed along the orientation. -/
def IsPositive (x : X.carrier) (v : TangentSpace (𝓡 1) x) : Prop :=
  ∃ (h : x ∉ X.mark)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x)),
    b.orientation = X.disorientation.orient x h ∧ ∀ i, b i = v

/-- The vector `v` at the mark `x` points to the side `b`: to the side of the fringe if `b` is true,
and away from it if not. -/
def PointsToSide (x : X.carrier) (v : TangentSpace (𝓡 1) x) (b : Bool) : Prop :=
  ∃ h : x ∈ X.mark, (if b then v else -v) ∈ X.disorientation.fringe x h

/-- The function `φ` is a coordinate at the point `x`: it is smooth there, vanishes at `x` and grows
in the preferred direction, that of the orientation or, at a mark, that of the fringe. -/
structure IsCoordinate (φ : X.carrier → ℝ) (x : X.carrier) : Prop where
  contMDiffAt : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x
  eq_zero : φ x = 0
  pos : ∀ v : TangentSpace (𝓡 1) x, X.IsPositive x v ∨ X.PointsToSide x v true →
    @LT.lt ℝ _ 0 (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ x v)

/-- Two closed disoriented one-manifolds are **homeomorphic** if there is a homeomorphism that
carries marks to marks, orientations to orientations and fringes to fringes.  It carries preferred
directions to preferred directions if coordinates at corresponding points are positive on
corresponding sides. -/
def Homeomorphic : Prop :=
  ∃ f : X.carrier ≃ₜ X'.carrier, (∀ x, f x ∈ X'.mark ↔ x ∈ X.mark) ∧
    ∀ x φ ψ, X.IsCoordinate φ x → X'.IsCoordinate ψ (f x) → ∀ᶠ y in 𝓝 x, 0 < ψ (f y) ↔ 0 < φ y

/-- The velocity of a curve in a closed one-manifold, defined from time `0` to time `1`. -/
abbrev velocity (γ : ℝ → X.carrier) (t : ℝ) : TangentSpace (𝓡 1) (γ t) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) γ (Icc 0 1) t (1 : ℝ)

/-- A **parametrisation** of the closed disoriented one-manifold `X` by `S`: the manifold is the
disjoint union of a circle for every circle of `S` without marks, of the marks of `S` and of the
insides of its intervals.

* Circles and intervals are directed along the orientation.
* An interval leads from its source to its sink, and is at the sides of these two marks that `S`
  prescribes. -/
structure Parametrisation where
  /-- The sources and the sinks. -/
  mark : S.Mark → X.carrier
  /-- The circles without marks. -/
  circle : S.Circle → Circle → X.carrier
  /-- The intervals, from time `0` to time `1`. -/
  interval : S.Source × Bool → ℝ → X.carrier
  contMDiff_circle : ∀ c, ContMDiff (𝓡 1) (𝓡 1) ∞ (circle c)
  contMDiffOn_interval : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (interval i) (Icc 0 1)
  interval_zero : ∀ i, interval i 0 = mark (inl i.1)
  interval_one : ∀ i, interval i 1 = mark (inr (S.interval i).1)
  /-- Every point is a mark, or a point of a circle, or an inner point of an interval, and this in
  one way. -/
  bijective : Bijective
    (Sum.elim mark (Sum.elim (fun p : S.Circle × Circle => circle p.1 p.2)
      fun p : (S.Source × Bool) × Ioo (0 : ℝ) 1 => interval p.1 p.2))
  isPositive_circle : ∀ c t, X.IsPositive (circle c (Circle.exp t))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => circle c (Circle.exp s)) t (1 : ℝ))
  isPositive_interval : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
    X.IsPositive (interval i t) (X.velocity (interval i) t)
  pointsToSide_start : ∀ i, X.PointsToSide (interval i 0) (X.velocity (interval i) 0) i.2
  pointsToSide_finish : ∀ i,
    X.PointsToSide (interval i 1) (-X.velocity (interval i) 1) (S.interval i).2

/-- The closed disoriented one-manifold `X` has the **type** `S`: it is made of circles and
intervals as `S` prescribes. -/
def HasType : Prop := Nonempty (X.Parametrisation S)

end DisorientedCurve

end ClarkMorrisonWalker
