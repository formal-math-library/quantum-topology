/-
Smooth disoriented surfaces between disoriented one-manifolds, and their types.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.ClarkMorrisonWalker.Surface
import Canon.Manifold.SpinBoundary
import Canon.Topology.Knot.Khovanov.Disoriented.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth disoriented cobordisms

A morphism of the disoriented cobordism category is a compact disoriented surface whose boundary is
made of the source and the target: it is cut by seams into oriented regions, with a fringe along
every seam, and regions may have dots.  Such a surface is an object of differential topology; its
type is a `ClarkMorrisonWalker.DisorientedSurface`.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism S T`: the smooth disoriented surfaces from `S` to `T`.
* `ClarkMorrisonWalker.SmoothCobordism.Homeomorphic`: homeomorphism relative to the boundary which
  keeps seams, fringes and dots.
* `ClarkMorrisonWalker.SmoothCobordism.HasType`: the surface has this combinatorial type.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

section Disorientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] (d : Khovanov.DisorientedManifold (𝓡∂ 2) M)

/-- The function `φ` defines the seam near its point `x` and is positive on the side of the
fringe. -/
structure IsDefiningFunction (φ : M → ℝ) (x : M) : Prop where
  mem_seam : x ∈ d.seam
  contMDiffAt : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ x
  eq_zero_iff : ∀ᶠ y in 𝓝 x, φ y = 0 ↔ y ∈ d.seam
  fringe_eq : d.fringe x mem_seam = {v | @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x v)}

/-- The vector `v` at the seam point `x` points to the side `b` of the seam: to the side of the
fringe if `b` is true, and away from it if not. -/
def PointsToSide (x : M) (v : TangentSpace (𝓡∂ 2) x) (b : Bool) : Prop :=
  ∃ h : x ∈ d.seam, (if b then v else -v) ∈ d.fringe x h

/-- The vector `v` at the boundary point `x` off the seams is directed along the boundary.  The
boundary is oriented by the region at `x`, outward normal first, if `b` is true, and the other way
round if not. -/
def DirectedAlong (x : M) (v : TangentSpace (𝓡∂ 2) x) (b : Bool) : Prop :=
  ∃ (h : x ∉ d.seam) (e : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)),
    IsOutwardPointing (𝓡∂ 2) x (e 0) ∧ e 1 = v ∧
      ((e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = d.orient x h ↔ b = true)

end Disorientation

/-- The velocity of a curve in a surface, defined from time `0` to time `1`. -/
abbrev curveVelocity {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (γ : ℝ → M) (t : ℝ) : TangentSpace (𝓡∂ 2) (γ t) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t (1 : ℝ)

variable (S T : DisorientedSmoothing)

/-- The intervals of the two ends, named by their sources. -/
abbrev EndInterval : Type := S.Source × Bool ⊕ T.Source × Bool

variable {S T} in
/-- The side of a mark at which an interval of an end starts. -/
def EndInterval.start : EndInterval S T → EndMark S T × Bool :=
  Sum.elim (fun x => (inl (inl x.1), x.2)) fun x => (inr (inl x.1), x.2)

variable {S T} in
/-- The side of a mark at which an interval of an end finishes. -/
def EndInterval.finish : EndInterval S T → EndMark S T × Bool :=
  Sum.elim (fun x => (inl (inr (S.interval x).1), (S.interval x).2))
    fun x => (inr (inr (T.interval x).1), (T.interval x).2)

/-- A **smooth disoriented surface** from the disoriented one-manifold `S` to `T`: a compact smooth
surface with boundary and with a disorientation, so that seams with fringes cut it into oriented
regions, with dots on the regions.  The boundary is the disjoint union of the two ends: of a circle
for every circle without marks and of an interval from its source to its sink for every interval.

* The target has the orientation of the boundary and the source the opposite one.
* The seams end at the marks, where the boundary crosses them from side to side, and each interval
  is at the sides of its two marks that `S` or `T` prescribes.

These are the surfaces of Clark, Morrison and Walker, pp. 8, 11 and 61.  The dots of Bar-Natan,
§11.2, may move in their region, so they are counted; the boundary is parametrised piece by
piece. -/
structure SmoothCobordism where
  /-- The points of the surface. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- The charts. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The seams, the orientations of the regions and the fringes. -/
  disorientation : Khovanov.DisorientedManifold (𝓡∂ 2) carrier
  /-- The number of dots on a region. -/
  dots : ConnectedComponents (disorientation.seamᶜ : Set carrier) → ℕ
  /-- The marks of the two ends. -/
  mark : EndMark S T → carrier
  /-- The circles without marks of the two ends. -/
  circle : S.Circle ⊕ T.Circle → Circle → carrier
  /-- The intervals of the two ends, from time `0` to time `1`. -/
  interval : EndInterval S T → ℝ → carrier
  contMDiff_circle : ∀ c, ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (circle c)
  contMDiffOn_interval : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (interval i) (Icc 0 1)
  interval_zero : ∀ i, interval i 0 = mark i.start.1
  interval_one : ∀ i, interval i 1 = mark i.finish.1
  /-- Every boundary point is a mark, or a point of a circle, or an inner point of an interval, and
  this in one way. -/
  bijOn_boundary : BijOn
    (Sum.elim mark (Sum.elim (fun p : (S.Circle ⊕ T.Circle) × Circle => circle p.1 p.2)
      fun p : EndInterval S T × Ioo (0 : ℝ) 1 => interval p.1 p.2)) univ
    ((𝓡∂ 2).boundary carrier)
  directedAlong_circle : ∀ c t, DirectedAlong disorientation (circle c (Circle.exp t))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => circle c (Circle.exp s)) t (1 : ℝ)) c.isRight
  directedAlong_interval : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
    DirectedAlong disorientation (interval i t) (curveVelocity (interval i) t) i.isRight
  pointsToSide_start : ∀ i,
    PointsToSide disorientation (interval i 0) (curveVelocity (interval i) 0) i.start.2
  pointsToSide_finish : ∀ i,
    PointsToSide disorientation (interval i 1) (-curveVelocity (interval i) 1) i.finish.2

namespace SmoothCobordism

variable {S T} (M M' : SmoothCobordism S T) (Y : DisorientedSurface S T)

instance : TopologicalSpace M.carrier := M.topologicalSpace

instance : T2Space M.carrier := M.t2Space

instance : CompactSpace M.carrier := M.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) M.carrier := M.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ M.carrier := M.isManifold

/-- The points on the seams. -/
abbrev seam : Set M.carrier := M.disorientation.seam

/-- The regions: the components of the complement of the seams. -/
abbrev Region : Type := ConnectedComponents (M.seamᶜ : Set M.carrier)

/-- The region of a point off the seams. -/
abbrev region (x : M.carrier) (h : x ∉ M.seam) : M.Region := ConnectedComponents.mk ⟨x, h⟩

/-- A region, as a subset of the surface. -/
def regionSet (r : M.Region) : Set M.carrier := {x | ∃ h : x ∉ M.seam, M.region x h = r}

/-- The homeomorphism `f` is the identity on the two ends and carries seams to seams, fringes to
fringes and dots to dots.  It carries fringes to fringes if functions that define the seams have the
same sign on corresponding sides. -/
def IsRelHomeomorph (f : M.carrier ≃ₜ M'.carrier) : Prop :=
  (∀ c z, f (M.circle c z) = M'.circle c z) ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, f (M.interval i t) = M'.interval i t) ∧
  (∀ x, f x ∈ M'.seam ↔ x ∈ M.seam) ∧
  (∀ x φ ψ, IsDefiningFunction M.disorientation φ x →
    IsDefiningFunction M'.disorientation ψ (f x) → ∀ᶠ y in 𝓝 x, 0 < ψ (f y) ↔ 0 < φ y) ∧
  ∀ x h h', M'.dots (M'.region (f x) h') = M.dots (M.region x h)

/-- Two smooth disoriented surfaces are **homeomorphic relative to the boundary** if there is a
homeomorphism which is the identity on the two ends and carries seams to seams, fringes to fringes
and dots to dots.  There is then one which carries the orientations of the regions along as well:
`ClarkMorrisonWalker.SmoothCobordism.Homeomorphic.exists_isOriented`. -/
def Homeomorphic : Prop := ∃ f, M.IsRelHomeomorph M' f

/-- **The type of a smooth disoriented surface**: the seams and the regions are named by those of
`Y`, such that

* a mark is on the seam, and a circle of an end in the region, that `Y` prescribes;
* close to a point of a seam, the side to which the fringe points lies in the region at the side
  `true` of the seam, and the other side in the region at the side `false`;
* regions have the Euler characteristics and the numbers of dots that `Y` prescribes. -/
def HasType : Prop :=
  ∃ (s : ConnectedComponents M.seam ≃ Y.Seam) (r : M.Region ≃ Y.Region),
    (∀ m h, s (.mk ⟨M.mark m, h⟩) = Y.seamOf m) ∧
    (∀ c z h, r (M.region (M.circle c z) h) = Y.regionOf (Sum.elim inl (fun c => inr (inl c)) c)) ∧
    (∀ x : M.seam, ∃ φ, IsDefiningFunction M.disorientation φ x ∧ ∀ᶠ y in 𝓝 (x : M.carrier),
      ∀ h, r (M.region y h) = Y.regionOf (inr (inr (s (.mk x), decide (0 < φ y))))) ∧
    ∀ R, Y.euler (r R) = AlgebraicTopology.eulerCharacteristic (M.regionSet R) ∧
      Y.dots (r R) = M.dots R

end SmoothCobordism

end ClarkMorrisonWalker
