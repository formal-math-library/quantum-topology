import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Arrows of time

An arrow of time on a space `Y` is an orientation of the trivial real line bundle `Y × ℝ → Y`:
an orientation of the fibre `ℝ` over every point of `Y`, depending continuously on the point.

In the bordism 2-category a 1-manifold has one added line, with the standard orientation, and a
set of points has two, in a fixed order.  Where the points are the boundary of a 1-manifold, the
first of their two arrows agrees with the arrow of the 1-manifold and the second tells incoming
from outgoing ends.

## Main definitions

* `Bordism.ArrowOfTime`: an arrow of time on a space.
* `Bordism.ArrowsOfTime`: the arrows of time of a manifold in a bordism category and of the
  points of its boundary, with the compatibility between them.
* `Bordism.ArrowsOfTime.boundaryIdentification`: along the boundary, the stabilized tangent space
  of the boundary as that of the manifold.
-/

open scoped ContDiff Manifold

namespace Bordism

/-- An arrow of time on a space `Y`: an orientation of the trivial real line bundle over `Y`,
the summand `ℝ` of the stabilized tangent bundle `ℝ ⊕ TY`.  It is given by an orientation of the
fibre `ℝ` over each point of `Y`, and these orientations vary continuously: the choice is locally
constant.  The source takes for `Y` a compact smooth manifold without boundary; only its topology
enters, and `Y` is any topological space here.

See more: freed-hopkins-reflection-positivity-invertible-phases p.16
See more: freed-hopkins-reflection-positivity-invertible-phases p.19 -/
structure ArrowOfTime (Y : Type*) [TopologicalSpace Y] where
  /-- The orientation of the fibre `ℝ` over each point of `Y`. -/
  orientation : Y → Orientation ℝ ℝ (Fin 1)
  /-- The orientations of the fibres form an orientation of the bundle: they are locally
  constant. -/
  isLocallyConstant : IsLocallyConstant orientation

/-- The standard orientation of the real line, the one that makes the vector `1` positive. -/
noncomputable def ArrowsOfTime.standard : Orientation ℝ ℝ (Fin 1) :=
  (Module.Basis.singleton (Fin 1) ℝ).orientation

open scoped Classical in
/-- The unit vector of the fibre `ℝ` over `y` that is positive for an arrow of time: `1` where the
arrow is standard and `-1` where it is opposite. -/
noncomputable def ArrowOfTime.positive {Y : Type*} [TopologicalSpace Y] (a : ArrowOfTime Y)
    (y : Y) : ℝ :=
  if a.orientation y = ArrowsOfTime.standard then 1 else -1

namespace ArrowsOfTime

variable {m : ℕ} [NeZero m] {k : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W]

/-- The stabilized tangent space of `W` at `x`: the fibre of the sum `ℝ^k ⊕ TW` of `k` trivial lines
and the tangent bundle. -/
abbrev StabilizedTangentSpace (k : ℕ) (x : W) : Type :=
  (Bundle.Trivial W (Fin k → ℝ) ×ᵇ (TangentSpace (𝓡∂ m) : W → Type)) x

/-- The inward coordinate of a tangent vector at `x`: the derivative along it of the coordinate `0`
of the chart at `x`, whose image lies in the half space where that coordinate is nonnegative.  At a
boundary point it is positive on vectors into `W`, negative on vectors out of `W` and zero on those
tangent to the boundary. -/
noncomputable def inwardCoordinate (x : W) : TangentSpace (𝓡∂ m) x →ₗ[ℝ] ℝ :=
  ((EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
    (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (extChartAt (𝓡∂ m) x) x)).toLinearMap

/-- An outward vector at `x`: the image of the vector `-1` of the axis `0` under the derivative of
the inverse of the chart at `x`. -/
noncomputable def outwardVector (x : W) : TangentSpace (𝓡∂ m) x :=
  mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡∂ m) (extChartAt (𝓡∂ m) x).symm
    (Set.range (𝓡∂ m)) (extChartAt (𝓡∂ m) x x)
    (-EuclideanSpace.single (0 : Fin m) (1 : ℝ) : EuclideanSpace ℝ (Fin m))

theorem inwardCoordinate_outwardVector (x : W) :
    inwardCoordinate x (outwardVector x : TangentSpace (𝓡∂ m) x) = -1 := by
  have h1 := mfderiv_extChartAt_self (I := 𝓡∂ m) (x := x)
  have h2 := mfderivWithin_range_extChartAt_symm (I := 𝓡∂ m) (x := x)
  rw [inwardCoordinate, outwardVector, h1, h2]
  show (-EuclideanSpace.single (0 : Fin m) (1 : ℝ) : EuclideanSpace ℝ (Fin m)) 0 = -1
  simp

/-- Along the boundary the stabilized tangent space `ℝ^(k+1) ⊕ T_x∂W` of the boundary is that of
`W`, `ℝ^k ⊕ T_xW`: the first `k` lines are the lines of `W` by the identity, and the last line
completes the tangent space of the boundary, the vectors of inward coordinate zero, to `T_xW`,
its vector `1` pointing out of `W`. -/
noncomputable def boundaryIdentification (x : (𝓡∂ m).boundary W) :
    ((Fin (k + 1) → ℝ) × LinearMap.ker (inwardCoordinate (m := m) (x : W))) ≃ₗ[ℝ]
      StabilizedTangentSpace (m := m) k (x : W) where
  toFun p := (fun i => p.1 i.castSucc,
    (p.2 : TangentSpace (𝓡∂ m) (x : W)) + p.1 (Fin.last k) • outwardVector (m := m) (x : W))
  invFun q := (Fin.snoc q.1 (-inwardCoordinate (m := m) (x : W) q.2),
    ⟨q.2 + inwardCoordinate (m := m) (x : W) q.2 • outwardVector (m := m) (x : W), by
      simp [inwardCoordinate_outwardVector]⟩)
  map_add' p q := by
    refine Prod.ext rfl ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_smul]
    abel
  map_smul' c p := by
    refine Prod.ext rfl ?_
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, smul_add,
      RingHom.id_apply, smul_eq_mul, mul_smul]
  left_inv p := by
    have h : inwardCoordinate (m := m) (x : W) (p.2 : TangentSpace (𝓡∂ m) (x : W)) = 0 := p.2.2
    refine Prod.ext (funext fun i => ?_) (Subtype.ext ?_)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [h, inwardCoordinate_outwardVector]
      · simp
    · simp [h, inwardCoordinate_outwardVector, add_assoc]
  right_inv q := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp
    · simp [add_assoc]

end ArrowsOfTime

open ArrowsOfTime in
/-- The arrows of time carried in a bordism category by an `m`-manifold `W` with boundary, in
codimension `k`, and by the points of its boundary, in codimension `k + 1`.

In the 2-category `Bord₂` of unoriented bordisms `m + k = 2`.  A 1-manifold `C` has `k = 1`: its
tangent bundle is stabilized to `ℝ ⊕ TC` by one trivial line, whose arrow is the canonical
orientation; this is all the data when `C` is closed, an endomorphism of the empty point set.
The points at the ends of `C` have the inflated bundle `ℝ ⊕ ℝ`, so two arrows in a fixed order by
codimension, `boundary 0` of index `-1` and `boundary 1` of index `-2`.  At an end
`ArrowsOfTime.boundaryIdentification` takes the first line to the added line of `C` and the second
to the line `TC`, with `1` pointing out of `C`; the first arrow is compatible with that of `C`,
positive vectors corresponding under this identification.  A surface, a 2-morphism, has `k = 0`:
no arrow of its own, and one arrow on each boundary curve.  In each case the arrow of the last
index on the boundary is free and separates the boundary into incoming and outgoing components,
where its positive vectors point into and out of the manifold: `ArrowsOfTime.incoming` and
`ArrowsOfTime.outgoing`.

See more: freed-teleman-gapped-boundary-3d p.10
See more: freed-teleman-gapped-boundary-3d p.11
See more: freed-teleman-gapped-boundary-3d p.10
Convention: any dimension `m ≥ 1`, codimension `k`; `W` need not be compact; in `Fin (k + 1)` value `i` has index `-(i + 1)`; at boundary points stabilized tangent spaces are identified by identity on the first `k` lines, `1` in the last line an outward vector of `W`.
-/
structure ArrowsOfTime (m : ℕ) [NeZero m] (k : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W] where
  /-- The arrows of the trivial lines added to the tangent bundle of `W`. -/
  body : Fin k → ArrowOfTime W
  /-- They are the canonical orientations of these lines. -/
  body_eq : ∀ i x, (body i).orientation x = ArrowsOfTime.standard
  /-- The arrows on the boundary, ordered by codimension. -/
  boundary : Fin (k + 1) → ArrowOfTime ((𝓡∂ m).boundary W)
  /-- Along the boundary, in the identified stabilized tangent spaces, the positive vector of each
  arrow of `W` is that of the arrow of the same index of the boundary. -/
  compatible : ∀ (i : Fin k) (x : (𝓡∂ m).boundary W),
    boundaryIdentification x
        (Pi.single (Fin.castSucc i) ((boundary (Fin.castSucc i)).positive x), 0) =
      (Pi.single i ((body i).positive x), 0)

namespace ArrowsOfTime

variable {m : ℕ} [NeZero m] {k : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W]

/-- The positive vector of the arrow of last index at a boundary point, seen in `T_xW` through
the identification of the stabilized tangent spaces. -/
noncomputable def lastArrowVector (A : ArrowsOfTime m k W) (x : (𝓡∂ m).boundary W) :
    TangentSpace (𝓡∂ m) (x : W) :=
  (boundaryIdentification x
    (Pi.single (Fin.last k) ((A.boundary (Fin.last k)).positive x), 0)).2

/-- The incoming part of the boundary: the points whose arrow of last index points into `W`.

See more: freed-teleman-gapped-boundary-3d p.10
See more: freed-teleman-gapped-boundary-3d p.11 -/
def incoming (A : ArrowsOfTime m k W) : Set ((𝓡∂ m).boundary W) :=
  {x | 0 < inwardCoordinate (x : W) (A.lastArrowVector x)}

/-- The outgoing part of the boundary: the points whose arrow of last index points out of `W`.

See more: freed-teleman-gapped-boundary-3d p.10
See more: freed-teleman-gapped-boundary-3d p.11 -/
def outgoing (A : ArrowsOfTime m k W) : Set ((𝓡∂ m).boundary W) :=
  {x | inwardCoordinate (x : W) (A.lastArrowVector x) < 0}

end ArrowsOfTime

end Bordism
