/-
Tests for closed oriented manifolds, the objects of the oriented bordism category.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Basic.Sanity
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Bordism.Basic
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Geometry.Manifold.Bordism.Cobordism.Witnesses.PairOfPants
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction
import Canon.Geometry.Manifold.Bordism.HQFTBridge.EndsInjective
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Sum
import Canon.Geometry.Manifold.Instances.CircleFrame
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.Manifold.ArcInCircle
import Canon.Lemmas.Manifold.ArcsInCircle
import Canon.Lemmas.Manifold.ArcsInTwoCircles
import Canon.Lemmas.Manifold.ConnectedSum.Arc
import Canon.Lemmas.Manifold.HalfSpaceNoncompact
import Canon.Lemmas.Manifold.IntervalOverPoint
import Canon.Lemmas.Manifold.IntervalsOverPoints
import Canon.Lemmas.Manifold.ModelHalfPlane
import Canon.Lemmas.Manifold.PuncturedSphereBall
import Canon.Lemmas.Manifold.SphereBand
import Canon.Lemmas.Manifold.TangentOrientationHalfLine
import Canon.Manifold.Orientation.Euclidean
import Canon.Models.PlaneCircles
import Canon.Models.TangentOrientationChart
import Canon.Models.TangentOrientationDichotomy
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for closed oriented manifolds

* Examples: the unit circle about `(3, 0)` in the plane with the counterclockwise orientation
  (a tangent vector is positive exactly when the radius vector followed by its velocity is a
  positive frame of the plane) and with the clockwise one; the one-point manifold with either
  orientation of its tangent space `0`; the empty manifold in every dimension.
* Something that fails it: Euclidean space of positive dimension, which is not compact.
* Properties: a closed oriented manifold has no boundary, is second countable, and is a finite
  set of points in dimension `0`; reversing the orientation of a nonempty one gives another
  object.
-/

namespace TangentOrientation

open Set Topology Module Manifold
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- A constant vector field on a normed space is a continuous section of its tangent bundle. -/
theorem continuous_constSection (v : E) :
    Continuous fun x : E => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) E) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Example. A basis `e` of a normed space orients it: the orientation of `e` at every point. -/
theorem exists_tangentOrientation_const (e : Basis (Fin m) ℝ E) :
    ∃ o : TangentOrientation 𝓘(ℝ, E) E m, ∀ x : E, o.toFun x = e.orientation :=
  ⟨⟨fun _ => e.orientation, fun _ => ⟨univ, Filter.univ_mem, fun i x => ⟨x, e i⟩,
      fun i => (continuous_constSection (e i)).continuousOn, true,
      fun _ _ => ⟨e, fun _ => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩⟩, fun _ => rfl⟩

end TangentOrientation

namespace ClosedOrientedManifold

open Set Topology Module Manifold Metric
open scoped Manifold ContDiff

universe u

variable {n : ℕ}

/-- The counterclockwise criterion on the unit circle about `(3, 0)`, in the coordinates of the
plane. -/
theorem circle_orientation_iff (y : PlaneCircles.Circles 1)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)) :
    b.orientation = (PlaneCircles.sigmaCircles 1).orientation.toFun y ↔
      0 < (y.1 0 - 3) * WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : PlaneCircles.Circles 1 → EuclideanSpace ℝ (Fin 2)) y (b 0)) 1 -
        y.1 1 * WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : PlaneCircles.Circles 1 → EuclideanSpace ℝ (Fin 2)) y (b 0)) 0 := by
  rw [(PlaneCircles.orientation_iff y b).1, ← PlaneCircles.areaForm_eq y (b 0)]
  have hcx : (3 : ℝ) * round (y.1 0 / 3) = 3 := by
    have := PlaneCircles.cx_of (p := y.1) 1 (by simpa using PlaneCircles.circ1 y)
    simpa [PlaneCircles.cx] using this
  unfold PlaneCircles.areaForm
  rw [hcx]

/-- The clockwise criterion on the unit circle about `(3, 0)`, in the coordinates of the
plane. -/
theorem circle_orientation_neg_iff (y : PlaneCircles.Circles 1)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)) :
    b.orientation = (PlaneCircles.ccwOrientation (n := 1)).neg.toFun y ↔
      (y.1 0 - 3) * WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : PlaneCircles.Circles 1 → EuclideanSpace ℝ (Fin 2)) y (b 0)) 1 -
        y.1 1 * WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : PlaneCircles.Circles 1 → EuclideanSpace ℝ (Fin 2)) y (b 0)) 0 < 0 := by
  rw [show (PlaneCircles.ccwOrientation (n := 1)).neg.toFun y =
      -(PlaneCircles.sigmaCircles 1).orientation.toFun y from rfl,
    (PlaneCircles.orientation_iff y b).2, ← PlaneCircles.areaForm_eq y (b 0)]
  have hcx : (3 : ℝ) * round (y.1 0 / 3) = 3 := by
    have := PlaneCircles.cx_of (p := y.1) 1 (by simpa using PlaneCircles.circ1 y)
    simpa [PlaneCircles.cx] using this
  unfold PlaneCircles.areaForm
  rw [hcx]

/-- Example (the oriented circle, an object of `Cob(2)`). The unit circle about `(3, 0)` in the
plane is a closed oriented 1-manifold, smoothly embedded by the inclusion, with the
counterclockwise orientation: a tangent vector is positive exactly when the radius vector
followed by its velocity in the plane is a positive frame of the plane. -/
theorem exists_circle :
    ∃ (Y : ClosedOrientedManifold.{0} 1) (ι : Y → EuclideanSpace ℝ (Fin 2)),
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ι ∧
      range ι = sphere (EuclideanSpace.single 0 (3 : ℝ)) 1 ∧
      ∀ (y : Y) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)),
        b.orientation = Y.orientation.toFun y ↔
          0 < (ι y 0 - 3) *
              WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι y (b 0)) 1 -
            ι y 1 * WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι y (b 0)) 0 := by
  refine ⟨PlaneCircles.sigmaCircles 1, Subtype.val, PlaneCircles.isSmoothEmbedding_val, ?_,
    circle_orientation_iff⟩
  show range (Subtype.val : PlaneCircles.Circles 1 → EuclideanSpace ℝ (Fin 2)) = _
  rw [Subtype.range_val]
  simp [PlaneCircles.circlesSet]

/-- Example (the oriented circle with the other orientation). The same circle with the
clockwise orientation is a closed oriented 1-manifold as well: the criterion is reversed. -/
theorem exists_circle_clockwise :
    ∃ (Y : ClosedOrientedManifold.{0} 1) (ι : Y → EuclideanSpace ℝ (Fin 2)),
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ι ∧
      range ι = sphere (EuclideanSpace.single 0 (3 : ℝ)) 1 ∧
      ∀ (y : Y) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)),
        b.orientation = Y.orientation.toFun y ↔
          (ι y 0 - 3) *
              WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι y (b 0)) 1 -
            ι y 1 * WithLp.ofLp (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι y (b 0)) 0 < 0 := by
  refine ⟨⟨PlaneCircles.Circles 1, PlaneCircles.ccwOrientation.neg⟩, Subtype.val,
    PlaneCircles.isSmoothEmbedding_val, ?_, circle_orientation_neg_iff⟩
  rw [Subtype.range_val]
  simp [PlaneCircles.circlesSet]

/-- Example (the empty manifold, the unit object of `Cob(d)`). In every dimension the empty
space is a closed oriented manifold. -/
theorem exists_empty (n : ℕ) : ∃ Y : ClosedOrientedManifold.{0} n, IsEmpty Y := by
  let _ : TopologicalSpace Empty := ⊥
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Empty := ChartedSpace.empty _ _
  exact ⟨⟨Empty, ⟨fun x => x.elim, fun x => x.elim⟩⟩, (inferInstance : IsEmpty Empty)⟩

/-- A closed manifold has no boundary. -/
theorem boundary_eq_empty (Y : ClosedOrientedManifold.{u} n) : (𝓡 n).boundary Y = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- Orientation matters: a nonempty closed oriented manifold is not equal to the same manifold
with the reversed orientation (the object `Σ*` of the source). -/
theorem mk_neg_ne (Y : ClosedOrientedManifold.{u} n) [Nonempty Y] :
    (⟨Y, Y.orientation.neg⟩ : ClosedOrientedManifold.{u} n) ≠ Y := by
  obtain ⟨C, o⟩ := Y
  intro h
  have ho : o.neg = o := by injection h
  obtain ⟨y⟩ := (inferInstance : Nonempty C)
  exact Module.Ray.ne_neg_self (o.toFun y) (congrArg (fun p => p.toFun y) ho).symm

/-- A closed oriented manifold is second countable: this need not be asked separately. -/
theorem secondCountableTopology (Y : ClosedOrientedManifold.{u} n) : SecondCountableTopology Y :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) Y

/-- Something that fails it: Euclidean space of positive dimension is not compact, so it is the
space of no closed oriented manifold. -/
theorem isEmpty_homeomorph_euclideanSpace (Y : ClosedOrientedManifold.{u} (n + 1)) :
    IsEmpty (Y ≃ₜ EuclideanSpace ℝ (Fin (n + 1))) := by
  refine ⟨fun φ => ?_⟩
  have h1 : CompactSpace (EuclideanSpace ℝ (Fin (n + 1))) := φ.compactSpace
  have h2 : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h => by simpa using congrArg (fun v => v 0) h⟩⟩
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin (n + 1)))).noncompact_univ
    isCompact_univ

/-- A closed oriented 0-manifold is a finite set of points. -/
theorem finite_of_dim_zero (Y : ClosedOrientedManifold.{u} 0) : Finite Y := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  have : DiscreteTopology Y := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y
  exact finite_of_compact_of_discrete

/-- Example (the two points `pt₊` and `pt₋`, the one-point objects of `Cob(1)`). The one-point
manifold is a closed oriented 0-manifold in two ways: with the positive and with the negative
orientation of its tangent space `0`. -/
theorem exists_point :
    (∃ Y : ClosedOrientedManifold.{0} 0, Nonempty (Unit ≃ Y) ∧
      ∀ y : Y, Y.orientation.toFun y = positiveOrientation) ∧
    ∃ Y : ClosedOrientedManifold.{0} 0, Nonempty (Unit ≃ Y) ∧
      ∀ y : Y, Y.orientation.toFun y = -positiveOrientation := by
  have hs : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  have hc : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Finite.compactSpace
  obtain ⟨o, ho⟩ := TangentOrientation.exists_tangentOrientation_const
    (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
  have he : Nonempty (Unit ≃ EuclideanSpace ℝ (Fin 0)) :=
    ⟨⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩⟩
  exact ⟨⟨⟨EuclideanSpace ℝ (Fin 0), o⟩, he, fun y => (ho y).trans (Basis.orientation_isEmpty _)⟩,
    ⟨⟨EuclideanSpace ℝ (Fin 0), o.neg⟩, he,
      fun y => congrArg Neg.neg ((ho y).trans (Basis.orientation_isEmpty _))⟩⟩

end ClosedOrientedManifold

/-!
# Tests for tangent orientations and orientation-preserving maps

* Examples: the standard orientation of `ℝ^d`; the counterclockwise orientation of the unit circle,
  with its criterion in the coordinates of the plane; the closed half-line, a manifold with
  boundary, oriented by the direction of increasing `t`.
* Something that fails it: a sign field on the line that jumps at the origin; an orientation of the
  line of rank `2`. For preservation: the reflection of the line, and the identity from an
  orientation to its negative.
* Properties: a connected manifold has at most two orientations, a given one and its negative,
  and they differ on a nonempty one; the empty manifold has exactly one; a tangent orientation
  gives a `ManifoldOrientation` and is the same thing as a `Manifold.Orientation`, the two
  orientations read in charts, and `Manifold.Orientation.Preserves` is `IsPreservedBy` together
  with invertibility of the derivative; a map preserves orientation exactly when its derivative,
  wherever it is invertible, pushes the one orientation to the other, which between standard
  orientations of `ℝ^d` says that the Jacobian determinant is nowhere negative.
-/

namespace TangentOrientationSanity

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] UnitCircle.factFinrankOneAddOne UnitCircle.factFinrankTwo

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I 1 N] {m : ℕ}

/-- The standard orientation of `ℝ^d`, at every point that of the standard basis. -/
def std (d : ℕ) : TangentOrientation (𝓡 d) (EuclideanSpace ℝ (Fin d)) d where
  toFun _ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation
  exists_frame _ := ⟨univ, Filter.univ_mem,
    fun i x => ⟨x, (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i⟩,
    fun _ => (TangentOrientation.continuous_constSection _).continuousOn, true,
    fun _ _ => ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis, fun _ => ⟨rfl, rfl⟩,
      iff_of_true rfl rfl⟩⟩

/-- The counterclockwise orientation of the unit circle in `ℝ²`. -/
def circle : TangentOrientation (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 :=
  UnitCircle.circleOrientationOf UnitCircle.circFrame

/-- Value: on the unit circle a tangent vector is positive exactly when its image in the plane
points counterclockwise, that is, has positive inner product with the quarter turn of the
position vector. -/
theorem circle_positive_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x)) :
    b.orientation = circle.toFun x ↔
      0 < inner ℝ (UnitCircle.stdOr.rightAngleRotation (x : EuclideanSpace ℝ (Fin 2)))
        (mvfderiv (𝓡 1) (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) x (b 0)) :=
  UnitCircle.isCcwCircle x b

/-- Characterisation: a connected manifold has at most two orientations, a given one and its
negative. -/
theorem eq_or_eq_neg_of_preconnected [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (o o' : TangentOrientation I M m) :
    o' = o ∨ o' = o.neg :=
  TangentOrientation.eq_or_eq_neg o o'

/-- Characterisation: on a nonempty manifold an orientation and its negative differ, so a
nonempty connected oriented manifold has exactly two orientations. -/
theorem neg_ne [Nonempty M] (o : TangentOrientation I M m) : o.neg ≠ o := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact fun h => TangentOrientation.neg_toFun_ne o x (congrArg (fun p => p.toFun x) h)

/-- Characterisation: reversing the orientation twice gives it back. -/
theorem neg_neg (o : TangentOrientation I M m) : o.neg.neg = o :=
  TangentOrientation.ext_toFun fun x => _root_.neg_neg (o.toFun x)

/-- Value: `ℝ^d` has exactly the standard orientation and its negative. -/
theorem eq_std_or_eq_neg (d : ℕ) (o : TangentOrientation (𝓡 d) (EuclideanSpace ℝ (Fin d)) d) :
    o = std d ∨ o = (std d).neg :=
  TangentOrientation.eq_or_eq_neg (std d) o

/-- Value: a frame `(v, w)` of the plane is positive for the standard orientation exactly when
`v₁ w₂ - v₂ w₁ > 0`. -/
theorem std_plane_positive_iff (x : EuclideanSpace ℝ (Fin 2))
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    b.orientation = (std 2).toFun x ↔
      0 < WithLp.ofLp (b 0) 0 * WithLp.ofLp (b 1) 1 -
        WithLp.ofLp (b 0) 1 * WithLp.ofLp (b 1) 0 := by
  have aux : ∀ c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      c.orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ↔
        0 < c 0 0 * c 1 1 - c 0 1 * c 1 0 := fun c => by
    have h : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det c =
        c 0 0 * c 1 1 - c 0 1 * c 1 0 := by
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp only [Basis.toMatrix_apply]
      have hr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr v i = v i := fun v i => by simp
      rw [hr, hr, hr, hr]
      ring
    rw [← h, eq_comm]
    exact Basis.orientation_eq_iff_det_pos _ c
  exact aux b

/-- Value: in the standard orientation of the plane the frame `(e₁, e₂)` is positive and the
frame `(e₂, e₁)` is negative. -/
theorem std_plane_frames (x : EuclideanSpace ℝ (Fin 2))
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    (b 0 = EuclideanSpace.single 0 1 → b 1 = EuclideanSpace.single 1 1 →
      b.orientation = (std 2).toFun x) ∧
    (b 0 = EuclideanSpace.single 1 1 → b 1 = EuclideanSpace.single 0 1 →
      b.orientation = -(std 2).toFun x) := by
  refine ⟨fun h0 h1 => (std_plane_positive_iff x b).2 ?_, fun h0 h1 => ?_⟩
  · rw [h0, h1]
    simp
  · have h2 : b.orientation ≠ (std 2).toFun x := fun h => by
      have h3 := (std_plane_positive_iff x b).1 h
      rw [h0, h1] at h3
      simp at h3
      exact absurd h3 (by norm_num)
    rcases TangentOrientation.eq_or_eq_neg_basis b ((std 2).toFun x) with h | h
    · exact absurd h.symm h2
    · exact ((congrArg Neg.neg h).trans (_root_.neg_neg b.orientation)).symm

/-- Value: the circle has exactly the counterclockwise orientation and its negative. -/
theorem eq_circle_or_eq_neg
    (o : TangentOrientation (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1) :
    o = circle ∨ o = circle.neg := by
  have h1 : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.one_lt_two
  have := isPreconnected_iff_preconnectedSpace.1
    (isConnected_sphere h1 (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one).isPreconnected
  exact TangentOrientation.eq_or_eq_neg circle o

/-- Example with boundary: on the closed half-line `[0, ∞)`, a manifold with boundary in the model
of a one-dimensional cobordism, the direction of increasing `t` is an orientation: a tangent
vector is positive exactly when its `t`-coordinate is positive. -/
theorem halfLine_positive_iff (x : TangentOrientation.HalfLine.Ray)
    (c : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x)) :
    c.orientation = (TangentOrientation.HalfLine.orientation false).toFun x ↔
      0 < WithLp.ofLp (Prod.snd (c 0)) 0 :=
  TangentOrientation.HalfLine.frame_orientation_eq_iff c

/-- Value: the closed half-line has exactly two orientations, the direction of increasing `t` and
the direction of decreasing `t`. -/
theorem eq_halfLine_or_eq_neg
    (o : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) TangentOrientation.HalfLine.Ray (0 + 1)) :
    o = TangentOrientation.HalfLine.orientation false ∨
      o = (TangentOrientation.HalfLine.orientation false).neg :=
  TangentOrientation.eq_or_eq_neg _ o

/-- Non-instance: a sign field on the line that jumps at the origin, positive on `x ≥ 0` and
negative on `x < 0`, is not an orientation: an orientation is locally constant in continuous
frames. -/
theorem not_exists_discontinuous :
    ¬ ∃ o : TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 1, ∀ x, o.toFun x =
      if 0 ≤ x 0 then (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation
      else -(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
  rintro ⟨o, ho⟩
  have h0 := ho 0
  have h1 := ho (EuclideanSpace.single 0 (-1))
  rw [if_pos (by simp)] at h0
  rw [if_neg (by simp)] at h1
  rcases eq_std_or_eq_neg 1 o with rfl | rfl
  · exact Module.Ray.ne_neg_self _ h1
  · exact Module.Ray.ne_neg_self _ h0.symm

/-- Characterisation: on a nonempty manifold the rank of an orientation is the dimension of the
model vector space. -/
theorem finrank_eq_of_nonempty [Nonempty M] (o : TangentOrientation I M m) : finrank ℝ E = m :=
  o.finrank_eq

/-- Non-instance: the rank of an orientation is the dimension of the manifold; the line has no
orientation of rank `2`. -/
theorem isEmpty_rank_two : IsEmpty (TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 2) :=
  ⟨fun o => absurd (o.finrank_eq.symm.trans finrank_euclideanSpace_fin) (by decide)⟩

/-- Degenerate: the empty manifold has exactly one orientation, of any rank. -/
theorem nonempty_unique_of_isEmpty [IsEmpty M] : Nonempty (Unique (TangentOrientation I M m)) :=
  ⟨{ default := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
     uniq := fun _ => TangentOrientation.ext_toFun fun x => isEmptyElim x }⟩

/-- Agreement: a tangent orientation is an orientation of the manifold in the sense of charts
(`ManifoldOrientation`): the same orientations of the tangent spaces, and the charts carry
positive frames at nearby points to positive frames. -/
theorem exists_manifoldOrientation [FiniteDimensional ℝ E] (o : TangentOrientation I M m)
    (hm : finrank ℝ E = m) :
    ∃ o' : ManifoldOrientation I M,
      ∀ x, Orientation.reindex ℝ E (finCongr hm) (o'.toFun x) = o.toFun x :=
  TangentManifoldOrientation.exists_manifoldOrientation o hm

/-- Agreement: a field of orientations of the tangent spaces is a tangent orientation exactly
when it is an orientation read in charts (`Manifold.Orientation`): the derivatives of the changes
of coordinates carry the orientation at nearby points to the orientation at the point. -/
theorem exists_toFun_eq_iff_orientation [FiniteDimensional ℝ E]
    (r : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    (∃ o : TangentOrientation I M (finrank ℝ E), o.toFun = r) ↔
      ∃ o' : Manifold.Orientation I M, o'.toFun = r :=
  TangentOrientation.exists_toFun_eq_iff_orientation r

/-- Agreement: the standard orientation of `ℝ^d` is, at every point, the standard orientation
`Manifold.Orientation.euclidean d` of Euclidean space. -/
theorem std_toFun_eq_euclidean (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (std d).toFun x = Orientation.reindex ℝ (EuclideanSpace ℝ (Fin d))
      (finCongr finrank_euclideanSpace_fin) ((Manifold.Orientation.euclidean d).toFun x) := by
  change (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation =
    Orientation.reindex ℝ (EuclideanSpace ℝ (Fin d)) (finCongr finrank_euclideanSpace_fin)
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin d))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation)
  have h : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm =
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).symm := rfl
  rw [h, ← Orientation.reindex_symm, Equiv.apply_symm_apply]

/-- Characterisation: the identity preserves every orientation. -/
theorem isPreservedBy_id (o : TangentOrientation I M m) : o.IsPreservedBy o id := by
  refine (TangentOrientation.isPreservedBy_iff_map o o id).2 fun x A hA => ?_
  obtain rfl : A = LinearEquiv.refl ℝ (TangentSpace I x) := LinearEquiv.ext fun w => by
    rw [hA, mfderiv_id]
    rfl
  rw [Orientation.map_refl]
  rfl

/-- Value: the identity of the line preserves each of its orientations. -/
theorem isPreservedBy_id_line (o : TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 1) :
    o.IsPreservedBy o id :=
  isPreservedBy_id o

/-- Non-instance: on a nonempty manifold the identity does not carry an orientation to its
negative. -/
theorem not_isPreservedBy_id_neg [Nonempty M] (o : TangentOrientation I M m) :
    ¬ o.IsPreservedBy o.neg id := by
  obtain ⟨x⟩ := ‹Nonempty M›
  intro h
  have h1 := (TangentOrientation.isPreservedBy_iff_map o o.neg id).1 h x
    (LinearEquiv.refl ℝ (TangentSpace I x)) fun w => by rw [mfderiv_id]; rfl
  rw [Orientation.map_refl] at h1
  exact TangentOrientation.neg_toFun_ne o x h1.symm

/-- Characterisation: a map preserves orientation exactly when its derivative, at each point
where it is a linear isomorphism, carries the orientation of the source to that of the target
(the orientation of the source is the pull-back of that of the target). -/
theorem isPreservedBy_iff_map (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (f : M → N) :
    o.IsPreservedBy o' f ↔ ∀ (x : M) (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x)),
      (∀ w, A w = mfderiv I I f x w) →
        Orientation.map (Fin m) A (o.toFun x) = o'.toFun (f x) :=
  TangentOrientation.isPreservedBy_iff_map o o' f

/-- Agreement: for tangent orientations read as orientations in charts, a map preserves them in
the sense of `Manifold.Orientation.Preserves` exactly when it preserves them as tangent
orientations and its derivative is a linear isomorphism at every point. -/
theorem preserves_toChartOrientation_iff [FiniteDimensional ℝ E]
    (o : TangentOrientation I M (finrank ℝ E)) (o' : TangentOrientation I N (finrank ℝ E))
    (f : M → N) :
    o.toChartOrientation.Preserves o'.toChartOrientation f ↔
      o.IsPreservedBy o' f ∧ ∀ x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x),
        ∀ v, A v = mfderiv I I f x v :=
  TangentOrientation.preserves_toChartOrientation_iff o o' f

/-- The usual notion given back: a diffeomorphism preserves two tangent orientations exactly when
it preserves them as orientations in charts, which asks at every point that the differential be a
linear isomorphism carrying the one orientation to the other. -/
theorem preserves_toChartOrientation_iff_diffeomorph [FiniteDimensional ℝ E]
    (o : TangentOrientation I M (finrank ℝ E)) (o' : TangentOrientation I N (finrank ℝ E))
    (φ : Diffeomorph I I M N ∞) :
    o.toChartOrientation.Preserves o'.toChartOrientation φ ↔ o.IsPreservedBy o' φ := by
  refine (TangentOrientation.preserves_toChartOrientation_iff o o' φ).trans
    (and_iff_left fun x => ?_)
  exact ⟨(φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv, fun _ => rfl⟩

/-- The usual notion given back: a map with injective differentials, as an immersion between
manifolds of one dimension has, preserves two tangent orientations exactly when it preserves them
as orientations in charts. -/
theorem preserves_toChartOrientation_iff_of_injective [FiniteDimensional ℝ E]
    (o : TangentOrientation I M (finrank ℝ E)) (o' : TangentOrientation I N (finrank ℝ E))
    (f : M → N) (hf : ∀ x, Function.Injective (mfderiv I I f x)) :
    o.toChartOrientation.Preserves o'.toChartOrientation f ↔ o.IsPreservedBy o' f := by
  refine (TangentOrientation.preserves_toChartOrientation_iff o o' f).trans
    (and_iff_left fun x => ?_)
  let L : E →L[ℝ] E := mfderiv I I f x
  let A : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo L.toLinearMap (hf x)
  exact ⟨A, fun _ => rfl⟩

/-- Characterisation: reversing both orientations does not change which maps preserve them. -/
theorem isPreservedBy_neg_neg_iff (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (f : M → N) : o.neg.IsPreservedBy o'.neg f ↔ o.IsPreservedBy o' f := by
  rw [TangentOrientation.isPreservedBy_iff_map, TangentOrientation.isPreservedBy_iff_map]
  refine forall₃_congr fun x A hA => ?_
  change Orientation.map (Fin m) A (-o.toFun x) = -o'.toFun (f x) ↔ _
  rw [Orientation.map_neg]
  exact @neg_inj (Orientation ℝ (TangentSpace I (f x)) (Fin m)) _ _ _

/-- Characterisation: a map that preserves orientation and whose derivative is everywhere a
linear isomorphism determines the orientation of its source from that of its target. -/
theorem eq_of_isPreservedBy (o₁ o₂ : TangentOrientation I M m) (o' : TangentOrientation I N m)
    (f : M → N)
    (hf : ∀ x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x), ∀ w, A w = mfderiv I I f x w)
    (h₁ : o₁.IsPreservedBy o' f) (h₂ : o₂.IsPreservedBy o' f) : o₁ = o₂ := by
  refine TangentOrientation.ext_toFun fun x => ?_
  obtain ⟨A, hA⟩ := hf x
  exact (Orientation.map (Fin m) A).injective
    (((TangentOrientation.isPreservedBy_iff_map o₁ o' f).1 h₁ x A hA).trans
      ((TangentOrientation.isPreservedBy_iff_map o₂ o' f).1 h₂ x A hA).symm)

/-- Value: between standard orientations of `ℝ^d`, a map preserves orientation exactly when its
Jacobian determinant is nowhere negative; at points where the derivative is not invertible
nothing is asked. -/
theorem isPreservedBy_std_iff (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (std d).IsPreservedBy (std d) f ↔ ∀ x, 0 ≤ LinearMap.det
      (fderiv ℝ f x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  TangentOrientation.isPreservedBy_iff_det_nonneg (std d) (std d) _ (fun _ => rfl) (fun _ => rfl) f

/-- Value: a linear automorphism of `ℝ^d` preserves the standard orientation exactly when its
determinant is positive. -/
theorem isPreservedBy_std_linear_iff (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (std d).IsPreservedBy (std d) A ↔ 0 < LinearMap.det
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [isPreservedBy_std_iff]
  have hA : ∀ x, (fderiv ℝ A x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := fun x => by
    rw [A.fderiv]
    rfl
  have hne : LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  exact ⟨fun h => lt_of_le_of_ne (hA 0 ▸ h 0) (Ne.symm hne), fun h x => (hA x).symm ▸ h.le⟩

/-- Value: a diffeomorphism of `ℝ^d` preserves the standard orientation exactly when its Jacobian
determinant is everywhere positive. -/
theorem isPreservedBy_std_diffeomorph_iff (d : ℕ)
    (φ : Diffeomorph (𝓡 d) (𝓡 d) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞) :
    (std d).IsPreservedBy (std d) φ ↔ ∀ x, 0 < LinearMap.det
      (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [isPreservedBy_std_iff]
  refine ⟨fun h x => lt_of_le_of_ne (h x) (Ne.symm ?_), fun h x => (h x).le⟩
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    φ.mfderivToContinuousLinearEquiv (by simp) x
  have he : (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (e.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine LinearMap.ext fun v => ?_
    change fderiv ℝ φ x v = mfderiv (𝓡 d) (𝓡 d) φ x v
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he]
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

/-- Non-instance: the reflection `x ↦ -x` of the line reverses its standard orientation. -/
theorem not_isPreservedBy_neg_line : ¬ (std 1).IsPreservedBy (std 1) fun x => -x := by
  rw [isPreservedBy_std_iff]
  intro h
  have h0 := h 0
  have hd : (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) => -x) 0 :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = (-1 : ℝ) • LinearMap.id := by
    rw [fderiv_fun_neg, fderiv_fun_id]
    ext w
    simp
  rw [hd, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id] at h0
  norm_num at h0

/-- Value: the same reflection `x ↦ -x` preserves the standard orientation of the plane, where it
is a half turn. -/
theorem isPreservedBy_neg_plane : (std 2).IsPreservedBy (std 2) fun x => -x := by
  rw [isPreservedBy_std_iff]
  intro x
  have hd : (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => -x) x :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = (-1 : ℝ) • LinearMap.id := by
    rw [fderiv_fun_neg, fderiv_fun_id]
    ext w
    simp
  rw [hd, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]
  norm_num

/-- Value: the reflection of the line carries its standard orientation to the negative one. -/
theorem isPreservedBy_neg_line_neg : (std 1).IsPreservedBy (std 1).neg fun x => -x := by
  rw [TangentOrientation.isPreservedBy_iff_det_nonpos (std 1) (std 1).neg _ (fun _ => rfl)
    (fun _ => rfl)]
  intro x
  have hd : (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) => -x) x :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = (-1 : ℝ) • LinearMap.id := by
    rw [fderiv_fun_neg, fderiv_fun_id]
    ext w
    simp
  rw [hd, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]
  norm_num

end

end TangentOrientationSanity

/-!
# Tests for cobordisms

* Example: the product bordism `pt₊ × [0, 1] : pt₊ → pt₊`, the oriented unit interval over a
  point entered at `0` and left at `1`; at its outgoing end the positive vectors point out of
  it, at its incoming end they point into it.
* Something that fails it: the end `1` of that oriented interval is not an outgoing negative
  point, and its end `0` is not an incoming negative point; the half-space `ℝⁿ × [0, ∞)`, which
  is not compact, is the manifold of no cobordism (so the half-line is not a cobordism from a
  point to the empty manifold).
* The convention in dimension two, where outward-last and outward-first differ: the edge of the
  half-plane `ℝ × [0, ∞)` with its standard orientation is the line with the reversed
  orientation, and not the line with the standard orientation.
* Properties: the two ends are embedded closed subsets of the boundary; a cobordism between
  empty manifolds has no boundary; in dimension one a cobordism leaves its positive incoming
  points and arrives at its positive outgoing points along its orientation.
* The dual cobordism: the same manifold with the opposite orientation, read backwards; the dual
  of the interval is the interval entered at `1` and left at `0`, another cobordism, which the
  reflection `t ↦ 1 - t` carries to the interval, so that the class of the interval is its own
  dual; taking duals twice gives back the cobordism and its class; in dimension one the dual
  arrives at the positive incoming points of the cobordism along its own orientation; on a
  connected cobordism the orientation of the dual is fixed by its value at one point; the duals
  of the classes of the straight and of the crossing strands differ; the dual of a sphere with
  `j` incoming and `k` outgoing holes has `k` incoming and `j` outgoing holes, so that the dual
  of the ball from the sphere to the empty manifold is the ball from the empty manifold to the
  sphere, and the dual of a pair of pants is the pair of pants read backwards.
* Classes: over two positive points, the two unit intervals that join each point to itself and
  the two that join each point to the other are not diffeomorphic and have different classes; a
  family of two such strands is determined up to diffeomorphism by the way it joins the points.
* Gluing: the interval is glued from its two halves; gluing commutes with duals and is kept by
  diffeomorphisms; the common end lies off the boundary of the glued cobordism; the interval is
  not glued from two cobordisms along the empty manifold; gluing two families of strands
  composes the ways in which they join the points.
-/

namespace ClosedOrientedManifold

open Set Topology Module Manifold Fact.Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

/-- Example (the point `pt₊`). The one-point manifold with the positive orientation of its
tangent space `0`. -/
def ptPlus : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    Finite.compactSpace
  orientation := ⟨fun _ => positiveOrientation, IntervalOverPoint.exists_frame_of_dim_zero _⟩

/-- Example (the point `pt₋`). The one-point manifold with the negative orientation of its
tangent space `0`. -/
def ptMinus : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    Finite.compactSpace
  orientation := ⟨fun _ => -positiveOrientation, IntervalOverPoint.exists_frame_of_dim_zero _⟩

/-- Example (two positive points). The disjoint union of two copies of `pt₊`. -/
def twoPoints : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    Finite.compactSpace
  orientation := ⟨fun _ => positiveOrientation, IntervalOverPoint.exists_frame_of_dim_zero _⟩

/-- The exchange of the two points. -/
def swapPoints : twoPoints ≃ₜ twoPoints :=
  Homeomorph.sumComm (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))

namespace Cobordism

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

/-- The incoming end is embedded: no two points of `Y₀` meet in the cobordism. -/
theorem injective_inclIn (W : Cobordism Y₀ Y₁) : Function.Injective W.inclIn :=
  W.isSmoothEmbedding_inclIn.isEmbedding.injective

/-- The outgoing end is embedded: no two points of `Y₁` meet in the cobordism. -/
theorem injective_inclOut (W : Cobordism Y₀ Y₁) : Function.Injective W.inclOut :=
  W.isSmoothEmbedding_inclOut.isEmbedding.injective

/-- The incoming end lies in the boundary of the cobordism. -/
theorem range_inclIn_subset_boundary (W : Cobordism Y₀ Y₁) :
    range W.inclIn ⊆ (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).boundary W.W :=
  W.range_union ▸ subset_union_left

/-- The outgoing end lies in the boundary of the cobordism. -/
theorem range_inclOut_subset_boundary (W : Cobordism Y₀ Y₁) :
    range W.inclOut ⊆ (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).boundary W.W :=
  W.range_union ▸ subset_union_right

/-- The incoming end is a closed subset of the cobordism. -/
theorem isClosed_range_inclIn (W : Cobordism Y₀ Y₁) : IsClosed (range W.inclIn) :=
  (isCompact_range W.isSmoothEmbedding_inclIn.isEmbedding.continuous).isClosed

/-- The outgoing end is a closed subset of the cobordism. -/
theorem isClosed_range_inclOut (W : Cobordism Y₀ Y₁) : IsClosed (range W.inclOut) :=
  (isCompact_range W.isSmoothEmbedding_inclOut.isEmbedding.continuous).isClosed

/-- A cobordism between empty manifolds is a closed manifold: it has no boundary. -/
theorem boundary_eq_empty_of_isEmpty (W : Cobordism Y₀ Y₁) [IsEmpty Y₀] [IsEmpty Y₁] :
    (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).boundary W.W = ∅ := by
  rw [← W.range_union, range_eq_empty, range_eq_empty, union_empty]

/-- Something that fails it: a cobordism is compact, so the half-space `ℝⁿ × [0, ∞)` is the
manifold of no cobordism. In particular the half-line `[0, ∞)`, a manifold whose boundary is one
point, is not a cobordism from a point to the empty manifold. -/
theorem isEmpty_homeomorph_modelHalfSpace (W : Cobordism Y₀ Y₁) :
    IsEmpty (W.W ≃ₜ ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :=
  ⟨fun e => EuclideanHalfSpace.not_compactSpace_modelProd n e.compactSpace⟩

/-- In dimension one a cobordism leaves its positive incoming points along its orientation: at
an incoming point of positive sign no tangent vector that points out of the cobordism is
positive. -/
theorem orientation_ne_of_inclIn_of_pos {Y₀ Y₁ : ClosedOrientedManifold.{u} 0}
    (W : Cobordism Y₀ Y₁) (y : Y₀) (hy : Y₀.orientation.toFun y = positiveOrientation)
    (c : Basis (Fin 1) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) (W.inclIn y)))
    (hc : WithLp.ofLp (c 0).2 0 < 0) : c.orientation ≠ W.orientation.toFun (W.inclIn y) := by
  have hs : Subsingleton (TangentSpace (𝓡 0) y) :=
    ⟨fun a b => IntervalOverPoint.subsingleton_euclidean_zero.elim a b⟩
  intro h
  have h2 : (Basis.empty _ : Basis (Fin 0) ℝ (TangentSpace (𝓡 0) y)).orientation =
      -Y₀.orientation.toFun y :=
    (W.isBoundaryOrientation_in y c (Basis.empty _) (fun i => i.elim0) hc).1 h
  rw [Basis.orientation_isEmpty, hy] at h2
  exact Module.Ray.ne_neg_self _ h2

/-- In dimension one a cobordism arrives at its positive outgoing points along its orientation:
at an outgoing point of positive sign every tangent vector that points out of the cobordism is
positive. -/
theorem orientation_eq_of_inclOut_of_pos {Y₀ Y₁ : ClosedOrientedManifold.{u} 0}
    (W : Cobordism Y₀ Y₁) (y : Y₁) (hy : Y₁.orientation.toFun y = positiveOrientation)
    (c : Basis (Fin 1) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) (W.inclOut y)))
    (hc : WithLp.ofLp (c 0).2 0 < 0) : c.orientation = W.orientation.toFun (W.inclOut y) := by
  have hs : Subsingleton (TangentSpace (𝓡 0) y) :=
    ⟨fun a b => IntervalOverPoint.subsingleton_euclidean_zero.elim a b⟩
  refine (W.isBoundaryOrientation_out y c (Basis.empty _) (fun i => i.elim0) hc).2 ?_
  rw [Basis.orientation_isEmpty, hy]

/-- Example (the oriented unit interval). The interval over a point with the orientation for
which the direction of increasing parameter is positive. -/
def intervalOrientation : TangentOrientation (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1))
    (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) 1 :=
  ⟨IntervalOverPoint.stdOrientation, IntervalOverPoint.exists_frame_stdOrientation⟩

/-- Example (the product bordism `pt₊ × [0, 1] : pt₊ → pt₊` of `Cob(1)`). The oriented unit
interval over the point, entered at `0` and left at `1`. -/
def interval : Cobordism ptPlus ptPlus where
  W := EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1
  orientation := intervalOrientation
  inclIn y := (y, ⊥)
  inclOut y := (y, ⊤)
  isSmoothEmbedding_inclIn := IntervalOverPoint.isSmoothEmbedding_prodMk_bot
  isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_prodMk_top
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    exact one_ne_zero (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
  range_union := by
    rw [IntervalOverPoint.boundary_eq]
    ext x
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl ⟨x.1, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨x.1, Prod.ext rfl h.symm⟩
  isBoundaryOrientation_in y c e _ hn := by
    refine iff_of_false (fun h => ?_) ?_
    · exact lt_asymm hn ((IntervalOverPoint.orientation_eq_stdOrientation_bot_iff y c).1 h)
    · rw [Basis.orientation_isEmpty]
      exact fun h => Module.Ray.ne_neg_self _ h
  isBoundaryOrientation_out y c e _ hn :=
    iff_of_true ((IntervalOverPoint.orientation_eq_stdOrientation_top_iff y c).2 hn)
      (Basis.orientation_isEmpty _)

/-- The boundary of the example consists of the two ends of the interval. -/
theorem interval_boundary :
    (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)).boundary interval.W = {x | x.2 = ⊥ ∨ x.2 = ⊤} :=
  IntervalOverPoint.boundary_eq

/-- The example is entered at the end `0` of the interval. -/
theorem interval_inclIn (y : ptPlus) : interval.inclIn y = (y, ⊥) := rfl

/-- The example is left at the end `1` of the interval. -/
theorem interval_inclOut (y : ptPlus) : interval.inclOut y = (y, ⊤) := rfl

/-- In the example, the positive tangent vectors at the outgoing end are those that point out
of the interval. -/
theorem interval_orientation_inclOut_iff (y : ptPlus)
    (c : Basis (Fin 1) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1))
      (interval.inclOut y))) :
    c.orientation = interval.orientation.toFun (interval.inclOut y) ↔
      WithLp.ofLp (c 0).2 0 < 0 :=
  IntervalOverPoint.orientation_eq_stdOrientation_top_iff y c

/-- In the example, the positive tangent vectors at the incoming end are those that point into
the interval. -/
theorem interval_orientation_inclIn_iff (y : ptPlus)
    (c : Basis (Fin 1) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1))
      (interval.inclIn y))) :
    c.orientation = interval.orientation.toFun (interval.inclIn y) ↔
      0 < WithLp.ofLp (c 0).2 0 :=
  IntervalOverPoint.orientation_eq_stdOrientation_bot_iff y c

/-- Something that fails it: the end `1` of the oriented interval is not an outgoing negative
point, because its outward vector is positive. -/
theorem not_isBoundaryOrientation_top_ptMinus :
    ¬ intervalOrientation.IsBoundaryOrientation
      (fun y : ptMinus => ((y, ⊤) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1))
      ptMinus.orientation.toFun := by
  intro h
  obtain ⟨c, hc⟩ := IntervalOverPoint.exists_basis_coord (r := -1) (by norm_num)
  have hneg : WithLp.ofLp (c 0).2 0 < 0 := by rw [hc]; norm_num
  let y : ptMinus := (0 : EuclideanSpace ℝ (Fin 0))
  have hs : Subsingleton (TangentSpace (𝓡 0) y) :=
    ⟨fun a b => IntervalOverPoint.subsingleton_euclidean_zero.elim a b⟩
  have h2 : (Basis.empty _ : Basis (Fin 0) ℝ (TangentSpace (𝓡 0) y)).orientation =
      -positiveOrientation :=
    (h y c (Basis.empty _) (fun i => i.elim0) hneg).1
      ((IntervalOverPoint.orientation_eq_stdOrientation_top_iff y c).2 hneg)
  rw [Basis.orientation_isEmpty] at h2
  exact Module.Ray.ne_neg_self _ h2

/-- Something that fails it: the end `0` of the oriented interval is not an incoming negative
point, because its outward vector is negative. -/
theorem not_isBoundaryOrientation_bot_ptMinus :
    ¬ intervalOrientation.IsBoundaryOrientation
      (fun y : ptMinus => ((y, ⊥) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1))
      (fun y => -ptMinus.orientation.toFun y) := by
  intro h
  obtain ⟨c, hc⟩ := IntervalOverPoint.exists_basis_coord (r := -1) (by norm_num)
  have hneg : WithLp.ofLp (c 0).2 0 < 0 := by rw [hc]; norm_num
  let y : ptMinus := (0 : EuclideanSpace ℝ (Fin 0))
  have hs : Subsingleton (TangentSpace (𝓡 0) y) :=
    ⟨fun a b => IntervalOverPoint.subsingleton_euclidean_zero.elim a b⟩
  have h2 : (Basis.empty _ : Basis (Fin 0) ℝ (TangentSpace (𝓡 0) y)).orientation =
      - -(positiveOrientation : Orientation ℝ (TangentSpace (𝓡 0) y) (Fin 0)) :=
    (Basis.orientation_isEmpty _).trans (neg_neg (positiveOrientation : Module.Ray ℝ _)).symm
  exact lt_asymm hneg ((IntervalOverPoint.orientation_eq_stdOrientation_bot_iff y c).1
    ((h y c (Basis.empty _) (fun i => i.elim0) hneg).2 h2))

/-- Example (the standard half-plane). The half-plane `ℝ × [0, ∞)` with the orientation for which
the standard vector of the line followed by the inward vector is a positive basis. -/
def halfPlaneOrientation : TangentOrientation (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) (1 + 1) :=
  ⟨ModelHalfPlane.stdOrientation, ModelHalfPlane.exists_frame_stdOrientation⟩

/-- The outward vector comes last: the edge of the standard half-plane is oriented by the
reversed orientation of the line, since a vector `e` of the line followed by the outward vector
is a positive basis of the half-plane exactly when `e` points in the negative direction. -/
theorem halfPlane_isBoundaryOrientation :
    halfPlaneOrientation.IsBoundaryOrientation ModelHalfPlane.edge
      fun _ => -ModelHalfPlane.lineBasis.orientation :=
  fun y c e hc hout => ModelHalfPlane.orientation_eq_iff_of_outward_last y c e hc hout

/-- Something that fails it: the edge of the standard half-plane is not oriented by the standard
orientation of the line, which is what the outward vector placed first would give. -/
theorem not_halfPlane_isBoundaryOrientation :
    ¬ halfPlaneOrientation.IsBoundaryOrientation ModelHalfPlane.edge
      fun _ => ModelHalfPlane.lineBasis.orientation := by
  intro h
  obtain ⟨c, hc, hout⟩ := ModelHalfPlane.exists_basis_outward_last 0
  exact Module.Ray.ne_neg_self _
    ((ModelHalfPlane.orientation_eq_iff_of_outward_last 0 c ModelHalfPlane.lineBasis hc hout).1
      ((h 0 c ModelHalfPlane.lineBasis hc hout).2 rfl))

/-- The dual cobordism is entered where the cobordism is left. -/
theorem dual_inclIn (W : Cobordism Y₀ Y₁) : W.dual.inclIn = W.inclOut := rfl

/-- The dual cobordism is left where the cobordism is entered. -/
theorem dual_inclOut (W : Cobordism Y₀ Y₁) : W.dual.inclOut = W.inclIn := rfl

/-- The dual cobordism has the opposite orientation at every point. -/
theorem dual_orientation_toFun (W : Cobordism Y₀ Y₁) (x : W.W) :
    W.dual.orientation.toFun x = -W.orientation.toFun x := rfl

/-- Taking the dual twice gives the cobordism back. -/
theorem dual_dual (W : Cobordism Y₀ Y₁) : W.dual.dual = W := by
  have h : W.orientation.neg.neg = W.orientation := TangentOrientationSanity.neg_neg _
  cases W
  simp only [dual]
  congr

/-- The orientation of the dual of a nonempty cobordism is not that of the cobordism. -/
theorem dual_orientation_ne (W : Cobordism Y₀ Y₁) [Nonempty W.W] :
    W.dual.orientation ≠ W.orientation :=
  TangentOrientationSanity.neg_ne W.orientation

/-- The dual runs backwards. In dimension one, at a positive incoming point of a cobordism, which
is an outgoing point of its dual, every tangent vector that points out of the cobordism is
positive for the orientation of the dual. -/
theorem dual_orientation_eq_of_inclOut_of_pos {Y₀ Y₁ : ClosedOrientedManifold.{u} 0}
    (W : Cobordism Y₀ Y₁) (y : Y₀) (hy : Y₀.orientation.toFun y = positiveOrientation)
    (c : Basis (Fin 1) ℝ
      (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) (W.dual.inclOut y)))
    (hc : WithLp.ofLp (c 0).2 0 < 0) :
    c.orientation = W.dual.orientation.toFun (W.dual.inclOut y) :=
  orientation_eq_of_inclOut_of_pos W.dual y hy c hc

/-- In dimension one, at a positive outgoing point of a cobordism, which is an incoming point of
its dual, no tangent vector that points out of the cobordism is positive for the orientation of
the dual. -/
theorem dual_orientation_ne_of_inclIn_of_pos {Y₀ Y₁ : ClosedOrientedManifold.{u} 0}
    (W : Cobordism Y₀ Y₁) (y : Y₁) (hy : Y₁.orientation.toFun y = positiveOrientation)
    (c : Basis (Fin 1) ℝ
      (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) (W.dual.inclIn y)))
    (hc : WithLp.ofLp (c 0).2 0 < 0) :
    c.orientation ≠ W.dual.orientation.toFun (W.dual.inclIn y) :=
  orientation_ne_of_inclIn_of_pos W.dual y hy c hc

/-- On a connected cobordism the orientation of the dual is fixed by its value at one point: an
orientation of the manifold that agrees with it at a point is equal to it. -/
theorem dual_orientation_eq_of_toFun_eq (W : Cobordism Y₀ Y₁) [PreconnectedSpace W.W]
    (o : TangentOrientation (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) W.W (n + 1)) (x : W.W)
    (h : o.toFun x = W.dual.orientation.toFun x) : o = W.dual.orientation := by
  have hW : PreconnectedSpace W.dual.W := ‹PreconnectedSpace W.W›
  rcases TangentOrientation.eq_or_eq_neg W.dual.orientation o with h' | h'
  · exact h'
  · rw [h'] at h
    exact absurd h (TangentOrientation.neg_toFun_ne _ x)

/-- The dual exchanges incoming and outgoing holes: a union of punctured spheres read backwards
is a union of punctured spheres, by the same embedding in `ℝⁿ⁺²`. -/
theorem dual_isPuncturedSpheres (W : Cobordism Y₀ Y₁) {p a b : ℕ} {sIn : Fin a → Fin p}
    {sOut : Fin b → Fin p} (h : W.IsPuncturedSpheres sIn sOut) :
    W.dual.IsPuncturedSpheres sOut sIn := by
  obtain ⟨f, c, r, hf, hr0, hr1, hc, hcc, hrange, hin, hout⟩ := h
  refine ⟨f, c ∘ Sum.swap, r, hf, hr0, hr1, ?_,
    fun β γ hne => hcc _ _ (Sum.swap_leftInverse.injective.ne hne), ?_, hout, hin⟩
  · rintro (β | β)
    · exact hc (.inr β)
    · exact hc (.inl β)
  · refine hrange.trans (Set.ext fun x => and_congr_right fun _ => ?_)
    exact ⟨fun h β => h _, fun h β => by simpa using h β.swap⟩

/-- Example (balls and pairs of pants, in every dimension). The dual of a sphere with `j`
incoming and `k` outgoing holes is a sphere with `k` incoming and `j` outgoing holes: the dual of
the ball from the sphere to the empty manifold (`j = 1`, `k = 0`) is the ball from the empty
manifold to the sphere, and the dual of the pair of pants with one incoming end (`j = 1`,
`k = 2`) is the pair of pants with one outgoing end. -/
theorem dual_isElementary_iff (W : Cobordism Y₀ Y₁) (j k : ℕ) :
    W.dual.IsElementary k j ↔ W.IsElementary j k :=
  ⟨fun h => dual_dual W ▸ dual_isPuncturedSpheres W.dual h, dual_isPuncturedSpheres W⟩

/-- The arc `[0, 1]` from the empty manifold to its two ends `S⁰` is the circle with one outgoing
hole: `t ↦ γ (63/16 * (2 t - 1))` carries it onto the unit circle outside the disc of radius
`32/65` about `(1, 0)`, its ends going to the rim. -/
theorem arcOut_isElementary : arcOut.IsElementary 0 1 := by
  have h00 : EuclideanSpace.single (0 : Fin 2) (0 : ℝ) = 0 := by ext i; simp
  refine ⟨ArcInCircle.arc, fun _ => ArcInCircle.pole, ArcInCircle.radius,
    ArcInCircle.isSmoothEmbedding_arc, by norm_num [ArcInCircle.radius],
    by norm_num [ArcInCircle.radius], fun β => ?_, fun β γ h => ?_, ?_, ?_, ?_⟩
  · simp [ArcInCircle.pole, Fin.fin_one_eq_zero, h00]
  · rcases β with β | β <;> rcases γ with γ | γ <;> first | exact β.elim0 | exact γ.elim0 | skip
    exact absurd (congrArg Sum.inr (Subsingleton.elim β γ)) h
  · ext x
    have h := Set.ext_iff.1 ArcInCircle.range_arc x
    refine h.trans ⟨fun ⟨h1, h2⟩ => ⟨⟨0, by simpa [h00] using h1⟩, fun _ => h2⟩,
      fun ⟨⟨i, h1⟩, h2⟩ => ⟨by simpa [Fin.fin_one_eq_zero, h00] using h1, h2 (.inr 0)⟩⟩
  · refine Set.ext fun x => ⟨?_, fun ⟨α, _⟩ => α.elim0⟩
    rintro ⟨y, -⟩
    exact (empty.instIsEmpty 0).elim y
  · ext x
    have h := ArcInCircle.mem_range_ends_iff x
    have := IntervalOverPoint.subsingleton_euclidean_zero
    constructor
    · rintro ⟨y | y, rfl⟩
      · obtain rfl : y = 0 := Subsingleton.elim _ _
        exact ⟨0, by simpa [arcOut, h00] using (h.1 (Or.inr rfl))⟩
      · obtain rfl : y = 0 := Subsingleton.elim _ _
        exact ⟨0, by simpa [arcOut, h00] using (h.1 (Or.inl rfl))⟩
    · rintro ⟨α, h1, h2⟩
      rcases h.2 ⟨h1, by simpa [h00] using h2⟩ with e | e
      · exact ⟨Sum.inr 0, e.symm⟩
      · exact ⟨Sum.inl 0, e.symm⟩

/-- Example (the ball `M₀¹` in dimension one). There is an elementary cobordism with one outgoing
and no incoming hole, and it goes from the empty manifold to a nonempty one. -/
theorem exists_isElementary_zero_one :
    ∃ (Y₀ Y₁ : ClosedOrientedManifold.{0} 0) (W : Cobordism Y₀ Y₁),
      IsEmpty Y₀ ∧ Nonempty Y₁ ∧ W.IsElementary 0 1 :=
  ⟨_, _, arcOut, inferInstance, ⟨Sum.inl 0⟩, arcOut_isElementary⟩

/-- Example (the sphere minus a ball `M₁⁰` in dimension one): the same arc read backwards has one
incoming and no outgoing hole. -/
theorem arcOut_dual_isElementary : arcOut.dual.IsElementary 1 0 :=
  (dual_isElementary_iff arcOut 0 1).2 arcOut_isElementary

/-- Example (two spheres). Two arcs side by side, one entered and the other left at both ends, are
two circles with one hole each: the incoming hole in the first, the outgoing one in the second. -/
theorem disjointArcs_isPuncturedSpheres :
    disjointArcs.IsPuncturedSpheres (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => (1 : Fin 2) := by
  have h00 : EuclideanSpace.single (0 : Fin 2) (0 : ℝ) = 0 := by ext i; simp
  have hr : ArcInCircle.radius < 1 / 2 := by norm_num [ArcInCircle.radius]
  have hs : ‖ArcsInTwoCircles.second‖ = 3 := by norm_num [ArcsInTwoCircles.second]
  have hp : ‖ArcInCircle.pole‖ = 1 := by norm_num [ArcInCircle.pole]
  have hfar : ∀ x : ArcInCircle.Plane, ‖x‖ = 1 →
      1 ≤ ‖x + ArcsInTwoCircles.second - ArcInCircle.pole‖ ∧
        1 ≤ ‖x - (ArcInCircle.pole + ArcsInTwoCircles.second)‖ := by
    intro x hx
    have hd := norm_sub_le x ArcInCircle.pole
    refine ⟨?_, ?_⟩
    · have h1 := norm_sub_norm_le ArcsInTwoCircles.second (ArcInCircle.pole - x)
      rw [show ArcsInTwoCircles.second - (ArcInCircle.pole - x) =
        x + ArcsInTwoCircles.second - ArcInCircle.pole by abel, norm_sub_rev ArcInCircle.pole x] at h1
      linarith
    · have h1 := norm_sub_norm_le ArcsInTwoCircles.second (x - ArcInCircle.pole)
      rw [show ArcsInTwoCircles.second - (x - ArcInCircle.pole) =
        -(x - (ArcInCircle.pole + ArcsInTwoCircles.second)) by abel, norm_neg] at h1
      linarith
  refine ⟨ArcsInTwoCircles.arcPair,
    Sum.elim (fun _ => ArcInCircle.pole) fun _ => ArcInCircle.pole + ArcsInTwoCircles.second,
    ArcInCircle.radius, ArcsInTwoCircles.isSmoothEmbedding_arcPair,
    by norm_num [ArcInCircle.radius], hr, fun β => ?_, fun β γ h => ?_, ?_, ?_, ?_⟩
  · rcases β with β | β <;> simp [h00, ArcsInTwoCircles.second, hp]
  · have hd : 2 * ArcInCircle.radius <
        ‖ArcInCircle.pole + ArcsInTwoCircles.second - ArcInCircle.pole‖ := by
      rw [add_sub_cancel_left, hs]
      linarith
    rcases β with β | β <;> rcases γ with γ | γ <;>
      first
        | exact absurd (congrArg _ (Subsingleton.elim β γ)) h
        | exact hd
        | exact hd.trans_eq (norm_sub_rev _ _)
  · have := IntervalOverPoint.subsingleton_euclidean_zero
    ext x
    constructor
    · rintro ⟨⟨y | y, t⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := ArcInCircle.range_arc.subset (mem_range_self (0, t))
        refine ⟨⟨0, ?_⟩, ?_⟩
        · simpa [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset, h00] using h1
        · rintro (β | β)
          · simpa [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset] using h2
          · simp only [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset, Sum.elim_inl, Sum.elim_inr,
              add_zero]
            linarith [(hfar _ h1).2]
      · obtain ⟨h1, h2⟩ := ArcInCircle.range_arc.subset (mem_range_self (0, t))
        refine ⟨⟨1, ?_⟩, ?_⟩
        · simpa [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset, ArcsInTwoCircles.second] using h1
        · rintro (β | β)
          · simp only [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset, Sum.elim_inl, Sum.elim_inr]
            linarith [(hfar _ h1).1]
          · simpa [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset] using h2
    · rintro ⟨⟨i, h1⟩, h2⟩
      fin_cases i
      · obtain ⟨⟨z, t⟩, ht⟩ := ArcInCircle.range_arc.symm.subset
          ⟨by simpa [h00] using h1, h2 (.inl 0)⟩
        refine ⟨(Sum.inl 0, t), ?_⟩
        rw [← ht]
        simp [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset, ArcInCircle.arc]
      · obtain ⟨⟨z, t⟩, ht⟩ := ArcInCircle.range_arc.symm.subset
          (show ‖x - ArcsInTwoCircles.second‖ = 1 ∧
              ArcInCircle.radius ≤ ‖x - ArcsInTwoCircles.second - ArcInCircle.pole‖ from
            ⟨by simpa [ArcsInTwoCircles.second] using h1, by
              rw [sub_sub, add_comm ArcsInTwoCircles.second]; exact h2 (.inr 0)⟩)
        refine ⟨(Sum.inr 0, t), ?_⟩
        rw [← sub_add_cancel x ArcsInTwoCircles.second, ← ht]
        simp [ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset, ArcInCircle.arc]
  · ext x
    have h := ArcInCircle.mem_range_ends_iff x
    have := IntervalOverPoint.subsingleton_euclidean_zero
    constructor
    · rintro ⟨y | y, rfl⟩
      all_goals
        obtain rfl : y = 0 := Subsingleton.elim _ _
        obtain ⟨h1, h2⟩ := h.1 (by
          simp [disjointArcs, ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset])
        exact ⟨0, h1, by simpa [h00] using h2⟩
    · rintro ⟨α, h1, h2⟩
      rcases h.2 ⟨h1, by simpa [h00] using h2⟩ with rfl | rfl
      exacts [⟨Sum.inl 0, by simp [disjointArcs, ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset]⟩,
        ⟨Sum.inr 0, by simp [disjointArcs, ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset]⟩]
  · ext x
    have h := ArcInCircle.mem_range_ends_iff (x - ArcsInTwoCircles.second)
    have := IntervalOverPoint.subsingleton_euclidean_zero
    constructor
    · rintro ⟨y | y, rfl⟩
      all_goals
        obtain rfl : y = 0 := Subsingleton.elim _ _
        obtain ⟨h1, h2⟩ := h.1 (by
          simp [disjointArcs, ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset])
        rw [sub_sub, add_comm ArcsInTwoCircles.second] at h1
        exact ⟨0, h1, by simpa [ArcsInTwoCircles.second] using h2⟩
    · rintro ⟨α, h1, h2⟩
      have h1' : ‖x - ArcsInTwoCircles.second - ArcInCircle.pole‖ = ArcInCircle.radius := by
        rw [sub_sub, add_comm ArcsInTwoCircles.second]
        exact h1
      rcases h.2 ⟨h1', by simpa [ArcsInTwoCircles.second] using h2⟩ with e | e <;>
        rw [sub_eq_iff_eq_add] at e <;> subst e
      exacts [⟨Sum.inr 0, by simp [disjointArcs, ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset]⟩,
        ⟨Sum.inl 0, by simp [disjointArcs, ArcsInTwoCircles.arcPair, ArcsInTwoCircles.offset]⟩]

/-- Two spheres can carry one hole each, one hole coming in and the other going out, and the
outgoing end is then not empty. -/
theorem exists_isPuncturedSpheres_two :
    ∃ (Y₀ Y₁ : ClosedOrientedManifold.{0} 0) (W : Cobordism Y₀ Y₁), Nonempty Y₁ ∧
      W.IsPuncturedSpheres (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => (1 : Fin 2) :=
  ⟨_, _, disjointArcs, ⟨Sum.inl 0⟩, disjointArcs_isPuncturedSpheres⟩

/-- A hole leaves a rim of at least two points in the end to which it belongs. -/
theorem nontrivial_of_isPuncturedSpheres (W : Cobordism Y₀ Y₁) {p a b : ℕ} {sIn : Fin a → Fin p}
    {sOut : Fin b → Fin p} (h : W.IsPuncturedSpheres sIn sOut) (α : Fin b) : Nontrivial Y₁ := by
  obtain ⟨f, c, r, -, hr0, hr1, hc, -, -, -, hout⟩ := h
  obtain ⟨x, x', hne, hx, hx'⟩ := ArcsInCircle.exists_pair_on_rim _ _ hr0 (by linarith) (hc (.inr α))
  obtain ⟨y, rfl⟩ := hout.symm.subset ⟨α, hx⟩
  obtain ⟨y', rfl⟩ := hout.symm.subset ⟨α, hx'⟩
  exact ⟨y, y', fun e => hne (e ▸ rfl)⟩

/-- Something that fails it: the arc is not the circle with two outgoing holes. Their discs are
disjoint, so the two rims would have at least three points between them, and the arc has two
ends. -/
theorem arcOut_not_isElementary_zero_two : ¬ arcOut.IsElementary 0 2 := by
  rintro ⟨f, c, r, -, hr0, hr1, hc, hsep, -, -, hout⟩
  obtain ⟨x₀, x₁, hne, h₀, h₁⟩ := ArcsInCircle.exists_pair_on_rim _ _ hr0 (by linarith) (hc (.inr 0))
  obtain ⟨x₂, -, -, h₂, -⟩ := ArcsInCircle.exists_pair_on_rim _ _ hr0 (by linarith) (hc (.inr 1))
  have hne' : ∀ x, ‖x - c (.inr 0)‖ = r → x ≠ x₂ := by
    rintro x hx rfl
    have h3 := hsep (.inr 0) (.inr 1) (by simp)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (c (.inr 0)) x (c (.inr 1))
    rw [norm_sub_rev _ x, hx, h₂.1] at h4
    linarith
  obtain ⟨y₀, hy₀⟩ := hout.symm.subset ⟨0, h₀⟩
  obtain ⟨y₁, hy₁⟩ := hout.symm.subset ⟨0, h₁⟩
  obtain ⟨y₂, hy₂⟩ := hout.symm.subset ⟨1, h₂⟩
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have hA : y₀ ≠ y₁ := by rintro rfl; exact hne (hy₀.symm.trans hy₁)
  have hB : y₀ ≠ y₂ := by rintro rfl; exact hne' _ h₀.1 (hy₀.symm.trans hy₂)
  have hC : y₁ ≠ y₂ := by rintro rfl; exact hne' _ h₁.1 (hy₁.symm.trans hy₂)
  rcases y₀ with y₀ | y₀ <;> rcases y₁ with y₁ | y₁ <;> rcases y₂ with y₂ | y₂ <;>
    first
      | exact hA (congrArg _ (Subsingleton.elim _ _))
      | exact hB (congrArg _ (Subsingleton.elim _ _))
      | exact hC (congrArg _ (Subsingleton.elim _ _))

/-- An end is empty exactly when it has no hole. -/
theorem isEmpty_iff_of_isElementary (W : Cobordism Y₀ Y₁) {j k : ℕ} (h : W.IsElementary j k) :
    (IsEmpty Y₀ ↔ j = 0) ∧ (IsEmpty Y₁ ↔ k = 0) := by
  have key : ∀ {X₀ X₁ : ClosedOrientedManifold.{u} n} (V : Cobordism X₀ X₁) {j k : ℕ},
      V.IsElementary j k → (IsEmpty X₁ ↔ k = 0) := by
    intro X₀ X₁ V j k hV
    constructor
    · intro he
      by_contra hk
      obtain ⟨y, -⟩ :=
        (nontrivial_of_isPuncturedSpheres V hV ⟨0, Nat.pos_of_ne_zero hk⟩).exists_pair_ne
      exact he.elim y
    · rintro rfl
      obtain ⟨f, c, r, -, -, -, -, -, -, -, hout⟩ := hV
      refine ⟨fun y => ?_⟩
      obtain ⟨α, -⟩ := hout.subset (mem_range_self y)
      exact α.elim0
  exact ⟨key W.dual ((dual_isElementary_iff W j k).2 h), key W h⟩

/-- Something that fails it: the interval from a point to a point is not a sphere with holes,
whatever their numbers, as the rim of a hole in a circle has two points. -/
theorem interval_not_isElementary (j k : ℕ) : ¬ interval.IsElementary j k := by
  intro h
  have hs := IntervalOverPoint.subsingleton_euclidean_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ((isEmpty_iff_of_isElementary interval h).2.2 rfl).elim
      (0 : EuclideanSpace ℝ (Fin 0))
  · obtain ⟨y, y', hy⟩ := (nontrivial_of_isPuncturedSpheres interval h ⟨0, hk⟩).exists_pair_ne
    exact hy (hs.elim y y')

/-- Something that fails it: the arc with both ends outgoing is not the sphere with one incoming
hole. -/
theorem arcOut_not_isElementary_one_zero : ¬ arcOut.IsElementary 1 0 := fun h =>
  one_ne_zero ((isEmpty_iff_of_isElementary arcOut h).1.1 inferInstance)

/-- Value: with no hole at all the elementary cobordism is the sphere `Sⁿ⁺¹`. -/
theorem nonempty_homeomorph_sphere_of_isElementary (W : Cobordism Y₀ Y₁)
    (h : W.IsElementary 0 0) :
    Nonempty (W.W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
  obtain ⟨f, c, r, hf, -, -, -, -, hrange, -, -⟩ := h
  have h00 : EuclideanSpace.single (0 : Fin (n + 2)) (0 : ℝ) = 0 := by ext i; simp
  have e : range f = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
    rw [hrange]
    ext x
    refine ⟨fun ⟨⟨i, hi⟩, _⟩ => ?_, fun hx => ⟨⟨0, ?_⟩, fun β => ?_⟩⟩
    · simpa [Fin.fin_one_eq_zero, h00] using hi
    · simpa [h00] using hx
    · rcases β with β | β <;> exact β.elim0
  exact ⟨hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e)⟩

/-- The dual of the example is entered at the end `1` of the interval. -/
theorem interval_dual_inclIn (y : ptPlus) : interval.dual.inclIn y = (y, ⊤) := rfl

/-- The dual of the example is left at the end `0` of the interval. -/
theorem interval_dual_inclOut (y : ptPlus) : interval.dual.inclOut y = (y, ⊥) := rfl

/-- In the dual of the example the positive tangent vectors are those along which the parameter
of the interval decreases. -/
theorem interval_dual_orientation_iff (x : interval.dual.W)
    (c : Basis (Fin 1) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) x)) :
    c.orientation = interval.dual.orientation.toFun x ↔
      IntervalOverPoint.heightDeriv x (c 0) < 0 :=
  IntervalOverPoint.orientation_eq_neg_stdOrientation_iff_height x c

/-- Something that fails it: the dual of the example is not the example, being entered at the
other end. -/
theorem interval_dual_ne : interval.dual ≠ interval := by
  intro h
  have h1 : HEq interval.dual.inclIn interval.inclIn := by rw [h]
  have h2 := congrFun (eq_of_heq h1) (0 : EuclideanSpace ℝ (Fin 0))
  exact one_ne_zero (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h2)

/-- The reflection of the interval is a diffeomorphism from the dual of the example to the
example: it reverses the orientation and exchanges the two ends. -/
theorem interval_dual_diffeomorphic : interval.dual.Diffeomorphic interval :=
  ⟨IntervalOverPoint.reflection,
    fun x b b' hb => IntervalOverPoint.orientation_reflection_iff x b b' hb,
    funext fun y => IntervalOverPoint.reflection_top y,
    funext fun y => IntervalOverPoint.reflection_bot y⟩

/-- Two cobordisms have the same class exactly when they are diffeomorphic. -/
theorem toClass_eq_iff (W W' : Cobordism Y₀ Y₁) : W.toClass = W'.toClass ↔ W.Diffeomorphic W' :=
  ⟨fun h => diffeomorphic_equivalence.eqvGen_iff.1 (Quot.eq.1 h), fun h => Quot.sound h⟩

/-- Every class of cobordisms is the class of a cobordism. -/
theorem toClass_surjective :
    Function.Surjective (toClass : Cobordism Y₀ Y₁ → CobordismClass Y₀ Y₁) :=
  Quot.mk_surjective

/-- The example and its dual have the same class, although they are different cobordisms: the
class forgets which end of the interval is which. -/
theorem interval_dual_toClass : interval.dual.toClass = interval.toClass :=
  (toClass_eq_iff _ _).2 interval_dual_diffeomorphic

/-- Something that fails it: the class does not determine the cobordism. -/
theorem not_injective_toClass :
    ¬ Function.Injective (toClass : Cobordism ptPlus ptPlus → CobordismClass ptPlus ptPlus) :=
  fun h => interval_dual_ne (h interval_dual_toClass)

/-- Example (strands). Two oriented unit intervals, one over each of the two points, entered at
their ends `0` and left at their ends `1`, where the strand entered at the point `y` is left at
the point `σ y`. -/
def strands (σ : twoPoints ≃ₜ twoPoints) : Cobordism twoPoints twoPoints where
  W := (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
      Finite.compactSpace
    inferInstance
  orientation :=
    ⟨IntervalsOverPoints.stdOrientation, IntervalsOverPoints.exists_frame_stdOrientation⟩
  inclIn y := (y, ⊥)
  inclOut y := (σ.symm y, ⊤)
  isSmoothEmbedding_inclIn := IntervalsOverPoints.isSmoothEmbedding_prodMk_bot .id
  isSmoothEmbedding_inclOut := IntervalsOverPoints.isSmoothEmbedding_prodMk_top σ.symm.isEmbedding
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    exact one_ne_zero (congrArg (fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
      Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
  range_union := by
    rw [IntervalsOverPoints.boundary_eq]
    ext x
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl ⟨x.1, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨σ x.1, Prod.ext (σ.symm_apply_apply x.1) h.symm⟩
  isBoundaryOrientation_in y c e _ hn := by
    refine iff_of_false (fun h => ?_) ?_
    · exact lt_asymm hn ((IntervalsOverPoints.orientation_eq_stdOrientation_bot_iff
        (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) y c).1 h)
    · rw [Basis.orientation_isEmpty]
      exact fun h => Module.Ray.ne_neg_self _ h
  isBoundaryOrientation_out y c e _ hn :=
    iff_of_true ((IntervalsOverPoints.orientation_eq_stdOrientation_top_iff
      (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ c).2 hn)
      (Basis.orientation_isEmpty _)

/-- Example (two holes in one sphere, the cylinder `M₁¹` in dimension one): the two arcs of the
cylinder over `S⁰` are the unit circle minus the discs of radius `32/65` about `(-1, 0)` and
`(1, 0)`, the rim of the first being the incoming end and the rim of the second the outgoing
one. -/
theorem zeroSphereCylinder_isElementary : zeroSphereCylinder.IsElementary 1 1 := by
  have h00 : EuclideanSpace.single (0 : Fin 2) (0 : ℝ) = 0 := by ext i; simp
  have := IntervalOverPoint.subsingleton_euclidean_zero
  refine ⟨ArcsInCircle.arcs, Sum.elim (fun _ => -ArcInCircle.pole) fun _ => ArcInCircle.pole,
    ArcInCircle.radius, ArcsInCircle.isSmoothEmbedding_arcs, by norm_num [ArcInCircle.radius],
    by norm_num [ArcInCircle.radius], fun β => ?_, fun β γ h => ?_, ?_, ?_, ?_⟩
  · rcases β with β | β <;> simp [ArcInCircle.pole, Fin.fin_one_eq_zero, h00]
  · have hd : 2 * ArcInCircle.radius < ‖ArcInCircle.pole + ArcInCircle.pole‖ := by
      rw [← two_smul ℝ ArcInCircle.pole, norm_smul]
      norm_num [ArcInCircle.pole, ArcInCircle.radius]
    rcases β with β | β <;> rcases γ with γ | γ <;>
      first
        | exact absurd (congrArg _ (Subsingleton.elim β γ)) h
        | simpa using hd
        | (rw [norm_sub_rev]; simpa using hd)
  · ext x
    refine (Set.ext_iff.1 ArcsInCircle.range_arcs x).trans
      ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨0, by simpa [h00] using h1⟩, ?_⟩, fun ⟨⟨i, h1⟩, h2⟩ =>
        ⟨by simpa [Fin.fin_one_eq_zero, h00] using h1, h2 (.inr 0),
          by simpa using h2 (.inl 0)⟩⟩
    rintro (β | β)
    · simpa using h3
    · exact h2
  · ext x
    have h := ArcsInCircle.mem_left_ends_iff x
    constructor
    · rintro ⟨y | y, rfl⟩
      all_goals
        obtain rfl : y = 0 := Subsingleton.elim _ _
        obtain ⟨h1, h2⟩ := h.1 (by simp [zeroSphereCylinder])
        exact ⟨0, by simpa using h1, by simpa [h00] using h2⟩
    · rintro ⟨α, h1, h2⟩
      rcases h.2 ⟨by simpa using h1, by simpa [h00] using h2⟩ with rfl | rfl
      exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inr 0, rfl⟩]
  · ext x
    have h := ArcsInCircle.mem_right_ends_iff x
    constructor
    · rintro ⟨y | y, rfl⟩
      all_goals
        obtain rfl : y = 0 := Subsingleton.elim _ _
        obtain ⟨h1, h2⟩ := h.1 (by simp [zeroSphereCylinder])
        exact ⟨0, h1, by simpa [h00] using h2⟩
    · rintro ⟨α, h1, h2⟩
      rcases h.2 ⟨h1, by simpa [h00] using h2⟩ with rfl | rfl
      exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inr 0, rfl⟩]

/-- Something that fails it: the cylinder over `S⁰`, which has two holes, is not the circle with
one hole, as neither end is empty. -/
theorem zeroSphereCylinder_not_isElementary_zero_one :
    ¬ zeroSphereCylinder.IsElementary 0 1 := fun h =>
  ((isEmpty_iff_of_isElementary _ h).1.2 rfl).elim (Sum.inl 0)

/-- The strand entered at the point `y` is left at the point `σ y`. -/
theorem strands_inclOut (σ : twoPoints ≃ₜ twoPoints) (y : twoPoints) :
    (strands σ).inclOut (σ y) = (y, ⊤) :=
  Prod.ext (σ.symm_apply_apply y) rfl

/-- A diffeomorphism between two families of strands keeps every strand over its point, so the
two families join the points in the same way. -/
theorem strands_diffeomorphic_iff (σ τ : twoPoints ≃ₜ twoPoints) :
    (strands σ).Diffeomorphic (strands τ) ↔ σ = τ := by
  refine ⟨?_, fun h => h ▸ (diffeomorphic_equivalence.refl _)⟩
  rintro ⟨φ, -, hin, hout⟩
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have hp : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  ext y
  have hc : Continuous fun t : Icc (0 : ℝ) 1 =>
      (φ ((y, t) : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1)).1 :=
    continuous_fst.comp (φ.continuous.comp (continuous_const.prodMk continuous_id))
  have h1 : φ ((y, ⊥) : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1) =
      (y, ⊥) := congrFun hin y
  have h2 : φ ((y, ⊤) : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1) =
      (τ.symm (σ y), ⊤) := by
    have h := congrFun hout (σ y)
    rwa [Function.comp_apply, strands_inclOut] at h
  have h3 := hp.constant hc (x := ⊥) (y := ⊤)
  rw [h1, h2] at h3
  exact (τ.apply_symm_apply (σ y)).symm.trans (congrArg τ h3.symm)

/-- Something that fails it: the two straight strands and the two crossing strands are not
diffeomorphic. -/
theorem not_diffeomorphic_strands_swapPoints :
    ¬ (strands (Homeomorph.refl twoPoints)).Diffeomorphic (strands swapPoints) := by
  rw [strands_diffeomorphic_iff]
  intro h
  have h' : (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)) :
      EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) = Sum.inr 0 :=
    congrArg (fun σ : twoPoints ≃ₜ twoPoints => σ (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)))) h
  exact Sum.inl_ne_inr h'

/-- The two straight strands and the two crossing strands have different classes. -/
theorem strands_toClass_ne :
    (strands (Homeomorph.refl twoPoints)).toClass ≠ (strands swapPoints).toClass :=
  fun h => not_diffeomorphic_strands_swapPoints ((toClass_eq_iff _ _).1 h)

/-- The class of a family of strands determines how it joins the points. -/
theorem strands_toClass_injective :
    Function.Injective fun σ : twoPoints ≃ₜ twoPoints => (strands σ).toClass :=
  fun σ τ h => (strands_diffeomorphic_iff σ τ).1 ((toClass_eq_iff _ _).1 h)

/-- Example (composition in `Cob(1)`): the interval is glued from two intervals, its first half
and its second half, which meet in its middle point. -/
theorem interval_isGluing : interval.IsGluing interval interval :=
  ⟨IntervalOverPoint.lowerHalf, IntervalOverPoint.upperHalf,
    IntervalOverPoint.contMDiff_affineMap IntervalOverPoint.lowerHalf_mem,
    IntervalOverPoint.isClosedEmbedding_affineMap (by norm_num) IntervalOverPoint.lowerHalf_mem,
    IntervalOverPoint.injective_mfderiv_affineMap (by norm_num) IntervalOverPoint.lowerHalf_mem,
    IntervalOverPoint.contMDiff_affineMap IntervalOverPoint.upperHalf_mem,
    IntervalOverPoint.isClosedEmbedding_affineMap (by norm_num) IntervalOverPoint.upperHalf_mem,
    IntervalOverPoint.injective_mfderiv_affineMap (by norm_num) IntervalOverPoint.upperHalf_mem,
    fun x b b' hb => IntervalOverPoint.orientation_affineMap_iff_of_pos (by norm_num)
      IntervalOverPoint.lowerHalf_mem x b b' hb,
    fun x b b' hb => IntervalOverPoint.orientation_affineMap_iff_of_pos (by norm_num)
      IntervalOverPoint.upperHalf_mem x b b' hb,
    IntervalOverPoint.range_lowerHalf_union_range_upperHalf,
    IntervalOverPoint.range_lowerHalf_inter_range_upperHalf,
    funext fun y => IntervalOverPoint.lowerHalf_top y,
    funext fun y => IntervalOverPoint.lowerHalf_bot y,
    funext fun y => IntervalOverPoint.upperHalf_top y⟩

/-- Gluing commutes with duals, in the opposite order: the dual of a glued cobordism is glued
from the duals of its two parts. -/
theorem IsGluing.dual {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
    (h : W₁.IsGluing W₂ W) : W₂.dual.IsGluing W₁.dual W.dual := by
  obtain ⟨j₁, j₂, h1, h2, h3, h4, h5, h6, hp1, hp2, hU, hI, hS, hin, hout⟩ := h
  exact ⟨j₂, j₁, h4, h5, h6, h1, h2, h3,
    (TangentOrientationSanity.isPreservedBy_neg_neg_iff _ _ _).2 hp2,
    (TangentOrientationSanity.isPreservedBy_neg_neg_iff _ _ _).2 hp1,
    (union_comm _ _).trans hU, (inter_comm _ _).trans (hI.trans (congrArg range hS)), hS.symm,
    hout, hin⟩

/-- A cobordism diffeomorphic to a glued cobordism is glued from the same two parts. -/
theorem IsGluing.of_diffeomorphic {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂}
    {W W' : Cobordism Y₀ Y₂} (h : W₁.IsGluing W₂ W) (hW : W.Diffeomorphic W') :
    W₁.IsGluing W₂ W' := by
  obtain ⟨j₁, j₂, h1, h2, h3, h4, h5, h6, hp1, hp2, hU, hI, hS, hin, hout⟩ := h
  obtain ⟨φ, hφ, hφin, hφout⟩ := hW
  have hd : ∀ x, MDifferentiableAt (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
      (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) φ x := fun x => φ.mdifferentiable (by simp) x
  have key : ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
      [IsManifold (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) ∞ M]
      (o : TangentOrientation (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) M (n + 1)) (j : M → W.W),
      ContMDiff (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) ∞ j →
      (∀ x, Function.Injective (mfderiv (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
        (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) j x)) →
      o.IsPreservedBy W.orientation j →
      (∀ x, Function.Injective (mfderiv (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
        (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) (φ ∘ j) x)) ∧
        o.IsPreservedBy W'.orientation (φ ∘ j) := by
    intro M _ _ _ o j hj hinj hp
    have hc : ∀ x, mfderiv (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
        (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) (φ ∘ j) x =
        (mfderiv (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) φ
          (j x)).comp (mfderiv (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
          (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) j x) := fun x =>
      mfderiv_comp x (hd (j x)) (hj.mdifferentiableAt (by simp))
    refine ⟨fun x => ?_, fun x b b'' hb => ?_⟩
    · rw [hc x]
      exact (φ.mfderivToContinuousLinearEquiv (by simp) (j x)).injective.comp (hinj x)
    · let e := φ.mfderivToContinuousLinearEquiv (by simp) (j x)
      let b' := b''.map e.symm.toLinearEquiv
      have hb' : ∀ i, b' i = mfderiv (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
          (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) j x (b i) := fun i => by
        change e.symm (b'' i) = _
        rw [hb i, hc x]
        exact e.symm_apply_apply _
      have hb'' : ∀ i, b'' i = mfderiv (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
          (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) φ (j x) (b' i) := fun i =>
        (e.apply_symm_apply (b'' i)).symm
      exact (hp x b b' hb').trans (hφ (j x) b' b'' hb'')
  obtain ⟨k3, kp1⟩ := key W₁.orientation j₁ h1 h3 hp1
  obtain ⟨k6, kp2⟩ := key W₂.orientation j₂ h4 h6 hp2
  refine ⟨φ ∘ j₁, φ ∘ j₂, φ.contMDiff.comp h1, φ.toHomeomorph.isClosedEmbedding.comp h2, k3,
    φ.contMDiff.comp h4, φ.toHomeomorph.isClosedEmbedding.comp h5, k6, kp1, kp2, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [range_comp, range_comp, ← image_union, hU, image_univ]
    exact φ.surjective.range_eq
  · rw [range_comp, range_comp]
    exact (image_inter φ.injective).symm.trans
      ((congrArg (fun s => φ '' s) hI).trans (range_comp _ _).symm)
  · rw [Function.comp_assoc, hS]
    rfl
  · rw [Function.comp_assoc, hin, hφin]
  · rw [Function.comp_assoc, hout, hφout]

/-- The example of the source, `Cob(n + 1)`: any two cobordisms that meet at `Y₁` have a glued
cobordism, and it determines one morphism, so gluing composes morphisms. -/
theorem existsUnique_toClass_isGluing (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) :
    ∃! f : CobordismClass Y₀ Y₂, ∃ W, W₁.IsGluing W₂ W ∧ W.toClass = f := by
  obtain ⟨W, hW⟩ := BordismConstruction.exists_isGluing n W₁ W₂
  refine ⟨W.toClass, ⟨W, hW, rfl⟩, ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  exact Quot.sound (BordismConstruction.diffeomorphic_of_isGluing W₁ W₂ V W hV hW)

/-- A glued cobordism is empty exactly when both of its parts are. -/
theorem IsGluing.isEmpty_iff {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
    (h : W₁.IsGluing W₂ W) : IsEmpty W.W ↔ IsEmpty W₁.W ∧ IsEmpty W₂.W := by
  obtain ⟨j₁, j₂, -, -, -, -, -, -, -, -, hU, -⟩ := h
  constructor
  · intro hW
    exact ⟨Function.isEmpty j₁, Function.isEmpty j₂⟩
  · rintro ⟨e1, e2⟩
    rw [range_eq_empty, range_eq_empty, union_empty] at hU
    exact univ_eq_empty_iff.1 hU.symm

/-- The common end of the two parts lies inside the glued cobordism: it is a copy of `Y₁` that
does not meet the boundary. -/
theorem IsGluing.exists_seam {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂}
    {W : Cobordism Y₀ Y₂} (h : W₁.IsGluing W₂ W) :
    ∃ s : Y₁ → W.W, Continuous s ∧ Function.Injective s ∧
      Disjoint (range s) ((ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).boundary W.W) := by
  obtain ⟨j₁, j₂, -, h2, -, -, h5, -, -, -, -, -, hS, hin, hout⟩ := h
  refine ⟨j₁ ∘ W₁.inclOut,
    h2.continuous.comp W₁.isSmoothEmbedding_inclOut.isEmbedding.continuous,
    h2.injective.comp W₁.isSmoothEmbedding_inclOut.isEmbedding.injective, ?_⟩
  rw [← W.range_union, ← hin, ← hout]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ (⟨y', hy'⟩ | ⟨y', hy'⟩)
  · exact Set.disjoint_left.1 W₁.disjoint_range ⟨y', rfl⟩ ⟨y, (h2.injective hy').symm⟩
  · have h' : j₂ (W₂.inclOut y') = j₂ (W₂.inclIn y) := hy'.trans (congrFun hS y)
    exact Set.disjoint_left.1 W₂.disjoint_range ⟨y, rfl⟩ ⟨y', h5.injective h'⟩

/-- Something that fails it: a connected cobordism is not glued from two nonempty cobordisms
along the empty manifold, since the two parts would disconnect it. -/
theorem not_isGluing_of_isEmpty [IsEmpty Y₁] (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)
    (W : Cobordism Y₀ Y₂) [Nonempty W₁.W] [Nonempty W₂.W] [PreconnectedSpace W.W] :
    ¬ W₁.IsGluing W₂ W := by
  rintro ⟨j₁, j₂, -, h2, -, -, h5, -, -, -, hU, hI, -⟩
  rw [range_eq_empty (j₁ ∘ W₁.inclOut)] at hI
  obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.1 isPreconnected_univ (range j₁) (range j₂)
    h2.isClosed_range h5.isClosed_range hU.ge
    ⟨j₁ (Classical.arbitrary _), mem_univ _, mem_range_self _⟩
    ⟨j₂ (Classical.arbitrary _), mem_univ _, mem_range_self _⟩
  rw [hI] at hx
  exact hx

/-- Something that fails it: the example is not glued from two cobordisms along the empty
manifold. -/
theorem not_isGluing_interval_of_isEmpty {Y₁ : ClosedOrientedManifold.{0} 0} [IsEmpty Y₁]
    (W₁ : Cobordism ptPlus Y₁) (W₂ : Cobordism Y₁ ptPlus) : ¬ W₁.IsGluing W₂ interval :=
  have : Nonempty W₁.W := ⟨W₁.inclIn (0 : EuclideanSpace ℝ (Fin 0))⟩
  have : Nonempty W₂.W := ⟨W₂.inclOut (0 : EuclideanSpace ℝ (Fin 0))⟩
  have : PreconnectedSpace interval.W := IntervalOverPoint.preconnectedSpace
  not_isGluing_of_isEmpty W₁ W₂ interval

/-- Gluing two families of strands composes the ways in which they join the points: every strand
of the glued family runs through one strand of each part. -/
theorem strands_isGluing {σ τ ρ : twoPoints ≃ₜ twoPoints}
    (h : (strands σ).IsGluing (strands τ) (strands ρ)) : ρ = σ.trans τ := by
  obtain ⟨j₁, j₂, -, h2, -, -, h5, -, -, -, -, -, hS, hin, hout⟩ := h
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have hp : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have key : ∀ (j : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1 →
      (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1), Continuous j →
      ∀ y : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0), (j (y, ⊥)).1 = (j (y, ⊤)).1 :=
    fun j hj y => hp.constant (continuous_fst.comp (hj.comp
      (continuous_const.prodMk continuous_id))) (x := ⊥) (y := ⊤)
  ext y
  have h1 : j₁ ((y, ⊥) : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
      Icc (0 : ℝ) 1) = (y, ⊥) := congrFun hin y
  have h2' : j₁ ((y, ⊤) : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
      Icc (0 : ℝ) 1) = j₂ (σ y, ⊥) := by
    have h := congrFun hS (σ y)
    rwa [Function.comp_apply, strands_inclOut] at h
  have h3 : j₂ ((σ y, ⊤) : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
      Icc (0 : ℝ) 1) = (ρ.symm (τ (σ y)), ⊤) := by
    have h := congrFun hout (τ (σ y))
    rwa [Function.comp_apply, strands_inclOut] at h
  have e1 := key j₁ h2.continuous y
  have e2 := key j₂ h5.continuous (σ y)
  rw [h1, h2'] at e1
  rw [h3] at e2
  exact (congrArg ρ (e1.trans e2)).trans (ρ.apply_symm_apply _)

/-- Something that fails it: gluing the two straight strands to themselves does not give the two
crossing strands. -/
theorem not_isGluing_strands_swapPoints :
    ¬ (strands (Homeomorph.refl twoPoints)).IsGluing (strands (Homeomorph.refl twoPoints))
      (strands swapPoints) := by
  intro h
  have h' : (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)) :
      EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) = Sum.inl 0 :=
    congrArg (fun σ : twoPoints ≃ₜ twoPoints => σ (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
      (strands_isGluing h)
  exact Sum.inr_ne_inl h'

end Cobordism

namespace CobordismClass

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- The dual of the class of a cobordism is the class of its dual. -/
theorem dual_toClass (W : Cobordism Y₀ Y₁) : W.toClass.dual = W.dual.toClass := rfl

/-- Taking the dual of a class twice gives the class back. -/
theorem dual_dual (f : CobordismClass Y₀ Y₁) : f.dual.dual = f := by
  induction f using Quot.ind with
  | mk W => exact congrArg Cobordism.toClass W.dual_dual

/-- Taking the dual is a bijection between the classes from `Y₀` to `Y₁` and those from `Y₁` to
`Y₀`. -/
theorem dual_bijective :
    Function.Bijective (dual : CobordismClass Y₀ Y₁ → CobordismClass Y₁ Y₀) :=
  Function.bijective_iff_has_inverse.2 ⟨dual, dual_dual, dual_dual⟩

/-- The class of the example is its own dual. -/
theorem interval_dual : Cobordism.interval.toClass.dual = Cobordism.interval.toClass :=
  Cobordism.interval_dual_toClass

/-- Something that fails it: the duals of the classes of the two straight strands and of the
two crossing strands are different classes. -/
theorem strands_dual_ne :
    (Cobordism.strands (Homeomorph.refl twoPoints)).toClass.dual ≠
      (Cobordism.strands swapPoints).toClass.dual :=
  fun h => Cobordism.strands_toClass_ne (dual_bijective.1 h)

end CobordismClass

end

end ClosedOrientedManifold

namespace ClosedOrientedManifold

open Set Topology Module Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

local instance (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Example (`S^n`). The unit sphere of `ℝⁿ⁺¹` with its standard orientation. -/
def roundSphere (n : ℕ) : ClosedOrientedManifold.{0} n where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  orientation := cast (congrArg (TangentOrientation (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) finrank_euclideanSpace_fin)
    (Manifold.Orientation.toTangentOrientation (Manifold.sphereOrientation n))

/-- Example. The same manifold with the opposite orientation. -/
def reversed {n : ℕ} (Y : ClosedOrientedManifold.{0} n) : ClosedOrientedManifold.{0} n where
  carrier := Y
  orientation := Y.orientation.neg

namespace Cobordism

variable {n : ℕ}

/-- Example. The cylinder `S^n × [0, 1]` from `S^n` to `S^n`. -/
def sphereCylinder (n : ℕ) : Cobordism (roundSphere n) (roundSphere n) :=
  BordismConstruction.cyl_cyl _ (BordismConstruction.cylOr_orient _)
    (BordismConstruction.cylOr_hi _) (BordismConstruction.cylOr_ho _)

/-- Two embeddings in the boundary of a manifold, with disjoint closed images, are one embedding
of the disjoint union. -/
theorem isSmoothEmbedding_sumElim {Y Y' : ClosedOrientedManifold.{0} n} {W : Type}
    [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] {f : Y → W} {g : Y' → W}
    (hf : IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ f)
    (hg : IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ g)
    (hd : Disjoint (range f) (range g)) :
    IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (Sum.elim f g : SmoothCob.SumObject.sum Y Y' → W) := by
  obtain ⟨⟨F, _, _, hF⟩, hef⟩ := hf
  obtain ⟨⟨F', _, _, hF'⟩, heg⟩ := hg
  have hF := SmoothCob.EmbeddingAux.isImmersionOfComplement_line hF
  have hF' := SmoothCob.EmbeddingAux.isImmersionOfComplement_line hF'
  refine ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, ?_⟩, ?_⟩
  · rintro (x | x)
    · have hx := hF x
      refine IsImmersionAtOfComplement.mk_of_charts hx.equiv
        (hx.domChart.lift_openEmbedding (X' := Y ⊕ Y') IsOpenEmbedding.inl) hx.codChart
        ⟨x, hx.mem_domChart_source, rfl⟩ hx.mem_codChart_source
        (SmoothCob.EmbeddingAux.lift_inl_mem_maximalAtlas hx.domChart_mem_maximalAtlas)
        hx.codChart_mem_maximalAtlas ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hx.source_subset_preimage_source hz
      · intro z hz
        have hz' : z ∈ (hx.domChart.extend (𝓡 n)).target := by
          simpa [OpenPartialHomeomorph.extend_target] using hz
        have := hx.writtenInCharts hz'
        simp only [Function.comp_apply] at this ⊢
        rw [← this]
        simp [OpenPartialHomeomorph.lift_openEmbedding_symm]
    · have hx := hF' x
      refine IsImmersionAtOfComplement.mk_of_charts hx.equiv
        (hx.domChart.lift_openEmbedding (X' := Y ⊕ Y') IsOpenEmbedding.inr) hx.codChart
        ⟨x, hx.mem_domChart_source, rfl⟩ hx.mem_codChart_source
        (SmoothCob.EmbeddingAux.lift_inr_mem_maximalAtlas hx.domChart_mem_maximalAtlas)
        hx.codChart_mem_maximalAtlas ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hx.source_subset_preimage_source hz
      · intro z hz
        have hz' : z ∈ (hx.domChart.extend (𝓡 n)).target := by
          simpa [OpenPartialHomeomorph.extend_target] using hz
        have := hx.writtenInCharts hz'
        simp only [Function.comp_apply] at this ⊢
        rw [← this]
        simp [OpenPartialHomeomorph.lift_openEmbedding_symm]
  · refine (Continuous.isClosedEmbedding (hef.continuous.sumElim heg.continuous) ?_).isEmbedding
    exact hef.injective.sumElim heg.injective fun a b h =>
      Set.disjoint_left.1 hd ⟨a, rfl⟩ ⟨b, h.symm⟩

/-- The derivative of `Sum.elim f g` on the first summand is that of `f`. -/
theorem mfderiv_sumElim_inl {Y Y' : ClosedOrientedManifold.{0} n} {W : Type}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    {f : Y → W} {g : Y' → W}
    (h : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (Sum.elim f g : SmoothCob.SumObject.sum Y Y' → W)) (y : Y) (v : TangentSpace (𝓡 n) y) :
    mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim f g : SmoothCob.SumObject.sum Y Y' → W)
      (Sum.inl y) v = mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) f y v := by
  have hc := mfderiv_comp (I' := 𝓡 n) y (h.mdifferentiableAt (by simp) (x := Sum.inl y))
    ((ContMDiff.inl (n := ∞) (M' := Y')).mdifferentiableAt (by simp) (x := y))
  rw [mfderiv_sumInl] at hc
  exacts [(congrArg (fun L => L v) hc).symm, Sum.inl y]

/-- The derivative of `Sum.elim f g` on the second summand is that of `g`. -/
theorem mfderiv_sumElim_inr {Y Y' : ClosedOrientedManifold.{0} n} {W : Type}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    {f : Y → W} {g : Y' → W}
    (h : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (Sum.elim f g : SmoothCob.SumObject.sum Y Y' → W)) (y : Y') (v : TangentSpace (𝓡 n) y) :
    mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (Sum.elim f g : SmoothCob.SumObject.sum Y Y' → W)
      (Sum.inr y) v = mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) g y v := by
  have hc := mfderiv_comp (I' := 𝓡 n) y (h.mdifferentiableAt (by simp) (x := Sum.inr y))
    ((ContMDiff.inr (n := ∞) (M := Y)).mdifferentiableAt (by simp) (x := y))
  rw [mfderiv_sumInr] at hc
  exact (congrArg (fun L => L v) hc).symm

/-- Example (`M₂⁰`). The cylinder over `S^n` with both ends incoming, from `S^n` and `S^n` with
the opposite orientation to the empty manifold. -/
def sphereBentIn (n : ℕ) :
    Cobordism (SmoothCob.SumObject.sum (roundSphere n) (reversed (roundSphere n))) (empty n) where
  W := roundSphere n × Icc (0 : ℝ) 1
  orientation := BordismConstruction.cylOr_orient _
  inclIn := Sum.elim (fun y => (y, ⊥)) fun y => (y, ⊤)
  inclOut y := (empty.instIsEmpty n).elim y
  isSmoothEmbedding_inclIn := isSmoothEmbedding_sumElim (Y' := reversed (roundSphere n))
    (sphereCylinder n).isSmoothEmbedding_inclIn (sphereCylinder n).isSmoothEmbedding_inclOut
    (sphereCylinder n).disjoint_range
  isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  disjoint_range := by
    rw [range_eq_empty (fun y : empty n => (_ : roundSphere n × Icc (0 : ℝ) 1))]
    exact disjoint_empty _
  range_union := by
    rw [range_eq_empty (fun y : empty n => (_ : roundSphere n × Icc (0 : ℝ) 1)), union_empty]
    exact (Sum.elim_range _ _).trans (sphereCylinder n).range_union
  isBoundaryOrientation_in := by
    have hs : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ (Sum.elim (fun y => (y, ⊥)) fun y => (y, ⊤) :
        SmoothCob.SumObject.sum (roundSphere n) (reversed (roundSphere n)) →
          roundSphere n × Icc (0 : ℝ) 1) :=
      (isSmoothEmbedding_sumElim (Y' := reversed (roundSphere n))
        (sphereCylinder n).isSmoothEmbedding_inclIn (sphereCylinder n).isSmoothEmbedding_inclOut
        (sphereCylinder n).disjoint_range).contMDiff
    rintro (y | y) c e hc hneg
    · exact (sphereCylinder n).isBoundaryOrientation_in y c e
        (fun i => (hc i).trans (mfderiv_sumElim_inl hs y _)) hneg
    · refine ((sphereCylinder n).isBoundaryOrientation_out y c e
        (fun i => (hc i).trans (mfderiv_sumElim_inr hs y _)) hneg).trans ?_
      exact Iff.of_eq (congrArg _ (neg_neg ((roundSphere n).orientation.toFun y)).symm)
  isBoundaryOrientation_out y := (empty.instIsEmpty n).elim y

theorem single_zero_mul (n : ℕ) (i : Fin 1) :
    EuclideanSpace.single (0 : Fin (n + 2)) (3 * ((i : ℕ) : ℝ)) = 0 := by
  ext j
  simp [Fin.fin_one_eq_zero i]

theorem single_zero_zero (n : ℕ) : EuclideanSpace.single (0 : Fin (n + 2)) (0 : ℝ) = 0 := by
  ext j
  simp

/-- Example (`M₁¹` in every dimension). The band of the sphere `S^{n+1}` between two opposite
rims is the cylinder over `S^n`. -/
theorem sphereCylinder_isElementary (n : ℕ) : (sphereCylinder n).IsElementary 1 1 := by
  refine ⟨SphereBand.band, Sum.elim (fun _ => (-1 : ℝ) • SphereBand.pole n)
    (fun _ => (1 : ℝ) • SphereBand.pole n), 1 / 5, SphereBand.isSmoothEmbedding_band,
    by norm_num, by norm_num, fun β => ?_, fun β γ h => ?_, ?_, ?_, ?_⟩
  · rw [single_zero_mul]
    rcases β with β | β <;> simp [SphereBand.pole]
  · have hd : (2 : ℝ) * (1 / 5) < ‖(1 : ℝ) • SphereBand.pole n - (-1 : ℝ) • SphereBand.pole n‖ := by
      rw [← sub_smul, norm_smul]
      norm_num [SphereBand.pole]
    rcases β with β | β <;> rcases γ with γ | γ <;>
      first
        | exact absurd (congrArg _ (Subsingleton.elim β γ)) h
        | exact hd
        | exact hd.trans_eq (norm_sub_rev _ _)
  · refine SphereBand.range_band.trans (Set.ext fun x => ?_)
    simp [Sum.forall, single_zero_zero]
  · ext x
    refine (SphereBand.band_bot_iff x).trans ?_
    simp [single_zero_zero]
  · ext x
    refine (SphereBand.band_top_iff x).trans ?_
    simp [single_zero_zero]

/-- Example (`M₂⁰` in every dimension). The sphere `S^{n+1}` minus two balls, both rims incoming. -/
theorem sphereBentIn_isElementary (n : ℕ) : (sphereBentIn n).IsElementary 2 0 := by
  let c : Fin 2 ⊕ Fin 0 → EuclideanSpace ℝ (Fin (n + 2)) :=
    Sum.elim ![(-1 : ℝ) • SphereBand.pole n, (1 : ℝ) • SphereBand.pole n] fun i => i.elim0
  have hd : (2 : ℝ) * (1 / 5) < ‖(1 : ℝ) • SphereBand.pole n - (-1 : ℝ) • SphereBand.pole n‖ := by
    rw [← sub_smul, norm_smul]
    norm_num [SphereBand.pole]
  refine ⟨SphereBand.band, c, 1 / 5, SphereBand.isSmoothEmbedding_band,
    by norm_num, by norm_num, fun β => ?_, fun β γ h => ?_, ?_, ?_, ?_⟩
  · rcases β with β | β
    · rw [single_zero_mul]
      fin_cases β <;> simp [c, SphereBand.pole]
    · exact β.elim0
  · rcases β with β | β
    · rcases γ with γ | γ
      · fin_cases β <;> fin_cases γ <;>
          first
            | exact absurd rfl h
            | exact hd
            | exact hd.trans_eq (norm_sub_rev _ _)
      · exact γ.elim0
    · exact β.elim0
  · refine SphereBand.range_band.trans (Set.ext fun x => ?_)
    simp [c, Sum.forall, Fin.forall_fin_two, single_zero_zero]
  · change range (SphereBand.band ∘ (Sum.elim (fun y => (y, ⊥)) fun y => (y, ⊤) :
        roundSphere n ⊕ roundSphere n → roundSphere n × Icc (0 : ℝ) 1)) = _
    refine (range_comp _ _).trans ((congrArg (SphereBand.band '' ·) (Sum.elim_range _ _)).trans
      ((image_union _ _ _).trans ((congrArg₂ (· ∪ ·) (range_comp _ _).symm
        (range_comp _ _).symm).trans ?_)))
    ext x
    refine (or_congr (SphereBand.band_bot_iff x) (SphereBand.band_top_iff x)).trans ?_
    simp [c, Fin.exists_fin_two, single_zero_zero, or_and_right]
  · refine Set.ext fun x => ⟨?_, fun ⟨α, _⟩ => α.elim0⟩
    rintro ⟨y, -⟩
    exact (empty.instIsEmpty n).elim y

/-- Example (`M₀²` in every dimension). The same band read backwards, both rims outgoing. -/
theorem sphereBentIn_dual_isElementary (n : ℕ) : (sphereBentIn n).dual.IsElementary 0 2 :=
  (dual_isElementary_iff (sphereBentIn n) 2 0).2 (sphereBentIn_isElementary n)

/-- Example (`M₁²` for surfaces). The planar pair of pants, a cobordism from one circle to two. -/
theorem pants_isElementary : PairOfPants.pants.IsElementary 1 2 :=
  PairOfPants.isElementary_pants

/-- Example (`M₂¹` for surfaces). The same pair of pants, read backwards. -/
theorem pants_dual_isElementary : PairOfPants.pants.dual.IsElementary 2 1 :=
  (dual_isElementary_iff PairOfPants.pants 1 2).2 PairOfPants.isElementary_pants

/-- The list of the source, in every dimension: a sphere with `m + 1` holes is the `d`-ball with
`m` disjoint `d`-balls removed from its interior. -/
theorem exists_homeomorph_ball_minus_balls {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (W : Cobordism Y₀ Y₁) {j k m : ℕ} (h : W.IsElementary j k) (hm : j + k = m + 1) :
    ∃ (p : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (ρ : Fin m → ℝ), (∀ i, 0 < ρ i) ∧
      (∀ i, Metric.closedBall (p i) (ρ i) ⊆ Metric.ball 0 1) ∧
      (Pairwise fun i i' =>
        Disjoint (Metric.closedBall (p i) (ρ i)) (Metric.closedBall (p i') (ρ i'))) ∧
      Nonempty (W.W ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 \
        ⋃ i, Metric.ball (p i) (ρ i))) := by
  obtain ⟨f, c, r, hf, hr0, hr1, hc, hcc, hrange, -, -⟩ := h
  let e : Fin (m + 1) ≃ Fin j ⊕ Fin k := (finCongr hm.symm).trans finSumFinEquiv.symm
  have hc1 : ∀ β, ‖c β‖ = 1 := fun β => by
    have := hc β
    rwa [single_zero_mul, sub_zero] at this
  obtain ⟨p, ρ, hρ, hsub, hdisj, ⟨F⟩⟩ := PuncturedSphereBall.exists_homeomorph_closedBall_diff
    (finrank_euclideanSpace_fin (n := n + 1 + 1)) (hc1 (e 0)) (fun i : Fin m => c (e i.succ))
    (fun _ => hc1 _) hr0 (by linarith)
    (fun i => hcc _ _ (e.injective.ne (Fin.succ_ne_zero i).symm))
    fun i i' h => hcc _ _ (e.injective.ne (Fin.succ_injective _ |>.ne h))
  refine ⟨p, ρ, hρ, hsub, hdisj, ⟨(hf.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (hrange.trans (Set.ext fun x => ?_)))).trans F⟩⟩
  refine and_congr ?_ ?_
  · exact ⟨fun ⟨i, hi⟩ => by rwa [single_zero_mul, sub_zero] at hi,
      fun hx => ⟨0, by rwa [single_zero_mul, sub_zero]⟩⟩
  · rw [← e.forall_congr_right]
    exact Fin.forall_fin_succ

/-- `M₀¹` and `M₁⁰` are the `d`-ball, in every dimension. -/
theorem nonempty_homeomorph_closedBall {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (W : Cobordism Y₀ Y₁) (h : W.IsElementary 0 1 ∨ W.IsElementary 1 0) :
    Nonempty (W.W ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rcases h with h | h <;>
    obtain ⟨p, ρ, -, -, -, ⟨F⟩⟩ := exists_homeomorph_ball_minus_balls W (m := 0) h rfl <;>
    exact ⟨F.trans (Homeomorph.setCongr (by simp))⟩

/-- `M₂¹` is the `d`-ball with two balls removed, in every dimension. -/
theorem exists_homeomorph_ball_minus_two_balls {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (W : Cobordism Y₀ Y₁) (h : W.IsElementary 2 1) :
    ∃ (p q : EuclideanSpace ℝ (Fin (n + 1))) (ρ σ : ℝ), 0 < ρ ∧ 0 < σ ∧
      Disjoint (Metric.closedBall p ρ) (Metric.closedBall q σ) ∧
      Nonempty (W.W ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 \
        (Metric.ball p ρ ∪ Metric.ball q σ))) := by
  obtain ⟨p, ρ, hρ, -, hdisj, ⟨F⟩⟩ := exists_homeomorph_ball_minus_balls W (m := 2) h rfl
  refine ⟨p 0, p 1, ρ 0, ρ 1, hρ 0, hρ 1, hdisj (by decide), ⟨F.trans (Homeomorph.setCongr ?_)⟩⟩
  ext x
  simp [Fin.exists_fin_two]

/-- The connected case: with one sphere a union of punctured spheres is an elementary
cobordism, whichever sphere the holes are said to be on. -/
theorem isPuncturedSpheres_one_iff {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁)
    {a b : ℕ} (sIn : Fin a → Fin 1) (sOut : Fin b → Fin 1) :
    W.IsPuncturedSpheres sIn sOut ↔ W.IsElementary a b := by
  rw [Subsingleton.elim sIn fun _ => 0, Subsingleton.elim sOut fun _ => 0]
  rfl

/-- The band is one sphere with two holes, in every dimension. -/
theorem sphereCylinder_isPuncturedSpheres (n : ℕ) :
    (sphereCylinder n).IsPuncturedSpheres (fun _ : Fin 1 => (0 : Fin 1))
      fun _ : Fin 1 => (0 : Fin 1) :=
  sphereCylinder_isElementary n

/-- Something that fails it: the interval from a point to a point is no union of punctured
spheres, whatever their number and that of the holes, as a rim in a circle has two points. -/
theorem interval_not_isPuncturedSpheres {p a b : ℕ} (sIn : Fin a → Fin p) (sOut : Fin b → Fin p) :
    ¬ interval.IsPuncturedSpheres sIn sOut := by
  intro h
  have hs := IntervalOverPoint.subsingleton_euclidean_zero
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨f, c, r, -, -, -, -, -, -, -, hout⟩ := h
    obtain ⟨α, -⟩ := hout.subset (mem_range_self (0 : EuclideanSpace ℝ (Fin 0)))
    exact α.elim0
  · obtain ⟨y, y', hy⟩ := (nontrivial_of_isPuncturedSpheres interval h ⟨0, hb⟩).exists_pair_ne
    exact hy (hs.elim y y')

/-- Something that fails it: a sphere with no hole is no punctured sphere with a hole, in any
dimension, as its ends are empty. -/
theorem sphere_not_isElementary (n j k : ℕ) (hjk : 0 < j + k) :
    ¬ (Cobordism.sphere n).IsElementary j k := fun h => by
  have h1 := (isEmpty_iff_of_isElementary _ h).1.1 (empty.instIsEmpty n)
  have h2 := (isEmpty_iff_of_isElementary _ h).2.1 (empty.instIsEmpty n)
  omega

end Cobordism

end

end ClosedOrientedManifold

/-!
# The same notions under other names

* `BordismB.ClosedOrientedManifold` holds the same data as `ClosedOrientedManifold`, with the
  orientation read in charts.
* `OrientedMfld` consists of the oriented manifolds with a finite good cover, compact or not. Its
  compact objects are the closed oriented manifolds with such a cover.
* `InstantonFloer.OrientedCobordism` has the half space `0 ≤ x₀` as its model and puts the outward
  vector first. Its cobordisms are those of `Cobordism`, the orientation of the ends being
  multiplied by `(-1)^n`.
-/

namespace ClosedOrientedManifold

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

/-- Agreement: the tangent orientations of a manifold and its orientations read in charts
(`Manifold.Orientation`) are the same data. -/
def tangentEquivChart {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {m : ℕ} (hm : finrank ℝ E = m) :
    TangentOrientation I X m ≃ Manifold.Orientation I X := by
  subst hm
  exact ⟨TangentOrientation.toChartOrientation, TangentOrientation.ofChartOrientation,
    fun _ => rfl, fun _ => rfl⟩

/-- The two orient every tangent space in the same way. -/
theorem reindex_tangentEquivChart {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {m : ℕ} (hm : finrank ℝ E = m)
    (o : TangentOrientation I X m) (x : X) :
    Orientation.reindex ℝ (TangentSpace I x) (finCongr hm) ((tangentEquivChart hm o).toFun x) =
      o.toFun x := by
  subst hm
  exact DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ) (M := TangentSpace I x)
    (ι := Fin (finrank ℝ E))) _

variable {n : ℕ}

/-- Agreement with `BordismB.ClosedOrientedManifold`: the two structures hold the same data, a
closed manifold with an orientation. -/
def equivBordismB (n : ℕ) :
    ClosedOrientedManifold.{0} n ≃ BordismB.ClosedOrientedManifold n where
  toFun Y :=
    { carrier := Y, orientation := tangentEquivChart finrank_euclideanSpace_fin Y.orientation }
  invFun M :=
    { carrier := M.carrier
      orientation := (tangentEquivChart finrank_euclideanSpace_fin).symm M.orientation }
  left_inv Y := by simp
  right_inv M := by simp

/-- The agreement keeps the manifold and the orientation of every tangent space. -/
theorem equivBordismB_orientation (Y : ClosedOrientedManifold.{0} n) (y : Y) :
    Orientation.reindex ℝ (TangentSpace (𝓡 n) y) (finCongr finrank_euclideanSpace_fin)
      ((equivBordismB n Y).orientation.toFun y) = Y.orientation.toFun y :=
  reindex_tangentEquivChart _ _ _

open SmoothMfld.Sanity in
/-- Agreement with `OrientedMfld`: a closed oriented manifold with a finite good cover is an
oriented manifold in that sense, where an orientation is a sign at every point. -/
def toOrientedMfld (Y : ClosedOrientedManifold.{0} n) (h : IsFinitary n Y) : OrientedMfld n where
  carrier := Y
  isFinitary := h
  orientation := (exists_orientation_sign_eq_tangentSign ⟨Y, h⟩
    (tangentEquivChart finrank_euclideanSpace_fin Y.orientation)).choose

open SmoothMfld.Sanity in
/-- The sign at `y` is `1` exactly when the standard basis, read in the preferred chart at `y`, is
a positive frame. -/
theorem toOrientedMfld_sign (Y : ClosedOrientedManifold.{0} n) (h : IsFinitary n Y) (y : Y) :
    (Y.toOrientedMfld h).orientation.sign y = 1 ↔
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis :
        Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)).orientation = Y.orientation.toFun y := by
  let ρ := Orientation.reindex ℝ (TangentSpace (𝓡 n) y)
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))
  let O := tangentEquivChart finrank_euclideanSpace_fin Y.orientation
  have h1 : (Y.toOrientedMfld h).orientation.sign y = tangentSign (M := ⟨Y, h⟩) O y :=
    (exists_orientation_sign_eq_tangentSign ⟨Y, h⟩ O).choose_spec y
  have h2 : ρ (stdOrientation n) = ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis :
      Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)).orientation := ρ.apply_symm_apply _
  have h3 : ρ (O.toFun y) = Y.orientation.toFun y := reindex_tangentEquivChart _ _ y
  rw [h1, ← h2, ← h3]
  refine Iff.trans ?_ (ρ.injective.eq_iff (a := stdOrientation n) (b := O.toFun y)).symm
  unfold tangentSign
  split_ifs with h4
  · exact iff_of_true rfl h4.symm
  · exact iff_of_false (by decide) (Ne.symm h4)

open SmoothMfld.Sanity in
/-- Conversely every compact object of `OrientedMfld n` is a closed oriented manifold. -/
theorem exists_toOrientedMfld_eq (M : OrientedMfld n) [CompactSpace M.carrier] :
    ∃ (Y : ClosedOrientedManifold.{0} n) (h : IsFinitary n Y), Y.toOrientedMfld h = M := by
  obtain ⟨⟨X, hX⟩, o⟩ := M
  obtain ⟨O, hO⟩ := exists_tangentSign_eq_sign ⟨X, hX⟩ o
  have : CompactSpace X := ‹_›
  refine ⟨⟨X, (tangentEquivChart finrank_euclideanSpace_fin).symm O⟩, hX, ?_⟩
  have hext {o₁ o₂ : SmoothMfld.Orientation ⟨X, hX⟩} (h : ∀ x, o₁.sign x = o₂.sign x) :
      o₁ = o₂ := by
    obtain ⟨s₁, _, _⟩ := o₁
    obtain rfl := funext h
    rfl
  refine congrArg (OrientedMfld.mk ⟨X, hX⟩) (hext fun x => ?_)
  refine ((exists_orientation_sign_eq_tangentSign ⟨X, hX⟩ _).choose_spec x).trans ?_
  rw [Equiv.apply_symm_apply]
  exact hO x

open Bordism.HQFTBridge

/-- A basis represents an orientation exactly when its determinant has the sign of that
orientation. -/
theorem orientation_eq_iff_signOfOrientation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (e b : Basis (Fin m) ℝ E) (o : Orientation ℝ E (Fin m)) :
    b.orientation = o ↔ 0 < ((signOfOrientation e o : ℤ) : ℝ) * e.det b := by
  conv_lhs => rw [← orientationOfSign_signOfOrientation e o]
  exact orientation_eq_orientationOfSign_iff e b _

/-- The orientation of a closed oriented manifold as signs in its charts, times `(-1)^n`. -/
def endSigns (Y : ClosedOrientedManifold.{0} n) : HQFT.ManifoldOrientation (𝓡 n) Y :=
  (backEnd Y _ (exists_basepoints Y).choose_spec).orientation

/-- The positive frames at `y` are those whose determinant in the chart at `y` has `(-1)^n` times
the sign at `y`. -/
theorem orientation_eq_iff_endSigns (Y : ClosedOrientedManifold.{0} n) (y : Y)
    (b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)) :
    b.orientation = Y.orientation.toFun y ↔ 0 < (-1) ^ n * (((endSigns Y).sign y : ℤ) : ℝ) *
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b := by
  refine (orientation_eq_iff_signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis b
    (Y.orientation.toFun y)).trans (Iff.of_eq (congrArg (0 < ·) (congrArg (· * _) ?_)))
  change _ = (-1) ^ n * ((((-1 : ℤˣ) ^ n * signOfOrientation
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Y.orientation.toFun y) : ℤˣ) : ℤ) : ℝ)
  push_cast
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

namespace Cobordism

variable {Y₀ Y₁ : ClosedOrientedManifold.{0} n}

/-- Agreement with `InstantonFloer.OrientedCobordism`: every cobordism is one in that sense, on
the same oriented manifold and with the same two ends. -/
theorem exists_instantonFloer (W : Cobordism Y₀ Y₁) :
    ∃ (c : InstantonFloer.OrientedCobordism n (endSigns Y₀) (endSigns Y₁))
      (φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) W.W c.W ∞),
      (∀ y, φ (W.inclIn y) = c.incl (.inl y)) ∧ (∀ y, φ (W.inclOut y) = c.incl (.inr y)) ∧
      ∀ x (b : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) x)),
        b.orientation = W.orientation.toFun x ↔ 0 < ((c.orientation.sign (φ x) : ℤ) : ℝ) *
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det fun i =>
            mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) φ x (b i) := by
  let H := back W (endsInjective W) _ (exists_basepoints Y₀).choose_spec _
    (exists_basepoints Y₁).choose_spec
  refine ⟨⟨⟨H.W, Sum.elim H.incl₀ H.incl₁, H.isClosedEmbedding_sumElim_incl,
    H.contMDiff_sumElim_incl, H.injective_mfderiv_sumElim_incl, H.range_sumElim_incl⟩,
    H.orientation, fun m => ?_, fun m => ?_⟩, unrechartedDiffeomorph n W.W ∞, fun _ => rfl,
    fun _ => rfl, fun x b => ?_⟩
  · have h := H.orientation₀ m
    rw [← H.mfderiv_sumElim_incl_inl m] at h
    exact h
  · have h := H.orientation₁ m
    rw [← H.mfderiv_sumElim_incl_inr m] at h
    exact h
  · refine (orientation_eq_iff_signOfOrientation (rechartStdBasis n) b
      (W.orientation.toFun x)).trans (Iff.of_eq (congrArg (0 < ·) (congrArg (_ * ·) ?_)))
    rw [rechartStdBasis, Basis.det_map]
    refine congrArg (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (funext fun i => ?_)
    exact (DFunLike.congr_fun (mfderiv_toUnrecharted (n := n) x) (b i)).symm

/-- Conversely every cobordism in that sense is a cobordism, on the same oriented manifold and with
the same two ends. -/
theorem exists_of_instantonFloer
    (c : InstantonFloer.OrientedCobordism n (endSigns Y₀) (endSigns Y₁)) :
    ∃ (W : Cobordism Y₀ Y₁) (φ : Diffeomorph (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.W W.W ∞),
      (∀ y, φ (c.incl (.inl y)) = W.inclIn y) ∧ (∀ y, φ (c.incl (.inr y)) = W.inclOut y) ∧
      ∀ x (b : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) x))
        (b' : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (φ x))),
        (∀ i, b' i = mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) φ x (b i)) →
          (b'.orientation = W.orientation.toFun (φ x) ↔ 0 < ((c.orientation.sign x : ℤ) : ℝ) *
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det b) := by
  have hσ (Y : ClosedOrientedManifold.{0} n) (y : Y) : orientationOfSign
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ((-1) ^ n * (endSigns Y).sign y) =
        Y.orientation.toFun y := by
    refine Eq.trans (congrArg _ ?_) (orientationOfSign_signOfOrientation
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Y.orientation.toFun y))
    change (-1 : ℤˣ) ^ n * ((-1 : ℤˣ) ^ n * _) = _
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rfl
  have hσ' (y : Y₀) : orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ((-1) ^ n * -(endSigns Y₀).sign y) = -Y₀.orientation.toFun y :=
    (congrArg _ (mul_neg _ _)).trans
      ((orientationOfSign_neg _ _).trans (congrArg Neg.neg (hσ Y₀ y)))
  have hb (y) : c.incl y ∈ (𝓡∂ (n + 1)).boundary c.W := c.range_incl.subset (mem_range_self y)
  have hd (y) : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) c.incl y :=
    c.contMDiff.mdifferentiableAt (by simp)
  have hin := isImmersion_of_boundary (c.contMDiff.comp ContMDiff.inl) (fun y => hb _) fun y => by
    rw [mfderiv_comp_inl (hd _)]
    exact c.injective_mfderiv _
  have hout := isImmersion_of_boundary (c.contMDiff.comp ContMDiff.inr) (fun y => hb _) fun y => by
    rw [mfderiv_comp_inr (hd _)]
    exact c.injective_mfderiv _
  refine ⟨{ W := Recharted n c.W
            compactSpace := inferInstanceAs (CompactSpace c.W)
            t2Space := inferInstanceAs (T2Space c.W)
            orientation := toRechartedTangentOrientation c.orientation
            inclIn := toRecharted n c.W ∘ c.incl ∘ Sum.inl
            inclOut := toRecharted n c.W ∘ c.incl ∘ Sum.inr
            isSmoothEmbedding_inclIn := ⟨isImmersion_rechart (N := c.W) hin,
              c.isClosedEmbedding.isEmbedding.comp IsEmbedding.inl⟩
            isSmoothEmbedding_inclOut := ⟨isImmersion_rechart (N := c.W) hout,
              c.isClosedEmbedding.isEmbedding.comp IsEmbedding.inr⟩
            disjoint_range := disjoint_left.2 fun _ ⟨y, hy⟩ ⟨z, hz⟩ =>
              Sum.inl_ne_inr (c.isClosedEmbedding.injective (hy.trans hz.symm))
            range_union := ?_
            isBoundaryOrientation_in := ?_
            isBoundaryOrientation_out := ?_ },
    rechartedDiffeomorph n c.W ∞, fun _ => rfl, fun _ => rfl, fun x b b' hbb => ?_⟩
  · refine Eq.trans ?_ (c.range_incl.trans (boundary_rechart n c.W).symm)
    rw [← Sum.elim_range]
    exact congrArg range (funext fun y => by cases y <;> rfl)
  · have h := isBoundaryOrientation_toRecharted c.orientation (c.incl ∘ Sum.inl)
      (fun y => -(endSigns Y₀).sign y) (fun y => (hd _).comp y
        (ContMDiff.inl.mdifferentiableAt one_ne_zero)) (fun y => hb _) fun y => ?_
    · exact fun y b e hb hy => (h y b e hb hy).trans
        (Iff.of_eq (congrArg (e.orientation = ·) (hσ' y)))
    · have := c.isOriented.1 y
      rw [mfderiv_comp_inl (hd _), mul_neg, Units.val_neg, Int.cast_neg, neg_mul, neg_pos]
      exact this
  · have h := isBoundaryOrientation_toRecharted c.orientation (c.incl ∘ Sum.inr)
      (endSigns Y₁).sign (fun y => (hd _).comp y
        (ContMDiff.inr.mdifferentiableAt one_ne_zero)) (fun y => hb _) fun y => ?_
    · exact fun y b e hb hy => (h y b e hb hy).trans
        (Iff.of_eq (congrArg (e.orientation = ·) (hσ Y₁ y)))
    · rw [mfderiv_comp_inr (hd _)]
      exact c.isOriented.2 y
  · refine (orientation_eq_orientationOfSign_iff (rechartStdBasis n) b'
      (c.orientation.sign x)).trans (Iff.of_eq (congrArg (0 < ·) (congrArg (_ * ·) ?_)))
    rw [rechartStdBasis, Basis.det_map]
    refine congrArg (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (funext fun i => ?_)
    exact (congrArg (rechartCLE n).symm ((hbb i).trans
      (DFunLike.congr_fun (mfderiv_toRecharted (n := n) x) (b i)))).trans
        ((rechartCLE n).symm_apply_apply _)

end Cobordism

end

end ClosedOrientedManifold
