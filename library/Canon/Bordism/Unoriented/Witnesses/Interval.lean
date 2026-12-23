/-
The point, the spheres, and the interval as an unoriented bordism between points.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Bordism.Unoriented.Ends
import Canon.Lemmas.Bordism.Interval
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.Connected

/-!
# The point, the spheres and the interval, without orientations

The simplest closed manifold is the point, and the simplest bordism with nonempty ends is the
interval `[0, 1]`, a bordism from the point to itself.  The unit spheres are closed manifolds of
every dimension.  These are the unoriented twins of the oriented witnesses of
`Canon.Bordism.Witnesses.Interval`; there is only one point, since a point has no sign.

## Main definitions

* `Unoriented.BordismB.point`: the point, a closed manifold of dimension zero.
* `Unoriented.BordismB.unitSphere n`: the unit sphere of `ℝⁿ⁺¹`, a closed manifold of dimension
  `n`.
* `Unoriented.BordismB.interval`: the segment `[0, 1]` as a bordism from the point to the point.
  Its collars are `(t, *) ↦ t / (1 + 2 t)` at the end point `0` and
  `(t, *) ↦ 1 - t / (1 + 2 t)` at the end point `1`.
* `Unoriented.BordismB.flippedInterval`: the segment with its two collars exchanged.
* `Unoriented.BordismB.squeezedInterval`: the segment with the collar of the end point `0`
  squeezed into `[0, 1/4)` away from the boundary, and the same collar of the end point `1`.

## Main statements

* `Unoriented.BordismB.connectedSpace_unitSphere`, `Unoriented.BordismB.infinite_unitSphere`,
  `Unoriented.BordismB.not_connectedSpace_unitSphere_zero`: the spheres of positive dimension are
  connected and infinite; the sphere of dimension zero is not connected.
* `Unoriented.BordismB.flippedInterval_equiv_interval`: the interval run backwards is equivalent
  to the interval, by the flip `s ↦ 1 - s`.
* `Unoriented.BordismB.interval_equiv_squeezedInterval`,
  `Unoriented.BordismB.not_exists_continuous_interval_squeezedInterval`: the interval is
  equivalent to its squeezed copy, by the identity, although no continuous map matches the whole
  collars.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open _root_.BordismB

/-- The point: the one-point manifold `ℝ⁰` of dimension zero. -/
def point : ClosedManifold 0 where
  carrier := EuclideanSpace ℝ (Fin 0)

/-- The point has exactly one point. -/
instance : Unique point.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹`, a closed manifold of dimension `n`.  For `n = 0` it consists
of the two points `1` and `-1` of the line. -/
def unitSphere (n : ℕ) : ClosedManifold n where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The sphere has a point. -/
theorem nonempty_unitSphere (n : ℕ) : Nonempty (unitSphere n).carrier :=
  ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)⟩

/-- The sphere of positive dimension is connected. -/
theorem connectedSpace_unitSphere (n : ℕ) : ConnectedSpace (unitSphere (n + 1)).carrier := by
  have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) := by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_cast
    omega
  exact isConnected_iff_connectedSpace.1 h

/-- The sphere of positive dimension has infinitely many points. -/
theorem infinite_unitSphere (n : ℕ) : Infinite (unitSphere (n + 1)).carrier := by
  have h : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) := by
    apply isPreconnected_sphere
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_cast
    omega
  have hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1).Nontrivial := by
    refine ⟨EuclideanSpace.single 0 1, by simp, EuclideanSpace.single 0 (-1), by simp, ?_⟩
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1 + 1)) => x 0) h
    simp at h0
    linarith
  exact Set.infinite_coe_iff.2 (IsPreconnected.infinite_of_nontrivial h hs)

/-- The sphere of dimension zero, the two points `1` and `-1` of the line, is not connected. -/
theorem not_connectedSpace_unitSphere_zero : ¬ ConnectedSpace (unitSphere 0).carrier := by
  intro hc
  have hc' : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := hc
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → ℝ := fun x => x.1 0
  have hf : Continuous f := by fun_prop
  have h1 : f ⟨EuclideanSpace.single 0 1, by simp⟩ = 1 := by simp [f]
  have h2 : f ⟨EuclideanSpace.single 0 (-1), by simp⟩ = -1 := by simp [f]
  obtain ⟨x, hx⟩ : (0 : ℝ) ∈ Set.range f := by
    have hI := intermediate_value_univ (⟨EuclideanSpace.single 0 (-1), by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) ⟨EuclideanSpace.single 0 1, by simp⟩ hf
    apply hI
    rw [h1, h2]
    constructor <;> norm_num
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := by
    exact mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hx1
  have hx0 : (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 0 := hx
  rw [hx0] at hx1
  simp at hx1

/-- The interval: the segment `[0, 1]` as a bordism from the point to the point.  The incoming
end is the end point `0`, with collar `(t, *) ↦ t / (1 + 2 t)`, and the outgoing end is the end
point `1`, with collar `(t, *) ↦ 1 - t / (1 + 2 t)`. -/
def interval : BordismB point point :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1
    inCollar := intervalInCollar
    outCollar := intervalOutCollar
    isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
        isLocalDiffeomorph_intervalInCollar
        isLocalDiffeomorph_intervalOutCollar
    injective_collar := Manifold.injective_elimCollar
        injective_intervalInCollar
        injective_intervalOutCollar
        disjoint_range_intervalCollars
    boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar boundary_interval }

/-- The real coordinate of a point of the incoming collar of the interval: the point with
half-line coordinate `t` goes to `t / (1 + 2 t)`. -/
theorem coe_interval_inCollar (p : EuclideanHalfSpace 1 × point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.inCollar p) : ℝ) =
      Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  coe_intervalInCollar p

/-- The real coordinate of a point of the outgoing collar of the interval: the point with
half-line coordinate `t` goes to `1 - t / (1 + 2 t)`. -/
theorem coe_interval_outCollar (p : EuclideanHalfSpace 1 × point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.outCollar p) : ℝ) =
      1 - Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  coe_intervalOutCollar p

/-- The incoming end of the interval is the end point `0`. -/
theorem coe_interval_inEnd (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.inEnd x) : ℝ) = 0 :=
  (coe_intervalInCollar (Manifold.halfLineMk 0, x)).trans
    (by rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero])

/-- The outgoing end of the interval is the end point `1`. -/
theorem coe_interval_outEnd (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.outEnd x) : ℝ) = 1 :=
  (coe_intervalOutCollar (Manifold.halfLineMk 0, x)).trans
    (by rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, sub_zero])

/-- The interval run backwards: the segment `[0, 1]` as a bordism from the point to the point
whose incoming end is the end point `1` and whose outgoing end is the end point `0`. -/
def flippedInterval : BordismB point point :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1
    inCollar := intervalOutCollar
    outCollar := intervalInCollar
    isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
        isLocalDiffeomorph_intervalOutCollar
        isLocalDiffeomorph_intervalInCollar
    injective_collar := Manifold.injective_elimCollar
        injective_intervalOutCollar
        injective_intervalInCollar
        disjoint_range_intervalCollars.symm
    boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
        (boundary_interval.trans (Set.union_comm _ _)) }

/-- The incoming end of the interval run backwards is the end point `1`. -/
theorem coe_flippedInterval_inEnd (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from flippedInterval.inEnd x) : ℝ) = 1 :=
  coe_interval_outEnd x

/-- The outgoing end of the interval run backwards is the end point `0`. -/
theorem coe_flippedInterval_outEnd (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from flippedInterval.outEnd x) : ℝ) = 0 :=
  coe_interval_inEnd x

/-- The interval run backwards is equivalent to the interval: the flip `s ↦ 1 - s` is a
diffeomorphism from the one to the other which carries the collars to the collars. -/
theorem flippedInterval_equiv_interval : flippedInterval.Equiv interval :=
  ⟨intervalFlip, ⟨1, one_pos, fun p _ => intervalFlip_outCollar p⟩,
    ⟨1, one_pos, fun p _ => intervalFlip_inCollar p⟩⟩

/-- The interval with a squeezed incoming collar: the segment `[0, 1]`, where the collar of the
end point `0` is followed by a diffeomorphism of the segment which fixes `[0, 1/8]` and carries
`[0, 1/2)` into `[0, 1/4)`; the collar of the end point `1` is that of the interval.  The two
incoming collars agree where `t ≤ 1/6`, but not everywhere. -/
def squeezedInterval : BordismB point point :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1
    inCollar := intervalSqueezedCollar
    outCollar := intervalOutCollar
    isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
        isLocalDiffeomorph_intervalSqueezedCollar
        isLocalDiffeomorph_intervalOutCollar
    injective_collar := Manifold.injective_elimCollar
        injective_intervalSqueezedCollar
        injective_intervalOutCollar
        disjoint_range_intervalSqueezedCollar
    boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
        boundary_interval_squeezed }

/-- The interval is equivalent to the interval with the squeezed collar: the identity of the
segment is a diffeomorphism which carries the collars to the collars where the half-line
coordinate is less than `1/6`. -/
theorem interval_equiv_squeezedInterval : interval.Equiv squeezedInterval :=
  ⟨Diffeomorph.refl (𝓡∂ (0 + 1)) interval.carrier ∞,
    ⟨1 / 6, by norm_num, fun _ hp => (intervalSqueezedCollar_of_le (le_of_lt hp)).symm⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- The equivalence of the interval with its squeezed copy cannot be read off the whole
collars: no continuous map between the two carries the whole incoming collar to the whole
incoming collar and the whole outgoing collar to the whole outgoing collar. -/
theorem not_exists_continuous_interval_squeezedInterval :
    ¬ ∃ χ : interval.carrier → squeezedInterval.carrier, Continuous χ ∧
      (∀ p, χ (interval.inCollar p) = squeezedInterval.inCollar p) ∧
      ∀ q, χ (interval.outCollar q) = squeezedInterval.outCollar q :=
  not_exists_continuous_intervalSqueezedCollar

end BordismB

end

end Unoriented
