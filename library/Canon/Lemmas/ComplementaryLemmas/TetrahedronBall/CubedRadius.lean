/-
The ball with a piecewise linear structure for which it is not a smoothing.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing
import Canon.Lemmas.ComplementaryLemmas.SegmentVelocity
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.CubedTetrahedron

/-!
# A piecewise linear ball with another smooth structure

The tetrahedron is mapped onto the closed unit ball of `ℝ³` with the cube of the radius for the
radius. Its segments from the centre start with velocity zero, so the ball, with its usual smooth
structure, is not a smoothing of this piecewise linear structure.

## Main results

* `ComplementaryLemmas.not_isSmoothing_of_hasDerivWithinAt_zero`: a smooth structure for which some
  segment of the triangulation starts with velocity zero is not a smoothing.
* `ComplementaryLemmas.TetrahedronBall.not_isSmoothing_cubedTetrahedron`: no smooth structure of the ball
  whose chart at the centre is differentiable there is a smoothing of it.
-/

noncomputable section

open Set Filter Topology Manifold
open scoped Manifold ContDiff

namespace ComplementaryLemmas.TetrahedronBall

/-- The point of the tetrahedron at the time `t` on the way from the centre to a vertex. -/
def ray (t : ℝ) : EuclideanSpace ℝ (Fin 4) := centre + t • (EuclideanSpace.single 0 1 - centre)

/-- The way from the centre to a vertex lies in the tetrahedron. -/
theorem ray_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ray t ∈ complex.space := by
  refine (mem_space _).2 ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [ray] <;> linarith [ht.1, ht.2]
  · simp [ray, Fin.sum_univ_four]
    ring

/-- The way from the centre to a vertex is continuous. -/
theorem continuous_ray : Continuous ray := by
  unfold ray
  fun_prop

/-- The tetrahedron seen in space: the way from the centre is straight. -/
theorem toSpace_ray (t : ℝ) : toSpace (ray t) = t • toSpace (EuclideanSpace.single 0 1) := by
  rw [ray, map_add, map_smul, map_sub, toSpace_centre, zero_add, sub_zero]

/-- With the cube of the radius, the way from the centre to a vertex starts with velocity zero. -/
theorem hasDerivWithinAt_ray :
    HasDerivWithinAt (fun t => ‖toBall (ray t)‖ ^ 2 • toBall (ray t)) 0 (Icc 0 1) 0 := by
  set e := toSpace (EuclideanSpace.single 0 1) with he
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- The map onto the ball multiplies by a continuous factor.
  have hball : ∀ t, toBall (ray t) = t • (√(size (ray t)))⁻¹ • e := fun t => by
    rw [toBall, toSpace_ray, smul_comm]
  have hc : ContinuousAt (fun t => ‖toBall (ray t)‖ ^ 2 • (√(size (ray t)))⁻¹ • e) 0 := by
    have h1 : ContinuousAt (fun t => (√(size (ray t)))⁻¹) 0 :=
      ((continuous_size.comp continuous_ray).sqrt.continuousAt).inv₀
        (Real.sqrt_pos.2 (size_pos (ray_mem h0))).ne'
    have h2 : ContinuousAt (fun t => toBall (ray t)) 0 := by
      simp only [hball]
      exact continuousAt_id.smul (h1.smul continuousAt_const)
    exact (h2.norm.pow 2).smul (h1.smul continuousAt_const)
  have h3 : HasDerivAt (fun t => ‖toBall (ray t)‖ ^ 2 • toBall (ray t)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h4 := hc.tendsto
    rw [hball 0, zero_smul, norm_zero, zero_pow two_ne_zero, zero_smul] at h4
    refine (h4.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, hball 0, zero_smul, smul_zero, sub_zero]
    generalize ‖toBall (ray t)‖ ^ 2 = c
    rw [hball t, smul_comm c t, inv_smul_smul₀ ht]
  exact h3.hasDerivWithinAt

/-- A smooth structure on a piecewise linear manifold is not a smoothing of it if some straight
segment of the triangulation starts with velocity zero. -/
theorem _root_.ComplementaryLemmas.not_isSmoothing_of_hasDerivWithinAt_zero {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {P : PLManifold 3 M}
    {x v : EuclideanSpace ℝ (Fin P.N)} (hv : v ≠ 0) (γ : ℝ → P.complex.space)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = x + t • v)
    (h : HasDerivWithinAt (fun t => extChartAt (𝓡∂ 3) (P.homeo (γ 0)) (P.homeo (γ t))) 0
      (Icc 0 1) 0) : ¬ P.IsSmoothing := fun hS => by
  have hP : ∀ y : P.complex.space, (spaceTriangulation P).homeo y = P.homeo y := fun y =>
    Homeomorph.ofTopologyEq_apply P.homeo _ rfl y
  refine not_isCompatibleSmoothing_of_hasDerivWithinAt_zero (T := spaceTriangulation P)
    P.isCombinatorialManifoldWithBoundary.1 hv γ hγ ?_ hS.2
  simpa only [hP] using h

/-- The ball is not a smoothing of the tetrahedron with the cube of the radius, if the chart at the
centre is differentiable there. -/
theorem not_isSmoothing_cubedTetrahedron
    [ChartedSpace (EuclideanHalfSpace 3) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)]
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : DifferentiableAt ℝ φ 0)
    (h : ∀ᶠ y in 𝓝 origin, extChartAt (𝓡∂ 3) origin y = φ y) :
    ¬ cubedTetrahedron.IsSmoothing := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → complex.space, ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = ray t :=
    ⟨fun t => ⟨ray (projIcc 0 1 zero_le_one t), ray_mem (projIcc (0 : ℝ) 1 zero_le_one t).2⟩,
      fun t ht => congrArg (fun s : Icc (0 : ℝ) 1 => ray s) (projIcc_of_mem zero_le_one ht)⟩
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, (cubeRadius (toClosedBall (γ t))).1 =
      ‖toBall (ray t)‖ ^ 2 • toBall (ray t) := fun t ht => by
    rw [cubeRadius_apply, ← hγ t ht]
    rfl
  have hu0 : ‖toBall (ray 0)‖ ^ 2 • toBall (ray 0) = 0 := by simp [toBall, toSpace_ray]
  have hor : cubeRadius (toClosedBall (γ 0)) = origin := Subtype.ext ((hu 0 h0).trans hu0)
  have hlim : Tendsto (fun t => cubeRadius (toClosedBall (γ t))) (𝓝[Icc 0 1] 0) (𝓝 origin) := by
    refine tendsto_subtype_rng.2 (Tendsto.congr' (f₁ := fun t =>
      ‖toBall (ray t)‖ ^ 2 • toBall (ray t)) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hu t ht).symm
    · have h1 := hasDerivWithinAt_ray.continuousWithinAt.tendsto
      rwa [hu0] at h1
  have hd : HasDerivWithinAt (fun t => φ (‖toBall (ray t)‖ ^ 2 • toBall (ray t)))
      (fderiv ℝ φ 0 0) (Icc 0 1) 0 :=
    HasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (by rw [hu0]; exact hφ.hasFDerivAt)
      hasDerivWithinAt_ray
  rw [map_zero] at hd
  have hd' : HasDerivWithinAt (fun t => extChartAt (𝓡∂ 3) (cubeRadius (toClosedBall (γ 0)))
      (cubeRadius (toClosedBall (γ t)))) 0 (Icc 0 1) 0 := by
    rw [hor]
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hlim.eventually h, self_mem_nhdsWithin] with t ht ht'
      rw [ht, hu t ht']
    · rw [hor, h.self_of_nhds, hu0]
      rfl
  have hv : (EuclideanSpace.single 0 1 - centre : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
    norm_num at h1
  exact not_isSmoothing_of_hasDerivWithinAt_zero (P := cubedTetrahedron) hv γ hγ hd'

end ComplementaryLemmas.TetrahedronBall
