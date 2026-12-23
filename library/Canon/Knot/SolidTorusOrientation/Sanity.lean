/-
Tests of orientation-preserving maps of the solid torus into the 3-sphere.
-/
import Canon.Knot.SolidTorusOrientation
import Canon.Knot.PositiveTube.Sanity
import Canon.Lemmas.Topology.ConeExtension

/-!
# Tests of `Knot.PreservesOrientation`

* The map of `ℝ⁴` in the definition agrees, over the open solid torus, with the cone map
  `Knot.solidTorusCone`, which vanishes outside the solid torus; either may be tested.
* The map `(z, w) ↦ (√(1 - |w|² / 4) z, w / 2)` of the solid torus onto a neighbourhood of the
  great circle `x₂ = x₃ = 0` preserves orientation; its composites with the reflection of the
  disc factor and with the reflection of the circle factor do not.
* Reflecting one factor of the solid torus turns a map that preserves orientation into one that
  does not; reflecting both factors keeps the property.
* The condition is asked at every interior point: the standard solid torus folded along a
  diameter of the disc factor has local degree one over one half of the solid torus, and it does
  not preserve orientation.
* Composing with a rotation of the sphere keeps a map orientation-preserving.
* Smooth maps.  For the parametrisation `T` of a neighbourhood of a smooth knot, the map
  `(z, w) ↦ T (arg z, w)` preserves orientation exactly when the determinant of the point `T x`
  and the three partial derivatives of `T` at `x` is positive for all `x`, exactly when `T`
  carries the standard orientation of `ℝ × ℂ` to the orientation of the sphere
  (`Knot.Tube.PreservesOrientation`), and exactly when the boundary circle of the disc factor,
  run counterclockwise, links the core circle `+1` times.
* A knotted example: the solid tori that follow the Clifford torus around the right-handed
  trefoil preserve orientation, whatever their twist, and their mirror images do not.
* Every smooth knot of the 3-sphere is the core of an embedded solid torus that preserves
  orientation.
* An orientation-preserving tube of a subset (`Knot.IsPositiveTube`) is a tube of it whose map
  preserves orientation.
-/

namespace Knot

open Metric Topology
open scoped Manifold

variable {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-! ### The map of `ℝ⁴` in the definition -/

/-- Near a point `(r, θ, x, y)` with `x² + y² < 1`, the cone map `Knot.solidTorusCone ν` is the
map `(r, θ, x, y) ↦ r • ν (exp (iθ), x + iy)` of the definition. -/
theorem solidTorusCone_eventuallyEq_smul
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {u : EuclideanSpace ℝ (Fin 4)} (h : u 2 ^ 2 + u 3 ^ 2 < 1) :
    solidTorusCone ν =ᶠ[𝓝 u] fun v : EuclideanSpace ℝ (Fin 4) =>
      v 0 • (ν (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4)) := by
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
    isOpen_lt (((continuous_euclidean_apply 2).pow 2).add ((continuous_euclidean_apply 3).pow 2))
      continuous_const
  filter_upwards [hopen.mem_nhds h] with v hv
  have hv' : v 2 ^ 2 + v 3 ^ 2 ≤ 1 := le_of_lt hv
  rw [solidTorusCone, if_pos hv']

/-- A map of the solid torus preserves orientation exactly when its cone map
`Knot.solidTorusCone ν`, which vanishes outside the solid torus, has local degree one at the
points `(r, θ, x, y)` with `r > 0` and `x² + y² < 1`: how the map of the definition is continued
outside the solid torus plays no role. -/
theorem preservesOrientation_iff_solidTorusCone :
    PreservesOrientation ν ↔ ∀ u : EuclideanSpace ℝ (Fin 4), 0 < u 0 → u 2 ^ 2 + u 3 ^ 2 < 1 →
      IsOrientationPreservingAt (solidTorusCone ν) u :=
  ⟨fun H u h0 h => (H u h0 h).congr (solidTorusCone_eventuallyEq_smul ν h).symm,
    fun H u h0 h => (H u h0 h).congr (solidTorusCone_eventuallyEq_smul ν h)⟩

/-! ### The standard solid torus and its reflections -/

/-- Example. The map `(z, w) ↦ (√(1 - |w|² / 4) z, w / 2)` of the solid torus into the 3-sphere
preserves orientation: the Jacobian determinant of `(r, θ, x, y) ↦ r • ν (exp (iθ), x + iy)` at
`(r, θ, x, y)` is `r³ / 4`. -/
theorem preservesOrientation_greatCircleTube : PreservesOrientation greatCircleTube :=
  preservesOrientation_iff_solidTorusCone.2 fun u h0 h =>
    (isOrientationPreservingAt_sphereTubeCone h0 (by linarith)).congr
      (solidTorusCone_greatCircleTube_eventuallyEq h).symm

/-- The point `(1, 0, 0, 0)` of `ℝ⁴` lies over the interior of the solid torus, at `r = 1`. -/
theorem single_zero_mem_region :
    (0 : ℝ) < (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 ∧
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 2 ^ 2 +
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 3 ^ 2 < 1 := by
  constructor <;> simp

/-- The reflection of `ℝ⁴` in a coordinate other than the first fixes the point
`(1, 0, 0, 0)`. -/
theorem coordReflection_single_zero {i : Fin 4} (hi : i ≠ 0) :
    SphereDegree.coordReflection i (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
  ext j
  rw [SphereDegree.coordReflection_apply]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [hj]

/-- Property. Reflecting the disc factor of the solid torus turns a map that preserves
orientation into a map that does not. -/
theorem PreservesOrientation.not_comp_discMirror (h : PreservesOrientation ν) :
    ¬ PreservesOrientation (ν ∘ discMirror) := by
  intro h'
  obtain ⟨hu0, hu⟩ := single_zero_mem_region
  have h1 : IsOrientationPreservingAt (solidTorusCone ν)
      (SphereDegree.coordReflection 3 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) := by
    rw [coordReflection_single_zero (by decide)]
    exact preservesOrientation_iff_solidTorusCone.1 h _ hu0 hu
  have h2 : IsOrientationPreservingAt (solidTorusCone ν ∘ SphereDegree.coordReflection 3)
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
    have e : solidTorusCone ν ∘ SphereDegree.coordReflection 3 =
        solidTorusCone (ν ∘ discMirror) :=
      funext fun v => (solidTorusCone_comp_discMirror ν v).symm
    rw [e]
    exact preservesOrientation_iff_solidTorusCone.1 h' _ hu0 hu
  have h3 :=
    (SphereDegree.coordReflection (3 : Fin 4)).det_eq_one_of_isOrientationPreservingAt_comp h1 h2
  rw [SphereDegree.det_coordReflection] at h3
  norm_num at h3

/-- Property. Reversing the circle factor of the solid torus turns a map that preserves
orientation into a map that does not. -/
theorem PreservesOrientation.not_comp_circleReverse (h : PreservesOrientation ν) :
    ¬ PreservesOrientation (ν ∘ circleReverse) := by
  intro h'
  obtain ⟨hu0, hu⟩ := single_zero_mem_region
  have h1 : IsOrientationPreservingAt (solidTorusCone ν)
      (SphereDegree.coordReflection 1 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) := by
    rw [coordReflection_single_zero (by decide)]
    exact preservesOrientation_iff_solidTorusCone.1 h _ hu0 hu
  have h2 : IsOrientationPreservingAt (solidTorusCone ν ∘ SphereDegree.coordReflection 1)
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
    have e : solidTorusCone ν ∘ SphereDegree.coordReflection 1 =
        solidTorusCone (ν ∘ circleReverse) :=
      funext fun v => (solidTorusCone_comp_circleReverse ν v).symm
    rw [e]
    exact preservesOrientation_iff_solidTorusCone.1 h' _ hu0 hu
  have h3 :=
    (SphereDegree.coordReflection (1 : Fin 4)).det_eq_one_of_isOrientationPreservingAt_comp h1 h2
  rw [SphereDegree.det_coordReflection] at h3
  norm_num at h3

/-- Non-example. The mirror image `(z, w) ↦ (√(1 - |w|² / 4) z, conj w / 2)` of the standard
solid torus is again an embedded solid torus around the great circle, and it does not preserve
orientation. -/
theorem isTube_and_not_preservesOrientation_greatCircleTube_comp_discMirror :
    IsTube greatCircle (greatCircleTube ∘ discMirror) ∧
      ¬ PreservesOrientation (greatCircleTube ∘ discMirror) :=
  ⟨isTube_greatCircleTube.comp_discMirror,
    preservesOrientation_greatCircleTube.not_comp_discMirror⟩

/-- Non-example. The standard solid torus with its circle factor reversed,
`(z, w) ↦ (√(1 - |w|² / 4) z⁻¹, w / 2)`, does not preserve orientation. -/
theorem isTube_and_not_preservesOrientation_greatCircleTube_comp_circleReverse :
    IsTube greatCircle (greatCircleTube ∘ circleReverse) ∧
      ¬ PreservesOrientation (greatCircleTube ∘ circleReverse) :=
  ⟨isTube_greatCircleTube.comp_circleReverse,
    preservesOrientation_greatCircleTube.not_comp_circleReverse⟩

/-- Property. Reflecting both the disc factor and the circle factor of the solid torus keeps a
map orientation-preserving: the two reflections together preserve the orientation of the solid
torus. -/
theorem PreservesOrientation.comp_discMirror_comp_circleReverse (h : PreservesOrientation ν) :
    PreservesOrientation (ν ∘ discMirror ∘ circleReverse) := by
  refine preservesOrientation_iff_solidTorusCone.2 fun u h0 hu => ?_
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((SphereDegree.coordReflection (3 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      ((SphereDegree.coordReflection (1 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
  have hL : ∀ v, L v = SphereDegree.coordReflection 3 (SphereDegree.coordReflection 1 v) :=
    fun v => rfl
  have hdet : L.det = 1 := by
    show LinearMap.det (((SphereDegree.coordReflection (3 : Fin 4)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      ((SphereDegree.coordReflection (1 : Fin 4)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) = 1
    rw [LinearMap.det_comp, SphereDegree.det_coordReflection, SphereDegree.det_coordReflection]
    norm_num
  have e : solidTorusCone (ν ∘ discMirror ∘ circleReverse) = solidTorusCone ν ∘ L := by
    funext v
    rw [← Function.comp_assoc, solidTorusCone_comp_circleReverse,
      solidTorusCone_comp_discMirror]
    rfl
  have hLu0 : 0 < L u 0 := by
    rw [hL, SphereDegree.coordReflection_apply, SphereDegree.coordReflection_apply]
    simpa using h0
  have hLu : L u 2 ^ 2 + L u 3 ^ 2 < 1 := by
    rw [hL]
    simp only [SphereDegree.coordReflection_apply]
    simpa using hu
  rw [e]
  exact IsOrientationPreservingAt.comp
    (preservesOrientation_iff_solidTorusCone.1 h (L u) hLu0 hLu)
    (L.isOrientationPreservingAt_of_det_pos (by rw [hdet]; norm_num) u)

/-- Example. The standard solid torus with both factors reflected,
`(z, w) ↦ (√(1 - |w|² / 4) z⁻¹, conj w / 2)`, preserves orientation. -/
theorem preservesOrientation_greatCircleTube_comp_discMirror_comp_circleReverse :
    PreservesOrientation (greatCircleTube ∘ discMirror ∘ circleReverse) :=
  preservesOrientation_greatCircleTube.comp_discMirror_comp_circleReverse

/-! ### Every interior point is tested -/

/-- Non-example (the condition is asked at every interior point). The standard solid torus folded
along the diameter `y = 0` of the disc, `(z, x + iy) ↦ (√(1 - (x² + y²) / 4) z, (x + i|y|) / 2)`,
has a cone map of local degree one at the points `(r, θ, x, y)` with `r > 0`, `x² + y² < 1` and
`y > 0`, where it is the standard solid torus; but it does not preserve orientation, being the
mirror image of the standard solid torus at the points with `y < 0`. -/
theorem not_preservesOrientation_greatCircleTube_fold :
    (∀ u : EuclideanSpace ℝ (Fin 4), 0 < u 0 → u 2 ^ 2 + u 3 ^ 2 < 1 → 0 < u 3 →
      IsOrientationPreservingAt (solidTorusCone fun p : Circle × closedBall (0 : ℂ) 1 =>
        greatCircleTube (p.1, discPoint ⟨(p.2 : ℂ).re, |(p.2 : ℂ).im|⟩)) u) ∧
      ¬ PreservesOrientation fun p : Circle × closedBall (0 : ℂ) 1 =>
        greatCircleTube (p.1, discPoint ⟨(p.2 : ℂ).re, |(p.2 : ℂ).im|⟩) := by
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
    isOpen_lt (((continuous_euclidean_apply 2).pow 2).add ((continuous_euclidean_apply 3).pow 2))
      continuous_const
  have hpos : IsOpen {v : EuclideanSpace ℝ (Fin 4) | 0 < v 3} :=
    isOpen_lt continuous_const (continuous_euclidean_apply 3)
  have hneg : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 3 < 0} :=
    isOpen_lt (continuous_euclidean_apply 3) continuous_const
  constructor
  · intro u h0 hu h3
    refine (preservesOrientation_iff_solidTorusCone.1 preservesOrientation_greatCircleTube
      u h0 hu).congr ?_
    filter_upwards [hopen.mem_nhds hu, hpos.mem_nhds h3] with v hv hv3
    have hv' : v 2 ^ 2 + v 3 ^ 2 ≤ 1 := le_of_lt hv
    have hv3' : (0 : ℝ) < v 3 := hv3
    rw [solidTorusCone_of_le _ hv', solidTorusCone_of_le _ hv']
    show v 0 • (greatCircleTube (Circle.exp (v 1), ⟨⟨v 2, v 3⟩, mk_mem_closedBall hv'⟩) :
      EuclideanSpace ℝ (Fin 4)) =
      v 0 • (greatCircleTube (Circle.exp (v 1), discPoint ⟨v 2, |v 3|⟩) :
        EuclideanSpace ℝ (Fin 4))
    rw [abs_of_pos hv3', discPoint_mk hv']
  · intro H
    have hu0 : (0 : ℝ) < (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) 0 := by simp
    have hu : (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 < 1 := by
      simp
      norm_num
    have hu3 : (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) 3 < 0 := by simp
    have hR0 : SphereDegree.coordReflection 3
        (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) 0 = 1 := by
      rw [SphereDegree.coordReflection_apply]
      simp
    have hR2 : SphereDegree.coordReflection 3
        (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
      rw [SphereDegree.coordReflection_apply]
      simp
    have hR3 : SphereDegree.coordReflection 3
        (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) 3 = 1 / 2 := by
      rw [SphereDegree.coordReflection_apply]
      simp
    have h1 : IsOrientationPreservingAt (solidTorusCone greatCircleTube)
        (SphereDegree.coordReflection 3 (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4))) :=
      preservesOrientation_iff_solidTorusCone.1 preservesOrientation_greatCircleTube _
        (by rw [hR0]; norm_num) (by rw [hR2, hR3]; norm_num)
    have h2 : IsOrientationPreservingAt
        (solidTorusCone greatCircleTube ∘ SphereDegree.coordReflection 3)
        (!₂[1, 0, 0, -(1 / 2)] : EuclideanSpace ℝ (Fin 4)) := by
      have e : solidTorusCone greatCircleTube ∘ SphereDegree.coordReflection 3 =
          solidTorusCone (greatCircleTube ∘ discMirror) :=
        funext fun v => (solidTorusCone_comp_discMirror greatCircleTube v).symm
      rw [e]
      refine (preservesOrientation_iff_solidTorusCone.1 H _ hu0 hu).congr ?_
      filter_upwards [hopen.mem_nhds hu, hneg.mem_nhds hu3] with v hv hv3
      have hv' : v 2 ^ 2 + v 3 ^ 2 ≤ 1 := le_of_lt hv
      have hv'' : v 2 ^ 2 + (-v 3) ^ 2 ≤ 1 := by rwa [neg_sq]
      have hv3' : v 3 < 0 := hv3
      rw [solidTorusCone_of_le _ hv', solidTorusCone_of_le _ hv']
      show v 0 • (greatCircleTube (Circle.exp (v 1), discPoint ⟨v 2, |v 3|⟩) :
          EuclideanSpace ℝ (Fin 4)) =
        v 0 • (greatCircleTube (discMirror (Circle.exp (v 1),
          ⟨⟨v 2, v 3⟩, mk_mem_closedBall hv'⟩)) : EuclideanSpace ℝ (Fin 4))
      rw [abs_of_neg hv3', discPoint_mk hv'']
      rfl
    have h3 :=
      (SphereDegree.coordReflection (3 : Fin 4)).det_eq_one_of_isOrientationPreservingAt_comp
        h1 h2
    rw [SphereDegree.det_coordReflection] at h3
    norm_num at h3

/-! ### Rotations of the sphere -/

/-- Property. Composing with a rotation of the sphere, the restriction of a linear isometry of
`ℝ⁴` of determinant `1`, keeps a map orientation-preserving. -/
theorem PreservesOrientation.rotation_comp (h : PreservesOrientation ν)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)) = 1)
    (ν' : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν' : ∀ p, (ν' p : EuclideanSpace ℝ (Fin 4)) = R (ν p)) : PreservesOrientation ν' := by
  intro u h0 hu
  have e : (fun v : EuclideanSpace ℝ (Fin 4) =>
      v 0 • (ν' (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4))) =
      R ∘ fun v : EuclideanSpace ℝ (Fin 4) =>
        v 0 • (ν (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4)) := by
    funext v
    rw [Function.comp_apply, hν', map_smul]
  rw [e]
  exact IsOrientationPreservingAt.comp ((R.isOrientationPreservingAt_iff_det_eq_one _).2 hR)
    (h u h0 hu)

/-! ### Positive tubes -/

/-- Link with orientation-preserving tubes. A map is an orientation-preserving tube of `K`
(`Knot.IsPositiveTube`) exactly when it is a tube of `K` and preserves orientation. -/
theorem isPositiveTube_iff_isTube_and_preservesOrientation :
    IsPositiveTube K ν ↔ IsTube K ν ∧ PreservesOrientation ν :=
  ⟨fun h => ⟨h.isTube, preservesOrientation_iff_solidTorusCone.2 h.isOrientationPreservingAt⟩,
    fun h => ⟨h.1, preservesOrientation_iff_solidTorusCone.1 h.2⟩⟩

/-! ### Smooth maps -/

/-- Link with the preservation of orientation by smooth parametrisations. For the parametrisation
`T` of a neighbourhood of a smooth knot in the 3-sphere, the map `(z, w) ↦ T (arg z, w)` of the
solid torus preserves orientation exactly when `T` carries the standard orientation of `ℝ × ℂ`
to the standard orientation of the 3-sphere. -/
theorem preservesOrientation_iff_tube_preservesOrientation
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) :
    PreservesOrientation (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) ↔
      T.PreservesOrientation (Manifold.sphereOrientation 3) := by
  rw [← isPositiveTube_iff_tube_preservesOrientation T,
    isPositiveTube_iff_isTube_and_preservesOrientation]
  exact ⟨fun h => ⟨Manifold3.isTube_tubeSolidTorus T, h⟩, fun h => h.2⟩

/-- Value. For the parametrisation `T` of a neighbourhood of a smooth knot in the 3-sphere, the
map `(z, w) ↦ T (arg z, w)` of the solid torus preserves orientation exactly when, at every
point `x` of `ℝ × ℂ`, the determinant of the four vectors of `ℝ⁴` formed by the point `T x` and
the derivatives of `T` at `x` in the directions `(1, 0)`, `(0, 1)` and `(0, i)` is positive. -/
theorem preservesOrientation_iff_tube_det_pos
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) :
    PreservesOrientation (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) ↔
      ∀ x : ℝ × ℂ,
        0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
          (![(T 0 x : EuclideanSpace ℝ (Fin 4)),
            fderiv ℝ (fun y => (T 0 y : EuclideanSpace ℝ (Fin 4))) x (1, 0),
            fderiv ℝ (fun y => (T 0 y : EuclideanSpace ℝ (Fin 4))) x (0, 1),
            fderiv ℝ (fun y => (T 0 y : EuclideanSpace ℝ (Fin 4))) x (0, Complex.I)] a) b).det :=
  (preservesOrientation_iff_tube_preservesOrientation T).trans
    ((Tube.preservesOrientation_sphere_iff T).trans
      ⟨fun h x => h 0 x, fun h i x => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact h x⟩)

/-- Convention check (the right-hand rule). For the parametrisation `T` of a neighbourhood of a
smooth knot `K` in the 3-sphere, the map `(z, w) ↦ T (arg z, w)` of the solid torus preserves
orientation exactly when the knot, with the direction of the circle factor, and the circle
`θ ↦ T (0, e^{iθ})`, the boundary of the disc factor run counterclockwise, have linking number
`1`. -/
theorem preservesOrientation_iff_sphereLinkingNumber
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, P 0 t = K 0 t) (h1 : ∀ t, P 1 t = T 0 (0, Complex.exp (t * Complex.I))) :
    PreservesOrientation (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) ↔ P.sphereLinkingNumber 0 1 = 1 := by
  rw [← isPositiveTube_iff_sphereLinkingNumber_meridian T P h0 h1,
    isPositiveTube_iff_isTube_and_preservesOrientation]
  exact ⟨fun h => ⟨Manifold3.isTube_tubeSolidTorus T, h⟩, fun h => h.2⟩

/-- Existence. Every smooth knot of the 3-sphere is the core circle of an embedded solid torus
whose parametrisation preserves orientation. -/
theorem exists_isTube_preservesOrientation_carrier
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTube K.carrier ν ∧ PreservesOrientation ν := by
  obtain ⟨ν, hν⟩ := exists_isPositiveTube_carrier K
  exact ⟨ν, isPositiveTube_iff_isTube_and_preservesOrientation.1 hν⟩

/-! ### The trefoil -/

/-- Example (a knotted solid torus). For every `k`, a map of the solid torus into the 3-sphere
with the values `rightTrefoilTubeFun k t w` at the points `(e^{it}, w)`, the `k` times twisted
solid torus that follows the Clifford torus around the right-handed trefoil `T(2, 3)`, is a
tube of the trefoil and preserves orientation. -/
theorem isTube_and_preservesOrientation_trefoil (k : ℤ)
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = rightTrefoilTubeFun k t w) :
    IsTube (torusKnot 2 3 (by decide)).carrier ν ∧ PreservesOrientation ν :=
  isPositiveTube_iff_isTube_and_preservesOrientation.1 (isPositiveTube_trefoil k ν hν)

/-- Non-example. The mirror image `(e^{it}, w) ↦ rightTrefoilTubeFun k t (conj w)` of the solid
torus around the trefoil does not preserve orientation. -/
theorem not_preservesOrientation_trefoil_comp_discMirror (k : ℤ)
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = rightTrefoilTubeFun k t w) :
    ¬ PreservesOrientation (ν ∘ discMirror) :=
  (isTube_and_preservesOrientation_trefoil k ν hν).2.not_comp_discMirror

end Knot
