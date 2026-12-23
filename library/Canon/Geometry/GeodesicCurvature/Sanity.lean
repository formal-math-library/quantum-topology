/-
Tests for the geodesic curvature of a co-oriented closed curve.
-/
import Canon.Bordism.Higher.TangentSpace
import Canon.Geometry.GeodesicCurvature
import Canon.Lemmas.Geometry.GeodesicCurvature

/-!
# Tests for the geodesic curvature

The surfaces: the plane `z = 0` and the unit sphere are embedded surfaces, a smooth submanifold
of dimension two is an embedded surface, the tangent spaces of an embedded surface are planes,
the kernels of the derivatives of its equations, and they agree with the tangent spaces of
submanifolds; the whole space, a point and the union of two planes that cross are not embedded
surfaces, and they contain no co-oriented curve.  A surface with boundary: the closed unit
disk of the plane is an embedded surface and not a submanifold, its tangent spaces are planes
at the points of its boundary circle too, and the boundary circle, co-oriented into the disk,
has geodesic curvature `1` and total geodesic curvature `2 π`.

The examples are round circles, each built as a co-oriented closed curve with its geodesic
curvature computed: the unit circle of the plane with the outward normal, where the
geodesic curvature is `-1`, circles of any radius in the plane, and the circle of radius `r` at
height `h` on the unit sphere, where it is `h / r`, so that a great circle, a geodesic, has
geodesic curvature `0` although it is curved in space.  The general properties: a closed curve
has exactly two co-orientations, a normal field and its negative, and the geodesic curvature
changes sign with the co-orientation; it is the normal component of the acceleration in space,
it is a continuous function on the curve, it is the signed curvature for plane curves, and
`∇_T T` is the geodesic curvature times the normal field.  The surface of a co-oriented curve
has a tangent plane at each of its points.  A closed curve that runs through a circle at unit
speed has the length of the circle.  The geodesic curvature at a point of the
curve does not depend on the arc-length parametrization, its starting point and its direction.
What fails: a point contains no curve, a straight line is not closed, and the tangent field of a
curve or a field normal to the surface is no co-orientation.
-/

namespace EuclideanSurface

namespace GeodesicCurvatureSanity

open scoped InnerProductSpace ContDiff

/-! ### Embedded surfaces and their tangent planes -/

/-- The plane `z = 0` is a surface embedded in the space. -/
theorem isEmbeddedSurface_plane : IsEmbeddedSurface plane :=
  EuclideanSurface.isEmbeddedSurface_plane

/-- The unit sphere is a surface embedded in the space. -/
theorem isEmbeddedSurface_sphere :
    IsEmbeddedSurface (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  EuclideanSurface.isEmbeddedSurface_sphere

/-- The smooth submanifolds of dimension two of the space are embedded surfaces, those without
boundary. -/
theorem isEmbeddedSurface_of_isSubmanifold (S : Set (EuclideanSpace ℝ (Fin 3)))
    (h : HigherBord.IsSubmanifold 2 S) : IsEmbeddedSurface S :=
  EuclideanSurface.isEmbeddedSurface_of_isSubmanifold h

/-- A subset of the space which near each of its points is the zero set of a smooth function
with non-zero derivative is an embedded surface: no boundary is needed. -/
theorem isEmbeddedSurface_of_forall_equation (S : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ q ∈ S, ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ f ∧ fderiv ℝ f q ≠ 0 ∧ IsOpen U ∧ q ∈ U ∧ S ∩ U = {x ∈ U | f x = 0}) :
    IsEmbeddedSurface S :=
  EuclideanSurface.isEmbeddedSurface_of_forall_equation h

/-- The tangent spaces of an embedded surface are planes. -/
theorem finrank_tangentSpace {S : Set (EuclideanSpace ℝ (Fin 3))} (h : IsEmbeddedSurface S)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) : Module.finrank ℝ (tangentSpace S p) = 2 :=
  h.finrank_tangentSpace hp

/-- The tangent plane of a surface without boundary at one of its points consists of the tangent
directions of the surface: their span adds nothing. -/
theorem coe_tangentSpace {S : Set (EuclideanSpace ℝ (Fin 3))} (h : HigherBord.IsSubmanifold 2 S)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) :
    (tangentSpace S p : Set (EuclideanSpace ℝ (Fin 3))) = tangentConeAt ℝ S p :=
  coe_tangentSpace_of_isSubmanifold h hp

/-- The tangent plane of a surface at a point `p` is the kernel of the derivative at `p` of an
equation of the surface near `p`. -/
theorem tangentSpace_eq_ker {S U : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : fderiv ℝ f p ≠ 0) (hU : IsOpen U) (hp : p ∈ U) (hS : S ∩ U = {x ∈ U | f x = 0})
    (hpS : p ∈ S) :
    tangentSpace S p = LinearMap.ker (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) :=
  tangentSpace_eq_ker_of_equation hf hd hU hp hS hpS

/-- The tangent plane of a surface without boundary at one of its points is its tangent space as
a submanifold of the space. -/
theorem tangentSpace_eq_higherBord {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : HigherBord.IsSubmanifold 2 S) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) :
    tangentSpace S p = HigherBord.tangentSpace S p :=
  tangentSpace_eq_of_isSubmanifold h hp

/-- The tangent plane of a surface at a point `p`, a point of its boundary or not, is the kernel
of the derivative at `p` of the function `f` when the surface is near `p` the part `0 ≤ g` of
the zero set of `f`. -/
theorem tangentSpace_eq_ker_of_boundary {S U : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hd : fderiv ℝ f p ≠ 0)
    (hb : g p = 0 → ∃ v, fderiv ℝ f p v = 0 ∧ fderiv ℝ g p v ≠ 0) (hU : IsOpen U) (hp : p ∈ U)
    (hS : S ∩ U = {x ∈ U | f x = 0 ∧ 0 ≤ g x}) (hpS : p ∈ S) :
    tangentSpace S p = LinearMap.ker (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) :=
  tangentSpace_eq_ker_of_boundary_equation hf hg hd hb hU hp hS hpS

/-- The tangent space of the plane `z = 0` at each of its points consists of the vectors with
vanishing third coordinate: it is the plane itself. -/
theorem mem_tangentSpace_plane_iff {p v : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ plane) :
    v ∈ tangentSpace plane p ↔ v 2 = 0 :=
  EuclideanSurface.mem_tangentSpace_plane_iff hp

/-- The tangent space of the unit sphere at its point `p` consists of the vectors perpendicular
to `p`. -/
theorem mem_tangentSpace_sphere_iff {p v : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    v ∈ tangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p ↔ ⟪p, v⟫_ℝ = 0 :=
  EuclideanSurface.mem_tangentSpace_sphere_iff hp

/-- The whole space is not a surface. -/
theorem not_isEmbeddedSurface_univ :
    ¬ IsEmbeddedSurface (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) :=
  EuclideanSurface.not_isEmbeddedSurface_univ

/-- A point is not a surface. -/
theorem not_isEmbeddedSurface_singleton (q : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsEmbeddedSurface {q} :=
  EuclideanSurface.not_isEmbeddedSurface_singleton q

/-- The union of the planes `x = 0` and `z = 0` is not an embedded surface: it is the zero set
of the smooth function `x z`, whose derivative vanishes on the line where the planes cross. -/
theorem not_isEmbeddedSurface_two_planes :
    ¬ IsEmbeddedSurface {x : EuclideanSpace ℝ (Fin 3) | x 0 * x 2 = 0} :=
  EuclideanSurface.not_isEmbeddedSurface_two_planes

/-! ### A surface with boundary: the closed disk -/

/-- The closed unit disk of the plane `z = 0` is an embedded surface; the unit circle is its
boundary. -/
theorem isEmbeddedSurface_disk :
    IsEmbeddedSurface {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} :=
  EuclideanSurface.isEmbeddedSurface_disk

/-- The closed unit disk is not a submanifold of the space: it has a boundary. -/
theorem not_isSubmanifold_disk :
    ¬ HigherBord.IsSubmanifold 2 {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} :=
  EuclideanSurface.not_isSubmanifold_disk

/-- The tangent space of the closed unit disk at each of its points, the points of the boundary
circle included, is the plane `z = 0`. -/
theorem mem_tangentSpace_disk_iff {p v : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1}) :
    v ∈ tangentSpace {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} p ↔ v 2 = 0 :=
  EuclideanSurface.mem_tangentSpace_disk_iff hp

/-- The boundary circle `t ↦ (cos t, sin t)` of the closed unit disk, with the normal
`N(z) = -z` that points into the disk, is a co-oriented closed curve of the disk of length
`2 π`, and its geodesic curvature is `1` at every point. -/
theorem exists_coorientedCurve_disk_boundary :
    ∃ C : CoorientedCurve {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1},
      C.length = 2 * Real.pi ∧ (∀ s, C s = !₂[Real.cos s, Real.sin s, 0]) ∧
        (∀ s, C.normal s = -C s) ∧ ∀ s, C.geodesicCurvature s = 1 := by
  obtain ⟨C, hl, hC, hn⟩ := EuclideanSurface.exists_coorientedCurve_disk_boundary
  have hC' : ∀ s, C s = !₂[Real.cos s, Real.sin s, 0] := fun s => by
    rw [hC, circle, div_one, one_mul, one_mul]
  have hn' : ∀ s, C.normal s = -C s := fun s => by
    rw [hn, hC]
    show -radialNormal 1 s = -circle 1 0 s
    rw [radialNormal, circle, one_mul, one_mul]
  have hnorm : ∀ s, ‖C s‖ = 1 := fun s => by
    rw [hC, norm_circle]
    norm_num
  refine ⟨C, by rw [hl, mul_one], hC', hn', fun s => ?_⟩
  rw [C.geodesicCurvature_of_normal_eq_smul hnorm (c := -1)
    (fun s => by rw [hn', neg_one_smul]) s, neg_neg]

/-- The boundary circle of the closed unit disk with the normal that points into the disk has
geodesic curvature `1`, whatever its parametrization by arc length. -/
theorem geodesicCurvature_disk_boundary_inward
    (C : CoorientedCurve {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1})
    (h : ∀ s, ‖C s‖ = 1) (hn : ∀ s, C.normal s = -C s) (s : ℝ) : C.geodesicCurvature s = 1 := by
  rw [C.geodesicCurvature_of_normal_eq_smul h (c := -1) (fun s => by rw [hn, neg_one_smul]) s,
    neg_neg]

/-- The total geodesic curvature of the boundary of the closed unit disk, co-oriented into the
disk, is `2 π`: the boundary term of the Gauss-Bonnet formula for the flat disk. -/
theorem integral_geodesicCurvature_disk_boundary
    (C : CoorientedCurve {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1})
    (hC : ∀ s, C s = !₂[Real.cos s, Real.sin s, 0]) (hn : ∀ s, C.normal s = -C s) :
    ∫ s in (0 : ℝ)..C.length, C.geodesicCurvature s = 2 * Real.pi := by
  have hnorm : ∀ s, ‖C s‖ = 1 := fun s => by
    rw [hC]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hl : C.length = 2 * Real.pi := by
    rw [C.length_eq_of_eq_circle (r := 1) (h := 0) one_pos
      (funext fun s => by rw [hC, circle, div_one, one_mul, one_mul]), mul_one]
  have hk : ∀ s, C.geodesicCurvature s = 1 := fun s => by
    rw [C.geodesicCurvature_of_normal_eq_smul hnorm (c := -1)
      (fun s => by rw [hn, neg_one_smul]) s, neg_neg]
  simp_rw [hk]
  rw [intervalIntegral.integral_const, hl]
  simp

/-! ### Circles in the plane -/

/-- The unit circle `t ↦ (cos t, sin t)` of the plane, with the outward normal `N(z) = z`, is a
co-oriented closed curve of length `2 π`, and its geodesic curvature is `-1` at every point: it
turns away from its normal. -/
theorem exists_coorientedCurve_unitCircle :
    ∃ C : CoorientedCurve plane, C.length = 2 * Real.pi ∧
      (∀ s, C s = !₂[Real.cos s, Real.sin s, 0]) ∧ (∀ s, C.normal s = C s) ∧
        ∀ s, C.geodesicCurvature s = -1 := by
  obtain ⟨C, hl, hC, hn⟩ := exists_coorientedCurve_plane_circle one_pos
  have hn' : ∀ s, C.normal s = C s := fun s => by
    rw [hn, hC, radialNormal, circle, one_mul, one_mul]
  have hnorm : ∀ s, ‖C s‖ = 1 := fun s => by
    rw [hC, norm_circle]
    norm_num
  refine ⟨C, by rw [hl, mul_one], fun s => ?_, hn', fun s => ?_⟩
  · rw [hC, circle, div_one, one_mul, one_mul]
  · exact C.geodesicCurvature_of_normal_eq_smul hnorm (fun s => by rw [hn', one_smul]) s

/-- A co-oriented closed curve that runs through the unit circle as `s ↦ (cos s, sin s)` has
length `2 π`: it goes around the circle once. -/
theorem length_unitCircle (C : CoorientedCurve plane)
    (hC : ∀ s, C s = !₂[Real.cos s, Real.sin s, 0]) : C.length = 2 * Real.pi := by
  rw [C.length_eq_of_eq_circle (r := 1) (h := 0) one_pos
    (funext fun s => by rw [hC, circle, div_one, one_mul, one_mul]), mul_one]

/-- The unit circle of the plane with the outward normal has geodesic curvature `-1`, whatever
its parametrization by arc length: it turns away from its normal. -/
theorem geodesicCurvature_unitCircle_outward (C : CoorientedCurve plane) (h : ∀ s, ‖C s‖ = 1)
    (hn : ∀ s, C.normal s = C s) (s : ℝ) : C.geodesicCurvature s = -1 :=
  C.geodesicCurvature_of_normal_eq_smul h (fun s => by rw [hn, one_smul]) s

/-- The unit circle of the plane with the inward normal has geodesic curvature `1`. -/
theorem geodesicCurvature_unitCircle_inward (C : CoorientedCurve plane) (h : ∀ s, ‖C s‖ = 1)
    (hn : ∀ s, C.normal s = -C s) (s : ℝ) : C.geodesicCurvature s = 1 := by
  rw [C.geodesicCurvature_of_normal_eq_smul h (c := -1) (fun s => by rw [hn, neg_one_smul]) s,
    neg_neg]

/-- A circle of radius `r` in the plane, with the outward normal, is a co-oriented closed curve
of length `2 π r`, and its geodesic curvature is `-1 / r` at every point. -/
theorem exists_coorientedCurve_plane_circle {r : ℝ} (hr : 0 < r) :
    ∃ C : CoorientedCurve plane, C.length = 2 * Real.pi * r ∧
      (∀ s, C s = !₂[r * Real.cos (s / r), r * Real.sin (s / r), 0]) ∧
        (∀ s, C.normal s = (1 / r) • C s) ∧ ∀ s, C.geodesicCurvature s = -1 / r := by
  obtain ⟨C, hl, hC, hn⟩ := EuclideanSurface.exists_coorientedCurve_plane_circle hr
  have hn' : ∀ s, C.normal s = (1 / r) • C s := fun s => by
    rw [hn, hC, radialNormal, circle]
    ext i
    fin_cases i <;> simp [hr.ne']
  have hnorm : ∀ s, ‖C s‖ = r := fun s => by
    rw [hC, norm_circle]
    simp [Real.sqrt_sq hr.le]
  refine ⟨C, hl, fun s => by rw [hC, circle], hn', fun s => ?_⟩
  rw [C.geodesicCurvature_of_normal_eq_smul hnorm hn' s]
  ring

/-- A circle of radius `r` around the origin of the plane, with the outward normal, has geodesic
curvature `-1 / r`. -/
theorem geodesicCurvature_plane_circle {r : ℝ} (C : CoorientedCurve plane) (h : ∀ s, ‖C s‖ = r)
    (hn : ∀ s, C.normal s = (1 / r) • C s) (s : ℝ) : C.geodesicCurvature s = -1 / r := by
  rw [C.geodesicCurvature_of_normal_eq_smul h hn s]
  ring

/-- For a curve in the plane, co-oriented by the quarter turn of its velocity to the left, the
geodesic curvature is the signed curvature `x' y'' - y' x''` of a plane curve. -/
theorem geodesicCurvature_plane_eq_signedCurvature (C : CoorientedCurve plane)
    (hn : ∀ s, C.normal s = !₂[-(deriv C s) 1, (deriv C s) 0, 0]) (s : ℝ) :
    C.geodesicCurvature s =
      (deriv C s) 0 * (deriv (deriv C) s) 1 - (deriv C s) 1 * (deriv (deriv C) s) 0 :=
  geodesicCurvature_plane C hn s

/-! ### Circles on the unit sphere -/

/-- The circle of radius `r` at height `h` on the unit sphere, with the unit normal field that is
tangent to the sphere and points to the north pole, is a co-oriented closed curve of length
`2 π r`, and its geodesic curvature is `h / r` at every point. -/
theorem exists_coorientedCurve_sphere_circle {r h : ℝ} (hr : 0 < r) (hrh : r ^ 2 + h ^ 2 = 1) :
    ∃ C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      C.length = 2 * Real.pi * r ∧
        (∀ s, C s = !₂[r * Real.cos (s / r), r * Real.sin (s / r), h]) ∧
          (∀ s, C.normal s = !₂[-h * Real.cos (s / r), -h * Real.sin (s / r), r]) ∧
            ∀ s, C.geodesicCurvature s = h / r := by
  obtain ⟨C, hl, hC, hn⟩ := EuclideanSurface.exists_coorientedCurve_sphere_circle hr hrh
  exact ⟨C, hl, fun s => by rw [hC, circle], fun s => by rw [hn, northNormal],
    EuclideanSurface.geodesicCurvature_sphere_circle hr.ne' hrh C hC hn⟩

/-- The equator of the unit sphere, run as `s ↦ (cos s, sin s, 0)` and co-oriented by the normal
field that points to the north pole, is a co-oriented closed curve of length `2 π` whose geodesic
curvature vanishes at every point, and so does its covariant derivative `∇_T T`: a great circle
is a geodesic. -/
theorem exists_coorientedCurve_greatCircle :
    ∃ C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      C.length = 2 * Real.pi ∧ (∀ s, C s = !₂[Real.cos s, Real.sin s, 0]) ∧
        (∀ s, C.normal s = !₂[0, 0, 1]) ∧
          (∀ s, C.geodesicCurvature s = 0) ∧ ∀ s, C.acceleration s = 0 := by
  obtain ⟨C, hl, hC, hn⟩ := EuclideanSurface.exists_coorientedCurve_sphere_circle
    (r := 1) (h := 0) one_pos (by norm_num)
  have hC' : ∀ s, C s = !₂[Real.cos s, Real.sin s, 0] := fun s => by
    rw [hC, circle, div_one, one_mul, one_mul]
  refine ⟨C, by rw [hl, mul_one], hC', fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [hn, northNormal]
    simp
  · exact geodesicCurvature_sphere_greatCircle C hC s
  · exact acceleration_sphere_greatCircle C hC s

/-- A co-oriented closed curve that runs through the circle of radius `r` at height `h` on the
unit sphere at unit speed has length `2 π r`. -/
theorem length_sphere_circle {r h : ℝ} (hr : 0 < r)
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : ∀ s, C s = !₂[r * Real.cos (s / r), r * Real.sin (s / r), h]) :
    C.length = 2 * Real.pi * r :=
  C.length_eq_of_eq_circle hr (funext fun s => by rw [hC, circle])

/-- The circle of radius `r` at height `h` on the unit sphere has geodesic curvature `h / r` for
the normal field that points to the north pole, while its curvature as a curve in space is
`1 / r`. -/
theorem geodesicCurvature_sphere_circle {r h : ℝ} (hr : r ≠ 0) (hrh : r ^ 2 + h ^ 2 = 1)
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : ∀ s, C s = !₂[r * Real.cos (s / r), r * Real.sin (s / r), h])
    (hn : ∀ s, C.normal s = !₂[-h * Real.cos (s / r), -h * Real.sin (s / r), r]) (s : ℝ) :
    C.geodesicCurvature s = h / r :=
  EuclideanSurface.geodesicCurvature_sphere_circle hr hrh C (funext hC) (funext hn) s

/-- On the unit sphere the covariant derivative `∇_T T` of the circle of radius `r` at height `h`
is `h / r` times the unit normal that points to the north pole: only the part of the
acceleration that is tangent to the sphere counts. -/
theorem acceleration_sphere_circle {r h : ℝ} (hr : r ≠ 0) (hrh : r ^ 2 + h ^ 2 = 1)
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : ∀ s, C s = !₂[r * Real.cos (s / r), r * Real.sin (s / r), h]) (s : ℝ) :
    C.acceleration s =
      (h / r) • (!₂[-h * Real.cos (s / r), -h * Real.sin (s / r), r] :
        EuclideanSpace ℝ (Fin 3)) :=
  EuclideanSurface.acceleration_sphere_circle hr hrh C (funext hC) s

/-- A great circle of the unit sphere is a geodesic: its covariant derivative `∇_T T` vanishes,
although its acceleration in space does not. -/
theorem acceleration_greatCircle
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : ∀ s, C s = !₂[Real.cos s, Real.sin s, 0]) (s : ℝ) : C.acceleration s = 0 :=
  acceleration_sphere_greatCircle C
    (funext fun s => by rw [hC, circle, div_one, one_mul, one_mul]) s

/-- The geodesic curvature of a great circle of the unit sphere vanishes, for both
co-orientations. -/
theorem geodesicCurvature_greatCircle
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : ∀ s, C s = !₂[Real.cos s, Real.sin s, 0]) (s : ℝ) : C.geodesicCurvature s = 0 :=
  geodesicCurvature_sphere_greatCircle C
    (funext fun s => by rw [hC, circle, div_one, one_mul, one_mul]) s

/-! ### General properties -/

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The geodesic curvature is the component along the normal field of the acceleration of the
curve in Euclidean space. -/
theorem geodesicCurvature_eq_inner_deriv_deriv (C : CoorientedCurve S) (s : ℝ) :
    C.geodesicCurvature s = ⟪deriv (deriv C) s, C.normal s⟫_ℝ :=
  C.geodesicCurvature_eq_inner s

/-- The opposite co-orientation changes the sign of the geodesic curvature. -/
theorem geodesicCurvature_neg_normal (C C' : CoorientedCurve S) (h : ∀ s, C' s = C s)
    (hn : ∀ s, C'.normal s = -C.normal s) (s : ℝ) :
    C'.geodesicCurvature s = -C.geodesicCurvature s :=
  CoorientedCurve.geodesicCurvature_eq_neg (funext h) hn s

/-- The geodesic curvature is a function on the curve: two parameters of one point give one
value. -/
theorem geodesicCurvature_eq_of_apply_eq (C : CoorientedCurve S) {s s' : ℝ} (h : C s = C s') :
    C.geodesicCurvature s = C.geodesicCurvature s' :=
  C.geodesicCurvature_eq_of_apply_eq h

/-- The geodesic curvature does not depend on the starting point of the arc-length
parametrization: a shift of the parameter shifts the geodesic curvature. -/
theorem geodesicCurvature_shift (C C' : CoorientedCurve S) (a : ℝ) (h : ∀ s, C' s = C (s + a))
    (hn : ∀ s, C'.normal s = C.normal (s + a)) (s : ℝ) :
    C'.geodesicCurvature s = C.geodesicCurvature (s + a) :=
  CoorientedCurve.geodesicCurvature_of_eq_comp_add h hn s

/-- The geodesic curvature does not depend on the direction of the arc-length parametrization:
with the same normal field, the curve run through backwards has the same geodesic curvature at
each of its points. -/
theorem geodesicCurvature_reverse (C C' : CoorientedCurve S) (h : ∀ s, C' s = C (-s))
    (hn : ∀ s, C'.normal s = C.normal (-s)) (s : ℝ) :
    C'.geodesicCurvature s = C.geodesicCurvature (-s) :=
  CoorientedCurve.geodesicCurvature_of_eq_comp_neg h hn s

/-- The geodesic curvature is continuous along the curve. -/
theorem continuous_geodesicCurvature (C : CoorientedCurve S) : Continuous C.geodesicCurvature :=
  C.continuous_geodesicCurvature

/-- The covariant derivative `∇_T T` is the geodesic curvature times the normal field: it has
no component along the curve, since the tangent spaces of the surface are planes. -/
theorem acceleration_eq_geodesicCurvature_smul_normal (C : CoorientedCurve S) (s : ℝ) :
    C.acceleration s = C.geodesicCurvature s • C.normal s :=
  C.acceleration_eq_smul_normal s

/-- A co-orientation is an orientation of the normal line bundle of the curve in the surface:
two co-orientations of one curve are equal or opposite. -/
theorem normal_eq_or_eq_neg (C C' : CoorientedCurve S) (h : ∀ s, C' s = C s) :
    (∀ s, C'.normal s = C.normal s) ∨ ∀ s, C'.normal s = -C.normal s :=
  CoorientedCurve.normal_eq_or_eq_neg (funext h)

/-- Both co-orientations occur: the opposite normal field co-orients the same curve. -/
theorem exists_normal_eq_neg (C : CoorientedCurve S) :
    ∃ C' : CoorientedCurve S, (∀ s, C' s = C s) ∧ ∀ s, C'.normal s = -C.normal s := by
  obtain ⟨C', h, hn⟩ := C.exists_normal_eq_neg
  exact ⟨C', fun s => congrFun h s, hn⟩

/-- The geodesic curvature is determined by the curve up to sign. -/
theorem geodesicCurvature_eq_or_eq_neg (C C' : CoorientedCurve S) (h : ∀ s, C' s = C s) :
    (∀ s, C'.geodesicCurvature s = C.geodesicCurvature s) ∨
      ∀ s, C'.geodesicCurvature s = -C.geodesicCurvature s := by
  rcases CoorientedCurve.normal_eq_or_eq_neg (funext h) with hn | hn
  · left
    intro s
    rw [C'.geodesicCurvature_eq_inner, C.geodesicCurvature_eq_inner, hn, funext h]
  · right
    exact CoorientedCurve.geodesicCurvature_eq_neg (funext h) hn

/-- The surface at the points of a co-oriented curve has tangent planes. -/
theorem finrank_tangentSpace_apply (C : CoorientedCurve S) (s : ℝ) :
    Module.finrank ℝ (tangentSpace S (C s)) = 2 :=
  C.finrank_tangentSpace s

/-- The surface of a co-oriented curve has a tangent plane at each of its points, on the curve
and away from it: it is a surface everywhere. -/
theorem finrank_tangentSpace_of_mem (C : CoorientedCurve S) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ S) : Module.finrank ℝ (tangentSpace S p) = 2 :=
  C.isEmbeddedSurface.finrank_tangentSpace hp

/-- The curve is parametrized by arc length: one period of the parametrization has the length of
the curve. -/
theorem integral_norm_deriv_eq_length (C : CoorientedCurve S) :
    ∫ s in (0 : ℝ)..C.length, ‖deriv C s‖ = C.length :=
  C.integral_norm_deriv

/-- A closed curve is a compact subset. -/
theorem isCompact_range (C : CoorientedCurve S) : IsCompact (Set.range C) :=
  C.isCompact_range

/-! ### What is not a co-oriented closed curve -/

/-- The whole space is not a surface and carries no co-oriented curve: there a unit field
perpendicular to a curve could turn around it. -/
theorem isEmpty_coorientedCurve_univ :
    IsEmpty (CoorientedCurve (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨fun C => EuclideanSurface.not_isEmbeddedSurface_univ C.isEmbeddedSurface⟩

/-- A single point contains no curve. -/
theorem isEmpty_coorientedCurve_singleton (p : EuclideanSpace ℝ (Fin 3)) :
    IsEmpty (CoorientedCurve {p}) :=
  ⟨fun C => EuclideanSurface.not_isEmbeddedSurface_singleton p C.isEmbeddedSurface⟩

/-- A straight line is not a closed curve. -/
theorem not_exists_coorientedCurve_line :
    ¬ ∃ C : CoorientedCurve plane, ∀ s, C s = !₂[s, 0, 0] := by
  rintro ⟨C, hC⟩
  have h := C.periodic 0
  rw [zero_add, hC, hC] at h
  have h0 : C.length = 0 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  exact C.length_pos.ne' h0

/-- The tangent field of a curve is not a co-orientation: the field has to be perpendicular to
the curve. -/
theorem not_exists_normal_eq_deriv : ¬ ∃ C : CoorientedCurve S, ∀ s, C.normal s = deriv C s := by
  rintro ⟨C, hC⟩
  have h := C.inner_deriv_normal 0
  rw [hC, real_inner_self_eq_norm_sq, C.norm_deriv] at h
  norm_num at h

/-- A unit field perpendicular to the surface is not a co-orientation: no curve in the plane
`z = 0` is co-oriented by the vertical unit vector. -/
theorem not_exists_normal_eq_vertical :
    ¬ ∃ C : CoorientedCurve plane, ∀ s, C.normal s = !₂[0, 0, 1] := by
  rintro ⟨C, hC⟩
  have h := (EuclideanSurface.mem_tangentSpace_plane_iff (C.mem 0)).1 (C.normal_mem 0)
  rw [hC] at h
  simp at h

end GeodesicCurvatureSanity

end EuclideanSurface
