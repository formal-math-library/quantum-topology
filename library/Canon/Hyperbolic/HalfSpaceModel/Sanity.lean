/-
Tests for the upper half-space model of hyperbolic space in every dimension.
-/
import Canon.Hyperbolic.HalfSpaceModel
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.HalfSpaceModelDist
import Canon.Lemmas.Hyperbolic.HalfSpaceSheet
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Published3.Riemannian.ConformalChange.Sanity
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Tests for the upper half-space model `Uⁿ⁺¹`

Throughout, `eₙ` is the unit vector of the last coordinate of `ℝⁿ⁺¹`.

* Values: at a point of height one, such as the base point `(0, 0, 1)` of `U³`, the metric is the
  Euclidean inner product; at a point of height `h` a vector of Euclidean length `l` has
  hyperbolic length `l / h`, so that at height two the unit vectors have squared length `1/4`
  and the metric is not the Euclidean one.
* Properties: the metric is symmetric and positive definite at every point, and it is a smooth
  field of bilinear forms on an open subset of `ℝⁿ⁺¹`, whose inclusion is the chart of the model.
* Curvature: the sectional curvature is `-1` at every point and on every plane.
* Isometries: the metric is invariant under the translations parallel to the boundary
  hyperplane, under the dilations `x ↦ c x`, and under the inversion in the unit sphere about
  the origin.
* Hyperbolic lines: the vertical line `t ↦ a + eᵗ eₙ` and the half circle
  `t ↦ tanh t · u + (1 / cosh t) · eₙ`, with `u` a unit vector of the boundary hyperplane, are
  curves of speed one.
* The Poincaré ball: the inversion in the sphere of radius `√2` about `-eₙ` maps the open unit
  ball onto the upper half-space, and pulls the metric back to `4 (dx₀² + ⋯ + dxₙ²) / (1 - |x|²)²`.
* The hyperboloid: the map `x ↦ (x₀, …, xₙ₋₁, (|x|² - 1) / 2, (|x|² + 1) / 2) / xₙ` sends the upper
  half-space onto the upper sheet of the hyperboloid in `ℝⁿ⁺²`, and pulls the Lorentz form, whose
  restriction is the metric of the sheet, back to the metric of the upper half-space.
* The distance: the closed formula `2 arsinh (|x - y| / (2 √(xₙ yₙ)))` for the hyperbolic distance
  has the metric as its infinitesimal form.
* Dimension 3: the metric of `U³` is the metric `UpperHalfSpace.riemannianMetric` on triples of
  reals, and the distance of `Hyperbolic.UpperHalfSpace`, a set of pairs in `ℂ × ℝ`, has this
  metric as its infinitesimal form.
* Dimension 2: the distance of Mathlib's upper half-plane has the metric of `U²` as its
  infinitesimal form.
-/

noncomputable section

namespace Hyperbolic

namespace HalfSpaceModel

open EuclideanGeometry Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-! ### Values and first properties -/

/-- The height of a point of the upper half-space is positive. -/
theorem height_pos (x : HalfSpaceModel n) : 0 < x.height :=
  x.2

/-- The origin of `ℝⁿ⁺¹` lies on the boundary hyperplane, so it is no point of the upper
half-space. -/
theorem coe_ne_zero (x : HalfSpaceModel n) : x.1 ≠ 0 :=
  fun h => (height_pos x).ne' (by simp [height, h])

/-- The metric of the upper half-space at `x` is the Euclidean inner product divided by the
square of the height of `x`. -/
theorem metric_apply (x : HalfSpaceModel n) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    metric x u v = inner ℝ u v / x.height ^ 2 := by
  rw [div_eq_inv_mul]
  rfl

/-- The hyperbolic length of a tangent vector at `x` is its Euclidean length divided by the last
coordinate of `x`: the Euclidean size of a hyperbolic object is proportional to its Euclidean
distance from the boundary hyperplane. -/
theorem metric_self (x : HalfSpaceModel n) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    metric x u u = (‖u‖ / x.1 (Fin.last n)) ^ 2 := by
  rw [metric_apply, real_inner_self_eq_norm_sq, div_pow]
  rfl

/-- At the points whose last coordinate is one the hyperbolic metric is the Euclidean inner
product. -/
theorem metric_of_last_eq_one (x : HalfSpaceModel n) (hx : x.1 (Fin.last n) = 1) :
    metric x = innerSL ℝ := by
  ext u v
  have h : x.height = 1 := hx
  rw [metric_apply, h, innerSL_apply_apply]
  simp

/-- At the base point `(0, 0, 1)` of `U³` the hyperbolic metric is the Euclidean inner
product. -/
theorem metric_basePoint (x : HalfSpaceModel 2) (hx : x.1 = !₂[0, 0, 1]) :
    metric x = innerSL ℝ :=
  metric_of_last_eq_one x (by rw [hx]; rfl)

/-- The hyperbolic metric is symmetric. -/
theorem metric_comm (x : HalfSpaceModel n) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    metric x u v = metric x v u := by
  rw [metric_apply, metric_apply, real_inner_comm]

/-- The hyperbolic metric is positive definite. -/
theorem metric_self_pos (x : HalfSpaceModel n) {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ≠ 0) : 0 < metric x u u := by
  rw [metric_self]
  have : 0 < x.1 (Fin.last n) := x.2
  have := norm_pos_iff.mpr hu
  positivity

/-- Only the zero vector has hyperbolic length zero. -/
theorem metric_self_eq_zero_iff (x : HalfSpaceModel n) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    metric x u u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hu
  exact (metric_self_pos x hu).ne' h

/-- At the points whose last coordinate is two the Euclidean unit vectors have squared hyperbolic
length `1/4`. -/
theorem metric_self_of_last_eq_two (x : HalfSpaceModel n) (hx : x.1 (Fin.last n) = 2)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (hu : ‖u‖ = 1) : metric x u u = 1 / 4 := by
  rw [metric_self, hx, hu]
  norm_num

/-- The hyperbolic metric is not the Euclidean metric of the upper half-space: the two differ at
the points whose last coordinate is two. -/
theorem metric_ne_innerSL_of_last_eq_two (x : HalfSpaceModel n) (hx : x.1 (Fin.last n) = 2) :
    metric x ≠ innerSL ℝ := by
  intro h
  have h1 := metric_self_of_last_eq_two x hx (EuclideanSpace.single (Fin.last n) 1) (by simp)
  rw [h, innerSL_apply_apply, real_inner_self_eq_norm_sq] at h1
  norm_num at h1

/-- The upper half-space has points at every positive height, such as the points `h eₙ`. -/
theorem exists_height_eq (h : ℝ) (hh : 0 < h) : ∃ x : HalfSpaceModel n, x.height = h :=
  ⟨⟨h • EuclideanSpace.single (Fin.last n) (1 : ℝ), by simpa using hh⟩, by simp [height]⟩

/-- At every positive height `h` the upper half-space has a point, such as `h eₙ`, and the
hyperbolic metric at a point of height `h` is the Euclidean inner product divided by `h²`. -/
theorem exists_metric_eq (h : ℝ) (hh : 0 < h) :
    ∃ x : HalfSpaceModel n, x.height = h ∧ metric x = (h ^ 2)⁻¹ • innerSL ℝ := by
  obtain ⟨x, hx⟩ := exists_height_eq (n := n) h hh
  exact ⟨x, hx, by rw [← hx]; rfl⟩

/-- The upper half-space is an open subset of `ℝⁿ⁺¹`. -/
theorem isOpen_setOf_last_pos :
    IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous

/-- The hyperbolic metric is a smooth field of bilinear forms: its value on two fixed vectors is
the restriction of a function that is smooth on the open subset of `ℝⁿ⁺¹` of the points whose
last coordinate is positive. -/
theorem exists_contDiffOn_metric_apply (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ ∞ F {x | 0 < x (Fin.last n)} ∧ ∀ x : HalfSpaceModel n, metric x u v = F x.1 := by
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x => x (Fin.last n) with hf
  have h1 : ContDiff ℝ ∞ f := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff
  exact ⟨fun x => inner ℝ u v / f x ^ 2,
    contDiffOn_const.div (h1.pow 2).contDiffOn fun x hx => (pow_pos hx 2).ne',
    fun x => metric_apply x u v⟩

/-- The charts of the upper half-space model are its inclusion in `ℝⁿ⁺¹`, so its smooth structure is
that of an open subset of `ℝⁿ⁺¹`. -/
theorem chartAt_apply (x y : (upperHalfSpaceModel n).carrier) :
    chartAt (EuclideanSpace ℝ (Fin (n + 1))) x y = Subtype.val y :=
  rfl

/-! ### Curvature -/

/-- The upper half-space model has the sectional curvature `-1` at every point and on every plane.
The curvature is that of a metric in coordinates: a field `g` of bilinear forms on `ℝⁿ⁺¹` that
restricts to `metric` on the upper half-space. -/
theorem sectionalCurvature_eq_neg_one
    {g : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ}
    (hg : ∀ x : HalfSpaceModel n, g x.1 = metric x) (x : HalfSpaceModel n)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (huv : LinearIndependent ℝ ![u, v]) :
    Riemannian.sectionalCurvature g x.1 u v = -1 := by
  have he : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by simp
  have hi : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      inner ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ)) y = y (Fin.last n) := fun y => by
    simp [EuclideanSpace.inner_single_left]
  refine (Riemannian.LocalModels.sectionalCurvature_congr ?_ u v).trans
    (Published3.Riemannian.sectionalCurvature_halfSpace he ((hi x.1).symm ▸ x.2) huv)
  filter_upwards [isOpen_setOf_last_pos.mem_nhds x.2] with y hy
  obtain ⟨z, rfl⟩ : ∃ z : HalfSpaceModel n, z.1 = y := ⟨⟨y, hy⟩, rfl⟩
  have hz : 0 < z.height := z.2
  rw [hg]
  ext a b
  rw [metric_apply, Published3.Riemannian.conformalMetric_apply, hi, mul_neg, Real.exp_neg, two_mul,
    Real.exp_add]
  change _ = (Real.exp (Real.log z.height) * Real.exp (Real.log z.height))⁻¹ * inner ℝ a b
  rw [Real.exp_log hz, ← sq, ← div_eq_inv_mul]

/-! ### Isometries -/

/-- The translate of a point of the upper half-space by a vector parallel to the boundary
hyperplane is a point of the upper half-space. -/
theorem exists_eq_add (a : EuclideanSpace ℝ (Fin (n + 1))) (ha : a (Fin.last n) = 0)
    (x : HalfSpaceModel n) : ∃ y : HalfSpaceModel n, y.1 = x.1 + a :=
  ⟨⟨x.1 + a, by simpa [ha] using x.2⟩, rfl⟩

/-- The hyperbolic metric is invariant under the translations parallel to the boundary
hyperplane: it is the same bilinear form at `x` and at `x + a`. -/
theorem metric_of_eq_add (a : EuclideanSpace ℝ (Fin (n + 1))) (ha : a (Fin.last n) = 0)
    (x y : HalfSpaceModel n) (hy : y.1 = x.1 + a) : metric y = metric x := by
  ext u v
  have h : y.height = x.height := by simp [height, hy, ha]
  rw [metric_apply, metric_apply, h]

/-- The image of a point of the upper half-space under the dilation of ratio `c > 0` about the
origin is a point of the upper half-space. -/
theorem exists_eq_smul (c : ℝ) (hc : 0 < c) (x : HalfSpaceModel n) :
    ∃ y : HalfSpaceModel n, y.1 = c • x.1 :=
  ⟨⟨c • x.1, by simpa using mul_pos hc x.2⟩, rfl⟩

/-- The hyperbolic metric is invariant under the dilations about the origin: the dilation of
ratio `c` has derivative `c` and multiplies the height by `c`. -/
theorem metric_of_eq_smul (c : ℝ) (x y : HalfSpaceModel n) (hy : y.1 = c • x.1)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) : metric y (c • u) (c • v) = metric x u v := by
  have h1 : y.height = c * x.height := by simp [height, hy]
  have h2 := height_pos x
  have h3 := height_pos y
  have hc : c ≠ 0 := fun h => by simp [h1, h] at h3
  rw [metric_apply, metric_apply, inner_smul_left, inner_smul_right, h1]
  simp only [conj_trivial]
  field_simp

/-- The inversion in the unit sphere about the origin multiplies the last coordinate by a
positive number. -/
theorem inversion_apply_last (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 x (Fin.last n) =
      x (Fin.last n) / ‖x‖ ^ 2 := by
  simp [inversion, div_eq_inv_mul]

/-- The image of a point of the upper half-space under the inversion in the unit sphere about
the origin is a point of the upper half-space. -/
theorem exists_eq_inversion (x : HalfSpaceModel n) :
    ∃ y : HalfSpaceModel n, y.1 = inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 x.1 := by
  refine ⟨⟨inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 x.1, ?_⟩, rfl⟩
  rw [inversion_apply_last]
  have h0 : x.1 ≠ 0 := fun h => by simpa [h] using x.2
  have := x.2
  have := norm_pos_iff.mpr h0
  positivity

/-- The hyperbolic metric is invariant under the inversion in the unit sphere about the origin:
the derivative of the inversion at a point of the upper half-space carries the metric at that
point to the metric at its image. -/
theorem metric_of_eq_inversion (x y : HalfSpaceModel n)
    (hy : y.1 = inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 x.1)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    metric y (fderiv ℝ (inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x.1 u)
        (fderiv ℝ (inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x.1 v) =
      metric x u v := by
  have h0 : x.1 ≠ 0 := fun h => by simpa [h] using x.2
  have hn := norm_pos_iff.mpr h0
  have hx := height_pos x
  rw [(hasFDerivAt_inversion (R := 1) h0).fderiv, metric_apply, metric_apply]
  have h1 : y.height = x.height / ‖x.1‖ ^ 2 := by
    rw [height, hy]
    exact inversion_apply_last x.1
  rw [h1]
  simp only [smul_apply, inner_smul_left, inner_smul_right, conj_trivial,
    dist_zero_right]
  rw [show ((ℝ ∙ (x.1 - 0))ᗮ.reflection : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) u =
      (ℝ ∙ (x.1 - 0))ᗮ.reflection u from rfl,
    show ((ℝ ∙ (x.1 - 0))ᗮ.reflection : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) v =
      (ℝ ∙ (x.1 - 0))ᗮ.reflection v from rfl, LinearIsometryEquiv.inner_map_map]
  field_simp

/-! ### Hyperbolic lines -/

/-- The points `a + eᵗ eₙ` of the vertical line over a point `a` of the boundary hyperplane are
points of the upper half-space. -/
theorem exists_eq_add_exp_smul (a : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ)
    (ha : a (Fin.last n) = 0) :
    ∃ x : HalfSpaceModel n, x.1 = a + Real.exp t • EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
  ⟨⟨a + Real.exp t • EuclideanSpace.single (Fin.last n) (1 : ℝ), by
    simpa [ha] using Real.exp_pos t⟩, rfl⟩

/-- The vertical lines are curves of hyperbolic speed one, when the height is the exponential of
the time: the hyperbolic length of the segment of a vertical line between the heights `h₁` and
`h₂` is `|log h₂ - log h₁|`. -/
theorem metric_deriv_add_exp_smul (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : a (Fin.last n) = 0) (t : ℝ) (x : HalfSpaceModel n)
    (hx : x.1 = a + Real.exp t • EuclideanSpace.single (Fin.last n) (1 : ℝ)) :
    metric x
        (deriv (fun s : ℝ => a + Real.exp s • EuclideanSpace.single (Fin.last n) (1 : ℝ)) t)
        (deriv (fun s : ℝ => a + Real.exp s • EuclideanSpace.single (Fin.last n) (1 : ℝ)) t) =
      1 := by
  have hd : HasDerivAt
      (fun s : ℝ => a + Real.exp s • EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (Real.exp t • EuclideanSpace.single (Fin.last n) (1 : ℝ)) t :=
    ((Real.hasDerivAt_exp t).smul_const _).const_add a
  have h1 : x.1 (Fin.last n) = Real.exp t := by simp [hx, ha]
  rw [hd.deriv, metric_self, h1, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), div_self (Real.exp_pos t).ne', one_pow]

/-- The points `tanh t · u + (1 / cosh t) · eₙ`, for `u` in the boundary hyperplane, are points
of the upper half-space. -/
theorem exists_eq_tanh_smul_add (u : EuclideanSpace ℝ (Fin (n + 1))) (hu : u (Fin.last n) = 0)
    (t : ℝ) :
    ∃ x : HalfSpaceModel n,
      x.1 = Real.tanh t • u + (Real.cosh t)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
  ⟨⟨Real.tanh t • u + (Real.cosh t)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ), by
    simpa [hu] using Real.cosh_pos t⟩, rfl⟩

/-- For a unit vector `u` of the boundary hyperplane, the curve
`t ↦ tanh t · u + (1 / cosh t) · eₙ` runs on the circle of radius one about the origin in the
plane of `u` and `eₙ`, which meets the boundary hyperplane at right angles, and it is a curve of
hyperbolic speed one. -/
theorem metric_deriv_tanh_smul_add (u : EuclideanSpace ℝ (Fin (n + 1)))
    (hu : u (Fin.last n) = 0) (hu1 : ‖u‖ = 1) (t : ℝ) (x : HalfSpaceModel n)
    (hx : x.1 = Real.tanh t • u + (Real.cosh t)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ)) :
    ‖x.1‖ = 1 ∧
      metric x
        (deriv (fun s : ℝ => Real.tanh s • u +
          (Real.cosh s)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ)) t)
        (deriv (fun s : ℝ => Real.tanh s • u +
          (Real.cosh s)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ)) t) = 1 := by
  have hc := Real.cosh_pos t
  have hcs := Real.cosh_sq t
  have h0 : inner ℝ u (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_right, hu]
  have hne : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by simp
  have h1 : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc.ne'
    have e : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
        1 / Real.cosh t ^ 2 := by
      congr 1
      linarith
    rw [e] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact Real.tanh_eq_sinh_div_cosh s
  have h2 : HasDerivAt (fun s => (Real.cosh s)⁻¹) (-Real.sinh t / Real.cosh t ^ 2) t :=
    (Real.hasDerivAt_cosh t).inv hc.ne'
  have hd : HasDerivAt
      (fun s : ℝ => Real.tanh s • u +
        (Real.cosh s)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ))
      ((1 / Real.cosh t ^ 2) • u +
        (-Real.sinh t / Real.cosh t ^ 2) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) t :=
    (h1.smul_const u).add (h2.smul_const _)
  have h3 : x.1 (Fin.last n) = (Real.cosh t)⁻¹ := by simp [hx, hu]
  constructor
  · have h : ‖x.1‖ ^ 2 = 1 := by
      rw [hx, norm_add_sq_real, norm_smul, norm_smul, hu1, hne, inner_smul_left,
        inner_smul_right, h0, Real.tanh_eq_sinh_div_cosh]
      simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero, conj_trivial]
      field_simp
      linarith
    nlinarith [norm_nonneg x.1]
  · rw [hd.deriv, metric_self, h3, div_pow, norm_add_sq_real, norm_smul, norm_smul, hu1, hne,
      inner_smul_left, inner_smul_right, h0]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
    field_simp
    linarith

/-! ### The Poincaré ball -/

/-- The inversion in the sphere of radius `√2` about `-eₙ` sends a point `x` to a point whose
last coordinate is `(1 - |x|²) / |x + eₙ|²`. -/
theorem inversion_neg_single_apply_last (x : EuclideanSpace ℝ (Fin (n + 1)))
    (hx : x ≠ -EuclideanSpace.single (Fin.last n) (1 : ℝ)) :
    inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2) x (Fin.last n) =
      (1 - ‖x‖ ^ 2) / ‖x + EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ ^ 2 := by
  have h0 : ‖x + EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact hx (eq_neg_of_add_eq_zero_left h)
  have h1 : ‖x + EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * x (Fin.last n) + 1 := by
    rw [norm_add_sq_real, EuclideanSpace.inner_single_right, PiLp.norm_single]
    simp
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [inversion, dist_eq_norm, sub_neg_eq_add, vsub_eq_sub, vadd_eq_add, div_pow, h2]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    PiLp.single_apply, if_true]
  field_simp
  linarith

/-- The inversion in the sphere of radius `√2` about `-eₙ` maps the open unit ball onto the
upper half-space, bijectively. -/
theorem bijOn_inversion_ball :
    Set.BijOn (inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hne1 : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by simp
  have key : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      x ≠ -EuclideanSpace.single (Fin.last n) (1 : ℝ) →
      (0 < inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2) x (Fin.last n) ↔
        ‖x‖ < 1) := by
    intro x hx
    rw [inversion_neg_single_apply_last x hx]
    have h0 : 0 < ‖x + EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ := norm_pos_iff.mpr fun h =>
      hx (eq_neg_of_add_eq_zero_left h)
    rw [div_pos_iff_of_pos_right (by positivity)]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  refine ⟨fun x hx => ?_, fun x _ y _ h => inversion_injective _ h2 h, fun y hy => ?_⟩
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hne : x ≠ -EuclideanSpace.single (Fin.last n) (1 : ℝ) := fun h => by
      rw [h, norm_neg, hne1] at hx1
      exact lt_irrefl _ hx1
    exact (key x hne).2 hx1
  · have hy' : 0 < y (Fin.last n) := hy
    have hyne : y ≠ -EuclideanSpace.single (Fin.last n) (1 : ℝ) := fun h => by
      rw [h] at hy'
      simp at hy'
      linarith
    refine ⟨inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2) y, ?_,
      inversion_inversion _ h2 _⟩
    have hxne : inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2) y ≠
        -EuclideanSpace.single (Fin.last n) (1 : ℝ) := fun h =>
      hyne ((inversion_eq_center h2).mp h)
    have h3 := (key _ hxne).1 (by rw [inversion_inversion _ h2]; exact hy')
    exact mem_ball_zero_iff.mpr h3

/-- The inversion in the sphere of radius `√2` about `-eₙ` is an isometry from the Poincaré ball
model onto the upper half-space model: its derivative at a point `x` of the open unit ball pulls
the metric of the upper half-space back to the metric `4 (dx₀² + ⋯ + dxₙ²) / (1 - |x|²)²` of the
ball. -/
theorem metric_of_eq_inversion_ball (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : ‖x‖ < 1)
    (y : HalfSpaceModel n)
    (hy : y.1 = inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2) x)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    metric y
        (fderiv ℝ (inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2)) x u)
        (fderiv ℝ (inversion (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) (√2)) x v) =
      (2 / (1 - ‖x‖ ^ 2)) ^ 2 * inner ℝ u v := by
  have hne1 : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by simp
  have hne : x ≠ -EuclideanSpace.single (Fin.last n) (1 : ℝ) := fun h => by
    rw [h, norm_neg, hne1] at hx
    exact lt_irrefl _ hx
  have h0 : 0 < ‖x + EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ := norm_pos_iff.mpr fun h =>
    hne (eq_neg_of_add_eq_zero_left h)
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hh : y.height = (1 - ‖x‖ ^ 2) / ‖x + EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ ^ 2 := by
    rw [height, hy]
    exact inversion_neg_single_apply_last x hne
  rw [(hasFDerivAt_inversion hne).fderiv, metric_apply, hh]
  simp only [smul_apply, inner_smul_left, inner_smul_right, conj_trivial, dist_eq_norm,
    sub_neg_eq_add, div_pow, h2]
  rw [show ((ℝ ∙ (x + EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ.reflection :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) u =
      (ℝ ∙ (x + EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ.reflection u from rfl,
    show ((ℝ ∙ (x + EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ.reflection :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) v =
      (ℝ ∙ (x + EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ.reflection v from rfl,
    LinearIsometryEquiv.inner_map_map]
  field_simp

/-! ### The hyperboloid -/

/-- The upper half-space model is isometric to the hyperboloid model of hyperbolic space: a map from
the upper half-space onto the upper sheet of the hyperboloid in `ℝⁿ⁺²`, differentiable and
bijective, pulls the Lorentz form back to the metric of the upper half-space. -/
theorem exists_bijOn_upperSheet (n : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1 + 1)),
      Set.BijOn f {x | 0 < x (Fin.last n)} (SpaceForm.upperSheet (n + 1)) ∧
        ∀ x : HalfSpaceModel n, DifferentiableAt ℝ f x.1 ∧ ∀ u v,
          SpaceForm.lorentzForm (n + 1) (fderiv ℝ f x.1 u) (fderiv ℝ f x.1 v) = metric x u v :=
  ⟨toSheet, bijOn_toSheet, fun x => ⟨differentiableAt_toSheet (height_pos x).ne', fun u v =>
    (lorentzForm_fderiv_toSheet (height_pos x).ne' u v).trans (metric_apply x u v).symm⟩⟩

/-! ### The hyperbolic distance -/

/-- The closed formula `2 arsinh (|x - y| / (2 √(xₙ yₙ)))` for the hyperbolic distance of the
upper half-space has the hyperbolic metric as its infinitesimal form: its square is asymptotic,
as `y` tends to `x`, to the value of the metric at `x` on the vector `y - x`. -/
theorem tendsto_arsinh_sq_div_metric (x : HalfSpaceModel n) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
        (2 * Real.arsinh (‖x.1 - y‖ / (2 * √(x.1 (Fin.last n) * y (Fin.last n))))) ^ 2 /
          metric x (y - x.1) (y - x.1))
      (𝓝[≠] x.1) (𝓝 1) := by
  have hi : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      inner ℝ y (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = y (Fin.last n) := fun y => by
    simp [EuclideanSpace.inner_single_right]
  have hx : 0 < inner ℝ x.1 (EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
    rw [hi]
    exact x.2
  refine (HalfSpaceModelAux.tendsto_rawDist_sq_div _ hx).congr fun y => ?_
  rw [metric_self, div_pow, HalfSpaceModelAux.rawDist, hi, hi]

/-! ### Dimension 3 -/

/-- In dimension 3 the metric of the upper half-space model is the metric
`(dx² + dy² + dz²) / z²` on the triples of reals of positive height. -/
theorem riemannianMetric_eq_metric (p : _root_.UpperHalfSpace) :
    p.riemannianMetric = metric (n := 2) ⟨p.1, p.2⟩ :=
  rfl

/-- The hyperbolic distance of hyperbolic 3-space, a set of pairs `(x + i y, t)` in `ℂ × ℝ`, has
the metric of `U³` as its infinitesimal form: the square of the distance from `p` to `q` is
asymptotic, as `q` tends to `p`, to the value of the metric at `p` on the difference of the
coordinate vectors `(x, y, t)` of `q` and `p`. -/
theorem tendsto_dist_sq_div_metric (p : UpperHalfSpace) (x : HalfSpaceModel 2)
    (hx : x.1 = !₂[p.z.re, p.z.im, p.t]) :
    Tendsto (fun q : UpperHalfSpace => dist p q ^ 2 /
        metric x (!₂[q.z.re, q.z.im, q.t] - x.1) (!₂[q.z.re, q.z.im, q.t] - x.1))
      (𝓝[≠] p) (𝓝 1) := by
  have hp : 0 < p.t := p.2
  have h := ((HalfSpaceAux.tendsto_rawDist_div p).pow 2).mul_const (p.t ^ 2)
  have h1 : (1 / p.1.2) ^ 2 * p.t ^ 2 = 1 := by
    change (1 / p.t) ^ 2 * p.t ^ 2 = 1
    field_simp
  rw [h1] at h
  refine h.congr fun q => ?_
  have hE : ‖(!₂[q.z.re, q.z.im, q.t] : EuclideanSpace ℝ (Fin 3)) - x.1‖ =
      √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
    rw [hx, EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.normSq_apply]
    congr 1
    simp
    ring
  have hh : x.1 (Fin.last 2) = p.t := by rw [hx]; rfl
  rw [metric_self, hh, hE]
  change (HalfSpaceAux.rawDist p.z p.t q.z q.t /
      √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2)) ^ 2 * p.t ^ 2 =
    HalfSpaceAux.rawDist p.z p.t q.z q.t ^ 2 /
      (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / p.t) ^ 2
  rcases eq_or_ne (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2)) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-! ### Dimension 2 -/

/-- The hyperbolic distance of the upper half-plane, on which `PSL(2, ℝ)` acts by isometries,
has the metric of `U²` as its infinitesimal form: the square of the distance from `z` to `w` is
asymptotic, as `w` tends to `z`, to the value of the metric at `z` on the difference of the
coordinate vectors `(re, im)` of `w` and `z`. -/
theorem tendsto_dist_sq_div_metric_upperHalfPlane (z : UpperHalfPlane) (x : HalfSpaceModel 1)
    (hx : x.1 = !₂[z.re, z.im]) :
    Tendsto (fun w : UpperHalfPlane => dist z w ^ 2 /
        metric x (!₂[w.re, w.im] - x.1) (!₂[w.re, w.im] - x.1))
      (𝓝[≠] z) (𝓝 1) := by
  have hI : ∀ w : ℂ, inner ℝ w Complex.I = w.im := fun w => by
    simp [Complex.inner]
  have hz : 0 < inner ℝ (z : ℂ) Complex.I := by rw [hI]; exact z.im_pos
  have hi : Function.Injective fun w : UpperHalfPlane => (w : ℂ) := fun a b h =>
    UpperHalfPlane.ext h
  have h := (HalfSpaceModelAux.tendsto_rawDist_sq_div Complex.I hz).comp
    (HalfSpaceModelAux.tendsto_punctured_of_injective UpperHalfPlane.continuous_coe hi z)
  refine h.congr fun w => ?_
  have hE : ‖(!₂[w.re, w.im] : EuclideanSpace ℝ (Fin 2)) - x.1‖ ^ 2 =
      ‖(w : ℂ) - (z : ℂ)‖ ^ 2 := by
    rw [hx, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hh : x.1 (Fin.last 1) = z.im := by rw [hx]; rfl
  rw [metric_self, hh, div_pow, hE]
  simp only [Function.comp_apply, hI, HalfSpaceModelAux.rawDist, UpperHalfPlane.dist_eq,
    Complex.dist_eq]
  rfl

end HalfSpaceModel

end Hyperbolic

end
