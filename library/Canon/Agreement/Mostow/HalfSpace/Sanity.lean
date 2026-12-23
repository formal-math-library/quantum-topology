/-
Tests for hyperbolic space of the agreements.
-/
import Canon.Agreement.Mostow.HalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry

/-!
# Tests for hyperbolic space of the agreements

It is the library's space, a point in dimension 0, and in dimension `n + 1` the point at height
`t` on the vertical axis is at distance `|log (t / s)|` from the one at height `s`, so it is
unbounded from dimension 1 on; two points of height 1 at Euclidean distance `|a|` are at the
distance `arcosh (1 + a² / 2)`, and in every dimension the points at heights `t` and `s` with
horizontal difference `v` are at the distance `arcosh (1 + (|v|² + (t - s)²) / (2 t s))`.
-/

noncomputable section

namespace RefAgreement.Mostow.HalfSpaceTests

/-- The space of the agreements is the library's hyperbolic space. -/
theorem halfSpace_eq_space (n : ℕ) : HalfSpace n = Hyperbolic.Space n :=
  rfl

/-- Its metric is the one of the library's hyperbolic space. -/
theorem halfSpace_str_eq (n : ℕ) : (HalfSpace n).str = Hyperbolic.Space.instMetricSpace n :=
  rfl

/-- In dimension 0 it has a point. -/
theorem halfSpace_zero_nonempty : Nonempty (HalfSpace 0) :=
  ⟨()⟩

/-- In dimension 0 it is a single point. -/
theorem halfSpace_zero_subsingleton : Subsingleton (HalfSpace 0) :=
  inferInstanceAs (Subsingleton Unit)

/-- In dimension 0 all distances vanish. -/
theorem halfSpace_zero_dist (x y : HalfSpace 0) : dist x y = 0 := by
  have : Subsingleton (HalfSpace 0) := inferInstanceAs (Subsingleton Unit)
  rw [Subsingleton.elim x y, dist_self]

/-- The point at height `t` on the vertical axis. -/
def axisPoint (n : ℕ) (t : ℝ) (ht : 0 < t) : HalfSpace (n + 1) :=
  ⟨EuclideanSpace.single (Fin.last n) t, by simpa using ht⟩

/-- The distance of its metric, at any two points, is that of the metric of curvature `-1` of the
half-space. -/
theorem halfSpace_dist_eq (n : ℕ) (x y : HalfSpace (n + 1)) :
    letI := (HalfSpace (n + 1)).str
    dist x y = 2 * Real.arsinh (‖(Subtype.val x) - (Subtype.val y)‖ /
      (2 * √(Subtype.val x (Fin.last n) * Subtype.val y (Fin.last n)))) :=
  rfl

/-- On the vertical axis the logarithm of the height is an arc length parameter, as curvature
`-1` requires. -/
theorem halfSpace_dist_axis (n : ℕ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    letI := (HalfSpace (n + 1)).str
    dist (axisPoint n s hs) (axisPoint n t ht) = |Real.log (t / s)| := by
  change dist (axisPoint n s hs) (axisPoint n t ht) = |Real.log (t / s)|
  have h1 : ‖(EuclideanSpace.single (Fin.last n) s : EuclideanSpace ℝ (Fin (n + 1))) -
      EuclideanSpace.single (Fin.last n) t‖ ^ 2 = (t - s) ^ 2 := by
    rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : Real.cosh (dist (axisPoint n s hs) (axisPoint n t ht)) =
      Real.cosh (Real.log (t / s)) := by
    refine (Hyperbolic.HalfSpaceModel.cosh_dist (axisPoint n s hs) (axisPoint n t ht)).trans ?_
    rw [Real.cosh_log (div_pos ht hs)]
    simp only [axisPoint, Hyperbolic.HalfSpaceModel.height, PiLp.single_apply, if_pos]
    rw [h1]
    field_simp
    ring
  have h3 : |dist (axisPoint n s hs) (axisPoint n t ht)| = |Real.log (t / s)| :=
    le_antisymm (Real.cosh_le_cosh.1 h2.le) (Real.cosh_le_cosh.1 h2.ge)
  rwa [abs_of_nonneg dist_nonneg] at h3

/-- From dimension 1 on it is unbounded. -/
theorem halfSpace_succ_unbounded (n : ℕ) (R : ℝ) :
    letI := (HalfSpace (n + 1)).str
    ∃ x y : HalfSpace (n + 1), R < dist x y := by
  change ∃ x y : HalfSpace (n + 1), R < dist x y
  refine ⟨axisPoint n 1 one_pos, axisPoint n (Real.exp (|R| + 1)) (Real.exp_pos _), ?_⟩
  rw [halfSpace_dist_axis, div_one, Real.log_exp, abs_of_pos (by positivity)]
  exact lt_of_le_of_lt (le_abs_self R) (lt_add_one _)

/-- The point at height 1 over the first coordinate `a`. -/
def levelPoint (a : ℝ) : HalfSpace 2 :=
  ⟨EuclideanSpace.single 0 a + EuclideanSpace.single (Fin.last 1) 1, by simp⟩

/-- Off the axis: two points of height 1 whose first coordinates differ by `a`. -/
theorem halfSpace_cosh_dist_level (a : ℝ) :
    letI := (HalfSpace 2).str
    Real.cosh (dist (levelPoint a) (levelPoint 0)) = 1 + a ^ 2 / 2 := by
  change Real.cosh (dist (levelPoint a) (levelPoint 0)) = 1 + a ^ 2 / 2
  refine (Hyperbolic.HalfSpaceModel.cosh_dist (levelPoint a) (levelPoint 0)).trans ?_
  simp [levelPoint, Hyperbolic.HalfSpaceModel.height, ← PiLp.single_sub]

/-- The point at height `t` over the horizontal vector `v`. -/
def offAxisPoint (n : ℕ) (v : Fin n → ℝ) (t : ℝ) (ht : 0 < t) : HalfSpace (n + 1) :=
  ⟨WithLp.toLp 2 (Fin.snoc v t), by simpa using ht⟩

/-- In every dimension and every horizontal direction, at equal or unequal heights. -/
theorem halfSpace_cosh_dist_horizontal (n : ℕ) (v : Fin n → ℝ) (s t : ℝ) (hs : 0 < s)
    (ht : 0 < t) :
    letI := (HalfSpace (n + 1)).str
    Real.cosh (dist (offAxisPoint n v t ht) (offAxisPoint n 0 s hs)) =
      1 + ((∑ i, v i ^ 2) + (t - s) ^ 2) / (2 * t * s) := by
  change Real.cosh (dist (offAxisPoint n v t ht) (offAxisPoint n 0 s hs)) = _
  refine (Hyperbolic.HalfSpaceModel.cosh_dist (offAxisPoint n v t ht)
    (offAxisPoint n 0 s hs)).trans ?_
  simp only [offAxisPoint, Hyperbolic.HalfSpaceModel.height]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

/-- In dimension 2 it is Mathlib's hyperbolic plane and in dimension 3 the library's hyperbolic
space of pairs in `ℂ × ℝ`, isometrically for the bundled metric. -/
theorem halfSpace_isometric_low :
    (letI := (HalfSpace 2).str; Nonempty (UpperHalfPlane ≃ᵢ HalfSpace 2)) ∧
      (letI := (HalfSpace 3).str; Nonempty (Hyperbolic.UpperHalfSpace ≃ᵢ HalfSpace 3)) :=
  ⟨⟨Hyperbolic.upperHalfPlaneIsometryEquiv⟩, ⟨Hyperbolic.upperHalfSpaceIsometryEquiv⟩⟩

end RefAgreement.Mostow.HalfSpaceTests

end
