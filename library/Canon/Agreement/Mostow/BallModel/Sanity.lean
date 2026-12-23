import Canon.Agreement.Mostow.BallModel
import Canon.Lemmas.Agreement.Mostow.BallMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Tests for the Poincaré ball model of the agreements

* Each name is the library's declaration.
* The metric is symmetric, positive definite and conformal at every point. At the centre it is `4`
  times the Euclidean one, at `(1/2, 0)` of the disc it is `64/9` times it in the radial and in the
  tangent direction, and the derivative of the radial distance is the length of the unit vector.
* The distance is symmetric and vanishes exactly between equal points; in the interval the point
  `1/2` has distance `log 3` from the centre and `2 log 3` from `-1/2`. Off the lines through the
  centre it obeys the theorem of Pythagoras at the centre, and linear isometries keep it.
* The antipodal map is an isometry; in the interval the exchange of `0` and `1/2` is not, and an
  isometry carries the centre to `1/3`, so the Euclidean distance is not what is kept. In every
  dimension the linear isometries are members, some member carries the centre to any given point,
  and the exchange of the centre and the half of a unit vector is not one.
-/

noncomputable section

namespace RefAgreement.Mostow.BallModelTests

open EuclideanGeometry

open scoped RealInnerProductSpace

variable {n : ℕ}

/-- A point of the interval `(-1, 1)`. -/
def pt (a : ℝ) (ha : |a| < 1) : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 a, by simpa using ha⟩

/-- The metric is the library's. -/
theorem poincareMetric_eq (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poincareMetric n x = PoincareBall.riemannianMetric n x :=
  rfl

/-- The distance is the library's. -/
theorem poincareDist_eq (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poincareDist n u v = PoincareBall.hyperbolicDist u v :=
  rfl

/-- The isometry group is the library's. -/
theorem poincareIsometryGroup_eq :
    poincareIsometryGroup n = PoincareBall.isometryGroup (EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- At the centre the metric is four times the Euclidean one. -/
theorem poincareMetric_centre (v w : EuclideanSpace ℝ (Fin n)) :
    poincareMetric n ⟨0, Metric.mem_ball_self one_pos⟩ v w = 4 * ⟪v, w⟫ := by
  simp only [poincareMetric, PoincareBall.riemannianMetric, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]
  norm_num

/-- At `1/2` of the interval the metric is `64/9` times the Euclidean one. -/
theorem poincareMetric_half :
    poincareMetric 1 (pt (1 / 2) (by norm_num [abs_lt])) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 64 / 9 := by
  simp only [poincareMetric, PoincareBall.riemannianMetric, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]
  simp [pt]
  norm_num

/-- A point of the disc. -/
def pt₂ (a b : ℝ) (h : a ^ 2 + b ^ 2 < 1) : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[a, b], mem_ball_zero_iff.2 (by
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]; simpa [Fin.sum_univ_two] using h)⟩

/-- The metric is symmetric. -/
theorem poincareMetric_symm (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v w : EuclideanSpace ℝ (Fin n)) : poincareMetric n x v w = poincareMetric n x w v :=
  riemannianMetric_comm x v w

/-- The metric is positive definite. -/
theorem poincareMetric_pos (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) : 0 < poincareMetric n x v v :=
  riemannianMetric_self_pos x hv

/-- At every point Euclidean orthogonal vectors are orthogonal for the metric. -/
theorem poincareMetric_orthogonal (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v w : EuclideanSpace ℝ (Fin n)) (h : ⟪v, w⟫ = 0) : poincareMetric n x v w = 0 :=
  (riemannianMetric_eq_zero_iff x).2 h

/-- At every point vectors of one Euclidean length have one length, whatever their direction. -/
theorem poincareMetric_isotropic (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v w : EuclideanSpace ℝ (Fin n)) (h : ‖v‖ = ‖w‖) :
    poincareMetric n x v v = poincareMetric n x w w :=
  riemannianMetric_self_eq_of_norm_eq x h

/-- The metric is conformal: its angles are the Euclidean ones. -/
theorem poincareMetric_angle (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v w : EuclideanSpace ℝ (Fin n)) :
    poincareMetric n x v w / √(poincareMetric n x v v * poincareMetric n x w w) =
      Real.cos (InnerProductGeometry.angle v w) :=
  riemannianMetric_cos_angle x v w

/-- At `(1/2, 0)` of the disc the metric is `64/9` times the Euclidean one in the radial and in
the tangent direction. -/
theorem poincareMetric_disc_half :
    poincareMetric 2 (pt₂ (1 / 2) 0 (by norm_num)) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 64 / 9 ∧
    poincareMetric 2 (pt₂ (1 / 2) 0 (by norm_num)) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 1 1) = 64 / 9 := by
  constructor <;>
  · simp only [poincareMetric, PoincareBall.riemannianMetric, smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply]
    simp [pt₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num

/-- The distance from the centre to `1/2` is `log 3`. -/
theorem poincareDist_zero_half :
    poincareDist 1 (pt 0 (by norm_num)) (pt (1 / 2) (by norm_num [abs_lt])) = Real.log 3 := by
  have h : 1 + 2 * ‖((pt 0 (by norm_num)) : EuclideanSpace ℝ (Fin 1)) -
      (pt (1 / 2) (by norm_num [abs_lt]) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 /
      ((1 - ‖((pt 0 (by norm_num)) : EuclideanSpace ℝ (Fin 1))‖ ^ 2) *
        (1 - ‖(pt (1 / 2) (by norm_num [abs_lt]) : EuclideanSpace ℝ (Fin 1))‖ ^ 2)) = 5 / 3 := by
    simp [pt, EuclideanSpace.norm_sq_eq]
    norm_num
  rw [poincareDist, PoincareBall.hyperbolicDist, h, Real.arcosh]
  rw [show (5 / 3 : ℝ) ^ 2 - 1 = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The point at Euclidean distance `t` from the centre has distance `log ((1 + t) / (1 - t))`
from it. -/
theorem poincareDist_centre_smul (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t < 1) :
    poincareDist n ⟨0, Metric.mem_ball_self one_pos⟩
      ⟨t • e, mem_ball_zero_iff.2 (by simpa [norm_smul, he, abs_of_nonneg h0] using h1)⟩ =
        Real.log ((1 + t) / (1 - t)) := by
  have ht : 0 < 1 - t ^ 2 := by nlinarith
  rw [poincareDist, PoincareBall.hyperbolicDist]
  simp only [zero_sub, norm_neg, norm_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  rw [Real.arcosh, show (1 + 2 * t ^ 2 / ((1 - (0 : ℝ) ^ 2) * (1 - t ^ 2))) ^ 2 - 1 =
      (2 * t / (1 - t ^ 2)) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
  congr 1
  rw [show (1 - (0 : ℝ) ^ 2) * (1 - t ^ 2) = (1 - t) * (1 + t) by ring,
    show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
  field_simp [show 1 - t ≠ 0 by linarith, show 1 + t ≠ 0 by linarith]
  ring

/-- The derivative of the radial distance is the length of the unit vector. -/
theorem hasDerivAt_poincareDist_radial (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t < 1) :
    HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)))
      (√(poincareMetric n ⟨t • e, mem_ball_zero_iff.2
        (by simpa [norm_smul, he, abs_of_nonneg h0] using h1)⟩ e e)) t := by
  have ht : 0 < 1 - t ^ 2 := by nlinarith
  simp only [poincareMetric, PoincareBall.riemannianMetric, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_smul, he, mul_one, Real.norm_eq_abs,
    sq_abs, one_pow, mul_one, Real.sqrt_sq (by positivity)]
  refine ((((hasDerivAt_id' t).const_add 1).div ((hasDerivAt_id' t).const_sub 1)
    (by linarith)).log (div_ne_zero (by linarith) (by linarith))).congr_deriv ?_
  simp only [Pi.div_apply]
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
  field_simp [show 1 - t ≠ 0 by linarith, show 1 + t ≠ 0 by linarith]
  ring

/-- The distance is symmetric. -/
theorem poincareDist_symm (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poincareDist n u v = poincareDist n v u := by
  rw [poincareDist, PoincareBall.hyperbolicDist, poincareDist, PoincareBall.hyperbolicDist,
    norm_sub_rev, mul_comm (1 - ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2)]

/-- The distance vanishes exactly between equal points. -/
theorem poincareDist_eq_zero (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poincareDist n u v = 0 ↔ u = v := by
  have hu : 0 < 1 - ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.1 u.2, norm_nonneg (u : EuclideanSpace ℝ (Fin n))]
  have hv : 0 < 1 - ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.1 v.2, norm_nonneg (v : EuclideanSpace ℝ (Fin n))]
  have h1 : (1 : ℝ) ≤ 1 + 2 * ‖(u : EuclideanSpace ℝ (Fin n)) - v‖ ^ 2 /
      ((1 - ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2) *
        (1 - ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ 2)) := le_add_of_nonneg_right (by positivity)
  rw [poincareDist, PoincareBall.hyperbolicDist, Real.arcosh_eq_zero_iff h1]
  simp [hu.ne', hv.ne', sub_eq_zero, Subtype.ext_iff]

/-- The points `-1/2` and `1/2` of the interval have distance `2 log 3`. -/
theorem poincareDist_neg_half_half :
    poincareDist 1 (pt (-1 / 2) (by norm_num [abs_lt])) (pt (1 / 2) (by norm_num [abs_lt])) =
      2 * Real.log 3 := by
  have h : 1 + 2 * ‖((pt (-1 / 2) (by norm_num [abs_lt])) : EuclideanSpace ℝ (Fin 1)) -
      (pt (1 / 2) (by norm_num [abs_lt]) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 /
      ((1 - ‖((pt (-1 / 2) (by norm_num [abs_lt])) : EuclideanSpace ℝ (Fin 1))‖ ^ 2) *
        (1 - ‖(pt (1 / 2) (by norm_num [abs_lt]) : EuclideanSpace ℝ (Fin 1))‖ ^ 2)) = 41 / 9 := by
    simp [pt, EuclideanSpace.norm_sq_eq]
    norm_num
  rw [poincareDist, PoincareBall.hyperbolicDist, h, Real.arcosh,
    show (41 / 9 : ℝ) ^ 2 - 1 = (40 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (41 / 9 : ℝ) + 40 / 9 = 3 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- The antipodal map of the ball. -/
def antipodal (n : ℕ) : Equiv.Perm (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) where
  toFun u := ⟨-u, mem_ball_zero_iff.2 ((norm_neg _).trans_lt (mem_ball_zero_iff.1 u.2))⟩
  invFun u := ⟨-u, mem_ball_zero_iff.2 ((norm_neg _).trans_lt (mem_ball_zero_iff.1 u.2))⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

/-- The antipodal map is an isometry. -/
theorem antipodal_mem_poincareIsometryGroup : antipodal n ∈ poincareIsometryGroup n := by
  intro u v
  simp only [PoincareBall.hyperbolicDist, antipodal, Equiv.coe_fn_mk, neg_sub_neg, norm_neg,
    norm_sub_rev]

/-- In the interval the exchange of `0` and `1/2` is not an isometry. -/
theorem swap_notMem_poincareIsometryGroup :
    Equiv.swap (pt 0 (by norm_num)) (pt (1 / 2) (by norm_num [abs_lt])) ∉
      poincareIsometryGroup 1 := by
  intro h
  have h' := h (pt 0 (by norm_num)) (pt (-1 / 2) (by norm_num [abs_lt]))
  have hne : ∀ a b (ha : |a| < 1) (hb : |b| < 1), a ≠ b → pt a ha ≠ pt b hb := by
    intro a b ha hb hab he
    have h0 := congrArg Subtype.val he
    exact hab (by simpa [pt] using congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) h0)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hne _ _ _ _ (by norm_num))
    (hne _ _ _ _ (by norm_num)), PoincareBall.hyperbolicDist, PoincareBall.hyperbolicDist] at h'
  simp [pt, EuclideanSpace.norm_sq_eq] at h'
  norm_num at h'
  rw [Real.arcosh_injOn.eq_iff (by norm_num) (by norm_num)] at h'
  norm_num at h'

/-- In the interval an isometry carries the centre to `1/3`: the translation
`t ↦ (3t + 1) / (t + 3)`. -/
theorem exists_isometry_centre_third :
    ∃ f ∈ poincareIsometryGroup 1, ∀ u : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (u : EuclideanSpace ℝ (Fin 1)) 0 = 0 → (f u : EuclideanSpace ℝ (Fin 1)) 0 = 1 / 3 := by
  have hb : ∀ u : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      |(u : EuclideanSpace ℝ (Fin 1)) 0| < 1 := by
    intro u
    have hu := mem_ball_zero_iff.1 u.2
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _)] at hu
  have h3 : ∀ t : ℝ, |t| < 1 → t + 3 ≠ 0 ∧ 3 - t ≠ 0 ∧
      |(3 * t + 1) / (t + 3)| < 1 ∧ |(3 * t - 1) / (3 - t)| < 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    refine ⟨by linarith, by linarith, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      first
        | rw [lt_div_iff₀ (by linarith)]; linarith
        | rw [div_lt_iff₀ (by linarith)]; linarith
  have hext : ∀ u v : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (u : EuclideanSpace ℝ (Fin 1)) 0 = (v : EuclideanSpace ℝ (Fin 1)) 0 → u = v := by
    intro u v h
    refine Subtype.ext (PiLp.ext fun i => ?_)
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact h
  let f : Equiv.Perm (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    { toFun := fun u => pt ((3 * (u : EuclideanSpace ℝ (Fin 1)) 0 + 1) /
        ((u : EuclideanSpace ℝ (Fin 1)) 0 + 3)) (h3 _ (hb u)).2.2.1
      invFun := fun u => pt ((3 * (u : EuclideanSpace ℝ (Fin 1)) 0 - 1) /
        (3 - (u : EuclideanSpace ℝ (Fin 1)) 0)) (h3 _ (hb u)).2.2.2
      left_inv := fun u => hext _ _ (by
        obtain ⟨h1, h2⟩ := abs_lt.1 (hb u)
        have := (h3 _ (hb u)).1
        simp only [pt, PiLp.single_apply, if_true]
        field_simp
        ring)
      right_inv := fun u => hext _ _ (by
        obtain ⟨h1, h2⟩ := abs_lt.1 (hb u)
        have := (h3 _ (hb u)).2.1
        simp only [pt, PiLp.single_apply, if_true]
        field_simp
        ring) }
  refine ⟨f, fun u v => ?_, fun u hu => by simp [f, pt, hu]⟩
  have hn : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ ^ 2 = (w 0) ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  simp only [PoincareBall.hyperbolicDist, hn, PiLp.sub_apply, f, Equiv.coe_fn_mk, pt,
    PiLp.single_apply, if_true]
  obtain ⟨hu1, hu2⟩ := abs_lt.1 (hb u)
  obtain ⟨hv1, hv2⟩ := abs_lt.1 (hb v)
  set a := (u : EuclideanSpace ℝ (Fin 1)) 0
  set b := (v : EuclideanSpace ℝ (Fin 1)) 0
  have ha : a + 3 ≠ 0 := by linarith
  have hb' : b + 3 ≠ 0 := by linarith
  have ha2 : 1 - a ^ 2 ≠ 0 := by nlinarith
  have hb2 : 1 - b ^ 2 ≠ 0 := by nlinarith
  have ea : 1 - ((3 * a + 1) / (a + 3)) ^ 2 = 8 * (1 - a ^ 2) / (a + 3) ^ 2 := by field_simp; ring
  have eb : 1 - ((3 * b + 1) / (b + 3)) ^ 2 = 8 * (1 - b ^ 2) / (b + 3) ^ 2 := by field_simp; ring
  have eab : (3 * a + 1) / (a + 3) - (3 * b + 1) / (b + 3) =
      8 * (a - b) / ((a + 3) * (b + 3)) := by field_simp; ring
  rw [ea, eb, eab]
  congr 1
  field_simp

/-- The centre of the ball. -/
def centre (n : ℕ) : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨0, Metric.mem_ball_self one_pos⟩

/-- The points `(1/2, 0)` and `(0, 1/2)` of the disc, off one line with the centre, have distance
with hyperbolic cosine `25/9`. -/
theorem cosh_poincareDist_disc :
    Real.cosh (poincareDist 2 (pt₂ (1 / 2) 0 (by norm_num)) (pt₂ 0 (1 / 2) (by norm_num))) =
      25 / 9 := by
  rw [poincareDist, PoincareBall.hyperbolicDist, Real.cosh_arcosh]
  · simp [pt₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  · simp [pt₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num

/-- The theorem of Pythagoras: on orthogonal vectors the hyperbolic cosine of the distance is the
product of those of the distances from the centre. -/
theorem cosh_poincareDist_orthogonal (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h : ⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫ = 0) :
    Real.cosh (poincareDist n u v) =
      Real.cosh (poincareDist n (centre n) u) * Real.cosh (poincareDist n (centre n) v) := by
  have hp : ∀ w : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < 1 - ‖(w : EuclideanSpace ℝ (Fin n))‖ ^ 2 := fun w => by
    nlinarith [mem_ball_zero_iff.1 w.2, norm_nonneg (w : EuclideanSpace ℝ (Fin n))]
  have hge : ∀ a b : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 ≤ 1 + 2 * ‖(a : EuclideanSpace ℝ (Fin n)) - b‖ ^ 2 /
        ((1 - ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2) *
          (1 - ‖(b : EuclideanSpace ℝ (Fin n))‖ ^ 2)) := fun a b =>
    le_add_of_nonneg_right (div_nonneg (by positivity) (mul_pos (hp a) (hp b)).le)
  simp only [poincareDist, PoincareBall.hyperbolicDist, Real.cosh_arcosh (hge _ _)]
  simp only [centre, zero_sub, norm_neg, norm_zero, norm_sub_sq_real, h]
  have := hp u
  have := hp v
  field_simp
  ring

/-- A linear isometry restricted to the ball. -/
def restrictBall (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Equiv.Perm (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  L.toEquiv.subtypeEquiv fun x => by simp

/-- A linear isometry keeps the distance. -/
theorem poincareDist_linearIsometry
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poincareDist n (restrictBall L u) (restrictBall L v) = poincareDist n u v := by
  have hv : ∀ w, (restrictBall L w : EuclideanSpace ℝ (Fin n)) = L w := fun _ => rfl
  simp only [poincareDist, PoincareBall.hyperbolicDist, hv, ← map_sub, L.norm_map]

/-- In every dimension each linear isometry is an isometry of the ball. -/
theorem linearIsometry_mem_poincareIsometryGroup
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    restrictBall L ∈ poincareIsometryGroup n :=
  poincareDist_linearIsometry L

/-- In every dimension an isometry carries the centre to any given point: the inversion in the
sphere orthogonal to the unit sphere with centre on the ray of that point. -/
theorem exists_isometry_centre_to (p : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ f ∈ poincareIsometryGroup n, f (centre n) = p := by
  rcases eq_or_ne (p : EuclideanSpace ℝ (Fin n)) 0 with hp | hp
  · exact ⟨1, one_mem _, Subtype.ext hp.symm⟩
  set a := (p : EuclideanSpace ℝ (Fin n))
  set c := (1 / ‖a‖ ^ 2) • a
  set r := √(1 / ‖a‖ ^ 2 - 1)
  have ha : 0 < ‖a‖ := norm_pos_iff.2 hp
  have ha' : ‖a‖ ^ 2 < 1 := by nlinarith [mem_ball_zero_iff.1 p.2]
  have hc : ‖c‖ ^ 2 = 1 / ‖a‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hr0 : 0 < 1 / ‖a‖ ^ 2 - 1 := sub_pos.2
    (by rwa [lt_one_div one_pos (by positivity), one_div_one])
  have hr : r ^ 2 = ‖c‖ ^ 2 - 1 := by rw [hc, Real.sq_sqrt hr0.le]
  have hne : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 1 → x ≠ c := by
    rintro x hx rfl
    nlinarith [norm_nonneg c]
  have hσ : ∀ x, ‖x‖ < 1 → 1 - ‖inversion c r x‖ ^ 2 = r ^ 2 * (1 - ‖x‖ ^ 2) / ‖x - c‖ ^ 2 := by
    intro x hx
    have hd : ‖x - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne x hx)))
    have hv : inversion c r x = (r ^ 2 / ‖x - c‖ ^ 2) • (x - c) + c := by
      simp [inversion_def, dist_eq_norm, div_pow]
    rw [hv, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      inner_sub_left, real_inner_self_eq_norm_sq]
    have hx' := norm_sub_sq_real x c
    rw [hr, show ⟪x, c⟫ = (‖x‖ ^ 2 + ‖c‖ ^ 2 - ‖x - c‖ ^ 2) / 2 by linarith]
    generalize ‖x - c‖ ^ 2 = D at hd ⊢
    field_simp
    ring
  have hball : ∀ x, ‖x‖ < 1 → ‖inversion c r x‖ < 1 := by
    intro x hx
    have h : 0 < 1 - ‖inversion c r x‖ ^ 2 := by
      rw [hσ x hx]
      have := norm_pos_iff.2 (sub_ne_zero.2 (hne x hx))
      have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have : 0 < r ^ 2 := by rw [Real.sq_sqrt hr0.le]; exact hr0
      positivity
    nlinarith [norm_nonneg (inversion c r x)]
  let σ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun x => ⟨inversion c r x, mem_ball_zero_iff.2 (hball x (mem_ball_zero_iff.1 x.2))⟩
  have hσσ : Function.Involutive σ := fun x =>
    Subtype.ext (inversion_inversion c (Real.sqrt_ne_zero'.2 hr0) _)
  refine ⟨hσσ.toPerm σ, fun u v => ?_, Subtype.ext ?_⟩
  · have hu := mem_ball_zero_iff.1 u.2
    have hv := mem_ball_zero_iff.1 v.2
    change PoincareBall.hyperbolicDist (σ u) (σ v) = _
    simp only [PoincareBall.hyperbolicDist, σ, hσ _ hu, hσ _ hv, ← dist_eq_norm _ (inversion c r _),
      dist_inversion_inversion (hne _ hu) (hne _ hv)]
    simp only [dist_eq_norm]
    have := norm_pos_iff.2 (sub_ne_zero.2 (hne _ hu))
    have := norm_pos_iff.2 (sub_ne_zero.2 (hne _ hv))
    have : r ≠ 0 := Real.sqrt_ne_zero'.2 hr0
    congr 1
    field_simp
  · change inversion c r 0 = a
    have h0 : inversion c r 0 = (1 - r ^ 2 / ‖c‖ ^ 2) • c := by
      rw [inversion_def, sub_smul, one_smul]
      simp [dist_eq_norm, div_pow, sub_eq_add_neg, add_comm]
    rw [h0, hr, hc, smul_smul]
    convert one_smul ℝ a
    field_simp
    ring

/-- In every dimension the exchange of the centre and the half of a unit vector is not an
isometry. -/
theorem swap_centre_half_notMem (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    Equiv.swap (centre n) ⟨(1 / 2 : ℝ) • e, mem_ball_zero_iff.2 (by
      simp [norm_smul, he]; norm_num)⟩ ∉ poincareIsometryGroup n := by
  intro h
  let q : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨(-1 / 2 : ℝ) • e, mem_ball_zero_iff.2 (by simp [norm_smul, he]; norm_num)⟩
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have h' := h (centre n) q
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
    (fun hq => by simpa [q, centre, he0] using congrArg Subtype.val hq)
    (fun hq => by
      have := smul_left_injective ℝ he0 (congrArg Subtype.val hq)
      norm_num at this)] at h'
  simp only [PoincareBall.hyperbolicDist, centre, q] at h'
  rw [zero_sub, norm_neg, norm_zero, ← sub_smul, norm_smul, norm_smul, norm_smul, he] at h'
  norm_num at h'
  rw [Real.arcosh_injOn.eq_iff (by norm_num) (by norm_num)] at h'
  norm_num at h'

end RefAgreement.Mostow.BallModelTests

end
