/-
The map of Euclidean three-space that rolls the picture of a grid diagram up around the Clifford
torus of the three-sphere.
-/
import Canon.Lemmas.Manifold3.CliffordChart

/-!
# The picture of a grid diagram around the Clifford torus

For a grid number `n` the point `(x, y, h)` of `ℝ³` is sent to the point of the unit sphere of
`ℂ × ℂ` with the angles `2π y / n` and `2π x / n` and with the latitude `cliffordAngle (-h)`:
the plane of the picture goes to the Clifford torus, the points above it into the interior of
the solid torus `|z₁| ≤ |z₂|`, the lines `x = i` to the circles bounding discs in this solid
torus and the lines `y = j` to the circles bounding discs in the other one.

## Main results

* `FloerAnalysis.Grid.rollMap_eq_iff`: two points have the same image exactly when their heights
  agree and their first two coordinates differ by multiples of `n`.
* `FloerAnalysis.Grid.rollMap_preserves`: the map preserves orientation.
-/

open scoped Manifold Real ContDiff
open Module Metric Manifold3

namespace FloerAnalysis.Grid

/-- The image in `ℝ⁴` of a point of the picture of a grid diagram of grid number `n`. -/
noncomputable def rollVec (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (cliffordAngle (-(v 2))) * Real.cos (2 * π / n * v 1),
    Real.cos (cliffordAngle (-(v 2))) * Real.sin (2 * π / n * v 1),
    Real.sin (cliffordAngle (-(v 2))) * Real.cos (2 * π / n * v 0),
    Real.sin (cliffordAngle (-(v 2))) * Real.sin (2 * π / n * v 0)]

/-- The first coordinate of the image. -/
theorem rollVec_zero (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollVec n v 0 = Real.cos (cliffordAngle (-(v 2))) * Real.cos (2 * π / n * v 1) := rfl

/-- The second coordinate of the image. -/
theorem rollVec_one (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollVec n v 1 = Real.cos (cliffordAngle (-(v 2))) * Real.sin (2 * π / n * v 1) := rfl

/-- The third coordinate of the image. -/
theorem rollVec_two (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollVec n v 2 = Real.sin (cliffordAngle (-(v 2))) * Real.cos (2 * π / n * v 0) := rfl

/-- The fourth coordinate of the image. -/
theorem rollVec_three (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollVec n v 3 = Real.sin (cliffordAngle (-(v 2))) * Real.sin (2 * π / n * v 0) := rfl

/-- The length of the first pair of coordinates of the image is the cosine of the latitude. -/
theorem rollVec_sq_add_lower (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollVec n v 0 ^ 2 + rollVec n v 1 ^ 2 = Real.cos (cliffordAngle (-(v 2))) ^ 2 := by
  rw [rollVec_zero, rollVec_one]
  linear_combination Real.cos (cliffordAngle (-(v 2))) ^ 2 *
    Real.cos_sq_add_sin_sq (2 * π / n * v 1)

/-- The length of the second pair of coordinates of the image is the sine of the latitude. -/
theorem rollVec_sq_add_upper (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollVec n v 2 ^ 2 + rollVec n v 3 ^ 2 = Real.sin (cliffordAngle (-(v 2))) ^ 2 := by
  rw [rollVec_two, rollVec_three]
  linear_combination Real.sin (cliffordAngle (-(v 2))) ^ 2 *
    Real.cos_sq_add_sin_sq (2 * π / n * v 0)

/-- The image lies on the unit sphere. -/
theorem norm_rollVec (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) : ‖rollVec n v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [rollVec_sq_add_lower n v, rollVec_sq_add_upper n v,
    Real.cos_sq_add_sin_sq (cliffordAngle (-(v 2)))]

/-- The point of the three-sphere on which a point of the picture of a grid diagram of grid
number `n` is placed. -/
noncomputable def rollMap (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨rollVec n v, mem_sphere_zero_iff_norm.2 (norm_rollVec n v)⟩

/-- The point of the sphere of `rollMap` in coordinates. -/
theorem coe_rollMap (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (rollMap n v : EuclideanSpace ℝ (Fin 4)) = rollVec n v := rfl

/-- The rolling map is smooth as a map into `ℝ⁴`. -/
theorem contDiff_rollVec (n : ℕ) : ContDiff ℝ ∞ (rollVec n) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hA : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => 2 * π / n * v k :=
    fun k => contDiff_const.mul (hp k)
  have hφ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => cliffordAngle (-(v 2)) := by
    unfold cliffordAngle
    exact contDiff_const.sub ((hp 2).neg.arctan.div_const 2)
  fin_cases i
  · exact hφ.cos.mul (hA 1).cos
  · exact hφ.cos.mul (hA 1).sin
  · exact hφ.sin.mul (hA 0).cos
  · exact hφ.sin.mul (hA 0).sin

/-- The rolling map is smooth. -/
theorem contMDiff_rollMap (n : ℕ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (rollMap n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3) (contMDiff_iff_contDiff.2 (contDiff_rollVec n))
    fun v => mem_sphere_zero_iff_norm.2 (norm_rollVec n v)

/-- A point of the picture goes into the solid torus where the first pair of coordinates is the
shorter one exactly when its height is not negative. -/
theorem rollMap_mem_lower_iff (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollMap n v ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ↔
      0 ≤ v 2 := by
  rw [Set.mem_ofPred_eq, coe_rollMap, rollVec_sq_add_lower, rollVec_sq_add_upper,
    pow_le_pow_iff_left₀ (cos_cliffordAngle_pos _).le (sin_cliffordAngle_pos _).le two_ne_zero,
    cos_le_sin_cliffordAngle_iff, neg_nonpos]

/-- A point of the picture goes into the solid torus where the second pair of coordinates is the
shorter one exactly when its height is not positive. -/
theorem rollMap_mem_upper_iff (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    rollMap n v ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ↔
      v 2 ≤ 0 := by
  rw [Set.mem_ofPred_eq, coe_rollMap, rollVec_sq_add_lower, rollVec_sq_add_upper,
    pow_le_pow_iff_left₀ (sin_cliffordAngle_pos _).le (cos_cliffordAngle_pos _).le two_ne_zero,
    sin_le_cos_cliffordAngle_iff, neg_nonneg]

/-- Two rotated angles agree exactly when the positions differ by a multiple of the period. -/
theorem cos_sin_scaled_eq_iff {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    (Real.cos (2 * π / n * a) = Real.cos (2 * π / n * b) ∧
      Real.sin (2 * π / n * a) = Real.sin (2 * π / n * b)) ↔ ∃ k : ℤ, a - b = k * n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hπ : π ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨hc, hs⟩
    have h : ((2 * π / n * a : ℝ) : Real.Angle) = ((2 * π / n * b : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj hc hs
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    refine ⟨k, ?_⟩
    field_simp at hk
    nlinarith [Real.pi_pos, hk]
  · rintro ⟨k, hk⟩
    have e : 2 * π / n * a = 2 * π / n * b + k * (2 * π) := by
      rw [eq_add_of_sub_eq hk]
      field_simp
      ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

/-- Two points of the picture have the same place on the sphere exactly when their heights
agree and their other coordinates differ by multiples of the grid number. -/
theorem rollMap_eq_iff {n : ℕ} (hn : n ≠ 0) {v w : EuclideanSpace ℝ (Fin 3)} :
    rollMap n v = rollMap n w ↔
      v 2 = w 2 ∧ (∃ k : ℤ, v 0 - w 0 = k * n) ∧ ∃ k : ℤ, v 1 - w 1 = k * n := by
  rw [← cos_sin_scaled_eq_iff hn, ← cos_sin_scaled_eq_iff hn, ← Subtype.coe_inj, coe_rollMap,
    coe_rollMap]
  constructor
  · intro h
    have e := fun i => congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u i) h
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp only [rollVec_zero, rollVec_one, rollVec_two, rollVec_three] at e0 e1 e2 e3
    have hcv := cos_cliffordAngle_pos (-(v 2))
    have hcw := cos_cliffordAngle_pos (-(w 2))
    have hsv := sin_cliffordAngle_pos (-(v 2))
    have hsq : Real.cos (cliffordAngle (-(v 2))) ^ 2 = Real.cos (cliffordAngle (-(w 2))) ^ 2 := by
      rw [← rollVec_sq_add_lower n v, ← rollVec_sq_add_lower n w, h]
    have hc := (pow_left_inj₀ hcv.le hcw.le two_ne_zero).1 hsq
    have hπ := Real.pi_pos
    have hang : cliffordAngle (-(v 2)) = cliffordAngle (-(w 2)) :=
      Real.injOn_cos ⟨(cliffordAngle_pos _).le, by linarith [cliffordAngle_lt (-(v 2))]⟩
        ⟨(cliffordAngle_pos _).le, by linarith [cliffordAngle_lt (-(w 2))]⟩ hc
    have h2 : v 2 = w 2 := by
      unfold cliffordAngle at hang
      have := Real.arctan_injective
        (by linarith : Real.arctan (-(v 2)) = Real.arctan (-(w 2)))
      linarith
    rw [← h2] at e0 e1 e2 e3
    exact ⟨h2, ⟨mul_left_cancel₀ hsv.ne' e2, mul_left_cancel₀ hsv.ne' e3⟩,
      mul_left_cancel₀ hcv.ne' e0, mul_left_cancel₀ hcv.ne' e1⟩
  · rintro ⟨h2, ⟨hc0, hs0⟩, hc1, hs1⟩
    ext i
    fin_cases i <;> simp [rollVec, h2, hc0, hs0, hc1, hs1]

/-- The rolling map separates the points of a box of side the grid number. -/
theorem injOn_rollMap (n : ℕ) :
    Set.InjOn (rollMap n) {v | v 0 ∈ Set.Ioo 0 (n : ℝ) ∧ v 1 ∈ Set.Ioo 0 (n : ℝ)} := by
  intro v hv w hw h
  by_cases hn : n = 0
  · subst hn
    simp at hv
  obtain ⟨h2, ⟨k, hk⟩, l, hl⟩ := (rollMap_eq_iff hn).1 h
  have key : ∀ {a b : ℝ} {m : ℤ}, a ∈ Set.Ioo 0 (n : ℝ) → b ∈ Set.Ioo 0 (n : ℝ) →
      a - b = m * n → a = b := by
    intro a b m ha hb hm
    have h1 : ((m : ℝ)) < 1 := by
      by_contra hc
      nlinarith [ha.1, ha.2, hb.1, hb.2]
    have h2' : (-1 : ℝ) < m := by
      by_contra hc
      nlinarith [ha.1, ha.2, hb.1, hb.2]
    have : m = 0 := by
      have a1 : m < (1 : ℤ) := by exact_mod_cast h1
      have a2 : (-1 : ℤ) < m := by exact_mod_cast h2'
      omega
    rw [this, Int.cast_zero, zero_mul] at hm
    linarith
  ext i
  fin_cases i
  · exact key hv.1 hw.1 hk
  · exact key hv.2 hw.2 hl
  · exact h2

/-- The derivative of the angle of a coordinate along its own axis. -/
theorem hasDerivAt_scaled_add (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * π / n * (x + t)) (2 * π / n) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).const_mul (2 * π / n)

/-- The derivative of the latitude along the vertical axis. -/
theorem hasDerivAt_cliffordAngle_neg_add (z : ℝ) :
    HasDerivAt (fun t : ℝ => cliffordAngle (-(z + t))) (1 / (1 + z ^ 2) / 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => -(z + t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add z).fun_neg
  unfold cliffordAngle
  exact ((h1.arctan.div_const 2).const_sub (π / 4)).congr_deriv (by simp; ring)

/-- The differential of the rolling map along the first axis. -/
theorem fderiv_rollVec_single_zero (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (rollVec n) v (EuclideanSpace.single 0 1) =
      !₂[0, 0,
        Real.sin (cliffordAngle (-(v 2))) * (-Real.sin (2 * π / n * v 0) * (2 * π / n)),
        Real.sin (cliffordAngle (-(v 2))) * (Real.cos (2 * π / n * v 0) * (2 * π / n))] := by
  have hd : DifferentiableAt ℝ (rollVec n) v :=
    ((contDiff_rollVec n).differentiable (by simp)).differentiableAt
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 0 0 ?_
    refine (hasDerivAt_const (0 : ℝ) (rollVec n v 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_zero]
  · refine fderiv_single_apply_eq hd 0 1 ?_
    refine (hasDerivAt_const (0 : ℝ) (rollVec n v 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_one]
  · refine fderiv_single_apply_eq hd 0 2 ?_
    refine ((((hasDerivAt_scaled_add n (v 0)).cos).congr_deriv (by simp)).const_mul
      (Real.sin (cliffordAngle (-(v 2))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_two]
  · refine fderiv_single_apply_eq hd 0 3 ?_
    refine ((((hasDerivAt_scaled_add n (v 0)).sin).congr_deriv (by simp)).const_mul
      (Real.sin (cliffordAngle (-(v 2))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_three]

/-- The differential of the rolling map along the second axis. -/
theorem fderiv_rollVec_single_one (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (rollVec n) v (EuclideanSpace.single 1 1) =
      !₂[Real.cos (cliffordAngle (-(v 2))) * (-Real.sin (2 * π / n * v 1) * (2 * π / n)),
        Real.cos (cliffordAngle (-(v 2))) * (Real.cos (2 * π / n * v 1) * (2 * π / n)), 0, 0] := by
  have hd : DifferentiableAt ℝ (rollVec n) v :=
    ((contDiff_rollVec n).differentiable (by simp)).differentiableAt
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 1 0 ?_
    refine ((((hasDerivAt_scaled_add n (v 1)).cos).congr_deriv (by simp)).const_mul
      (Real.cos (cliffordAngle (-(v 2))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_zero]
  · refine fderiv_single_apply_eq hd 1 1 ?_
    refine ((((hasDerivAt_scaled_add n (v 1)).sin).congr_deriv (by simp)).const_mul
      (Real.cos (cliffordAngle (-(v 2))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_one]
  · refine fderiv_single_apply_eq hd 1 2 ?_
    refine (hasDerivAt_const (0 : ℝ) (rollVec n v 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_two]
  · refine fderiv_single_apply_eq hd 1 3 ?_
    refine (hasDerivAt_const (0 : ℝ) (rollVec n v 3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_three]

/-- The differential of the rolling map along the vertical axis. -/
theorem fderiv_rollVec_single_two (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (rollVec n) v (EuclideanSpace.single 2 1) =
      !₂[-Real.sin (cliffordAngle (-(v 2))) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.cos (2 * π / n * v 1),
        -Real.sin (cliffordAngle (-(v 2))) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.sin (2 * π / n * v 1),
        Real.cos (cliffordAngle (-(v 2))) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.cos (2 * π / n * v 0),
        Real.cos (cliffordAngle (-(v 2))) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.sin (2 * π / n * v 0)] := by
  have hd : DifferentiableAt ℝ (rollVec n) v :=
    ((contDiff_rollVec n).differentiable (by simp)).differentiableAt
  have hc : HasDerivAt (fun t : ℝ => Real.cos (cliffordAngle (-(v 2 + t))))
      (-Real.sin (cliffordAngle (-(v 2))) * (1 / (1 + v 2 ^ 2) / 2)) 0 :=
    (hasDerivAt_cliffordAngle_neg_add (v 2)).cos.congr_deriv (by rw [add_zero])
  have hs : HasDerivAt (fun t : ℝ => Real.sin (cliffordAngle (-(v 2 + t))))
      (Real.cos (cliffordAngle (-(v 2))) * (1 / (1 + v 2 ^ 2) / 2)) 0 :=
    (hasDerivAt_cliffordAngle_neg_add (v 2)).sin.congr_deriv (by rw [add_zero])
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 2 0 ?_
    refine (hc.mul_const (Real.cos (2 * π / n * v 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_zero]
  · refine fderiv_single_apply_eq hd 2 1 ?_
    refine (hc.mul_const (Real.sin (2 * π / n * v 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_one]
  · refine fderiv_single_apply_eq hd 2 2 ?_
    refine (hs.mul_const (Real.cos (2 * π / n * v 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_two]
  · refine fderiv_single_apply_eq hd 2 3 ?_
    refine (hs.mul_const (Real.sin (2 * π / n * v 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [rollVec_three]

/-- The rolling map preserves orientation, for the standard orientations of `ℝ³` and of the
sphere. -/
theorem rollMap_preserves {n : ℕ} (hn : n ≠ 0) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) (rollMap n) := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) (rollMap n) v :=
    (contMDiff_rollMap n).mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hcons : (Fin.cons ((rollMap n v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) (fun j : Fin 3 => fderiv ℝ (fun y =>
          ((rollMap n y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v (EuclideanSpace.single j (1 : ℝ))) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![rollVec n v, fderiv ℝ (rollVec n) v (EuclideanSpace.single 0 1),
        fderiv ℝ (rollVec n) v (EuclideanSpace.single 1 1),
        fderiv ℝ (rollVec n) v (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, det_basisFun_fin_four, fderiv_rollVec_single_zero, fderiv_rollVec_single_one,
    fderiv_rollVec_single_two]
  simp only [rollVec_zero, rollVec_one, rollVec_two, rollVec_three]
  simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hA : (0 : ℝ) < 2 * π / n := by positivity
  have hcf := cos_cliffordAngle_pos (-(v 2))
  have hsf := sin_cliffordAngle_pos (-(v 2))
  have hF : 0 < (1 + v 2 ^ 2)⁻¹ / 2 := by positivity
  have ha := Real.cos_sq_add_sin_sq (2 * π / n * v 0)
  have hb := Real.cos_sq_add_sin_sq (2 * π / n * v 1)
  have hc := Real.cos_sq_add_sin_sq (cliffordAngle (-(v 2)))
  refine lt_of_lt_of_eq (?_ : 0 <
    (Real.cos (cliffordAngle (-(v 2))) * Real.sin (cliffordAngle (-(v 2)))) *
    (Real.cos (2 * π / n * v 0) ^ 2 + Real.sin (2 * π / n * v 0) ^ 2) *
    (Real.cos (2 * π / n * v 1) ^ 2 + Real.sin (2 * π / n * v 1) ^ 2) *
    (Real.cos (cliffordAngle (-(v 2))) ^ 2 + Real.sin (cliffordAngle (-(v 2))) ^ 2) *
    (2 * π / n) * (2 * π / n) * ((1 + v 2 ^ 2)⁻¹ / 2)) (by ring)
  rw [ha, hb, hc]
  simp only [mul_one]
  exact mul_pos (mul_pos (mul_pos (mul_pos hcf hsf) hA) hA) hF

end FloerAnalysis.Grid
