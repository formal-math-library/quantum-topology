/-
A triangle in the plane with one round edge: the quarter of the unit disc.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneTriangle

/-!
# The quarter of the unit disc as a triangle

The map of the disc onto the triangle between the axes and the line through `1` and `i`, followed
by a map that fixes the axes and carries the oblique edge onto the unit circle, is a triangle with
the edges on the real axis, the unit circle and the imaginary axis.  The tangent line of the
round edge turns by a right angle.

## Main results

* `FloerAnalysis.RoundTriangle.roundDisk`: the map, with its values on the three arcs.
* `FloerAnalysis.RoundTriangle.angle_sub`: twice the argument of the tangent of the round edge
  increases by `π`.
* `FloerAnalysis.RoundTriangle.isCornerAngle_*`: the three angles are right angles.
-/

noncomputable section

namespace FloerAnalysis

namespace RoundTriangle

open Complex Metric Set HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open FloerAnalysis.PlaneTriangle
open scoped Real Topology

/-- The coordinates of a map of the plane that fixes the non-negative halves of the axes and
carries the segment from `1` to `i` onto the unit circle. -/
def roundMap (w : ℂ) : ℂ :=
  ⟨Real.sqrt (w.re * (w.re + w.im)), Real.sqrt (w.im * (w.re + w.im))⟩

/-- The map `roundMap` is continuous. -/
theorem continuous_roundMap : Continuous roundMap := by
  refine (Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun w : ℂ => (Real.sqrt (w.re * (w.re + w.im)), Real.sqrt (w.im * (w.re + w.im))))
    (by fun_prop)).congr fun w => ?_
  apply Complex.ext <;> simp [roundMap]

/-- The quarter of the unit disc as a map of the disc. -/
def roundDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  (ContinuousMap.mk roundMap continuous_roundMap).comp triangleDisk

/-- The value of the map at a point of the disc. -/
theorem roundDisk_apply (z : closedBall (0 : ℂ) 1) : roundDisk z = roundMap (triangleMap z) := rfl

/-- The values at the three marked points. -/
theorem roundDisk_corners (z : closedBall (0 : ℂ) 1) :
    ((z : ℂ) = -I → roundDisk z = 0) ∧ ((z : ℂ) = I → roundDisk z = 1) ∧
      ((z : ℂ) = -1 → roundDisk z = I) := by
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [roundDisk_apply, h]
  · rw [h0]
    apply Complex.ext <;> simp [roundMap]
  · rw [h1]
    apply Complex.ext <;> simp [roundMap]
  · rw [hI]
    apply Complex.ext <;> simp [roundMap]

/-- The three arcs go to the real axis, the unit circle and the imaginary axis, the second one
into the closed first quadrant. -/
theorem roundDisk_mem (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → roundDisk z ∈ horizontal) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
        roundDisk z ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ (roundDisk z).re ∧ 0 ≤ (roundDisk z).im) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → roundDisk z ∈ vertical) := by
  refine ⟨fun h => ?_, fun h hi => ?_, fun h hi => ?_⟩
  · rw [roundDisk_apply, triangleMap_right hz h]
    simp [horizontal, roundMap]
  · rw [roundDisk_apply, triangleMap_left hz h, max_eq_left hi, abs_of_nonneg hi]
    refine ⟨?_, Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
    have h1 : (z : ℂ).im ≤ 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hz.le
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply]
    simp only [roundMap, add_sub_cancel, mul_one]
    rw [Real.mul_self_sqrt hi, Real.mul_self_sqrt (by linarith), add_sub_cancel, Real.sqrt_one]
  · rw [roundDisk_apply, triangleMap_left hz h, max_eq_right hi]
    simp [vertical, roundMap]

/-- On the arc from `i` to `-1` twice the argument of the tangent line of the circle. -/
def angle (t : ℝ) : ℝ := π + 2 * (roundDisk (circlePt t)).arg

/-- The image of a point of the arc from `i` to `-1` is on the round edge. -/
theorem roundDisk_circlePt {t : ℝ} (ht : t ∈ Icc (π / 2) π) :
    roundDisk (circlePt t) ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ (roundDisk (circlePt t)).re ∧
      0 ≤ (roundDisk (circlePt t)).im := by
  refine (roundDisk_mem (circlePt t) (norm_circlePt t)).2.1 ?_ ?_
  · rw [re_circlePt]
    exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  · rw [im_circlePt]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2

/-- The angle is continuous on the arc. -/
theorem continuousOn_angle : ContinuousOn angle (Icc (π / 2) π) := by
  refine continuousOn_const.add (continuousOn_const.mul fun t ht => ?_)
  refine ContinuousWithinAt.comp (g := Complex.arg) (t := univ)
    (continuousAt_arg ?_).continuousWithinAt
    (roundDisk.continuous.comp continuous_circlePt).continuousWithinAt (mapsTo_univ _ _)
  obtain ⟨hn, hre, him⟩ := roundDisk_circlePt ht
  rcases hre.lt_or_eq with h | h
  · exact Complex.mem_slitPlane_iff.2 (Or.inl h)
  · refine Complex.mem_slitPlane_iff.2 (Or.inr fun h0 => ?_)
    have : roundDisk (circlePt t) = 0 := Complex.ext h.symm h0
    rw [this] at hn
    simp at hn

/-- The angle increases by `π` along the arc. -/
theorem angle_sub : angle π - angle (π / 2) = π := by
  have h1 : roundDisk (circlePt π) = I :=
    (roundDisk_corners _).2.2 (by rw [coe_circlePt, Complex.exp_pi_mul_I])
  have h2 : roundDisk (circlePt (π / 2)) = 1 := (roundDisk_corners _).2.1 coe_circlePt_pi_div_two
  rw [angle, angle, h1, h2, Complex.arg_I, Complex.arg_one]
  ring

/-- The unit vector `i p` spans the tangent line of the circle at `p` and its square has the
argument `angle`. -/
theorem tangent_round {t : ℝ} (ht : t ∈ Icc (π / 2) π) :
    (∀ τ, IsTangentVector (sphere (0 : ℂ) 1) (roundDisk (circlePt t)) τ ↔
        ∃ r : ℝ, τ = r * (I * roundDisk (circlePt t))) ∧
      (I * roundDisk (circlePt t)) ^ 2 = Complex.exp (angle t * I) := by
  have hn : ‖roundDisk (circlePt t)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (roundDisk_circlePt ht).1
  refine ⟨fun τ => isTangentVector_sphere_iff hn, ?_⟩
  set p := roundDisk (circlePt t) with hp
  have h := Complex.norm_mul_exp_arg_mul_I p
  rw [hn, ofReal_one, one_mul] at h
  rw [angle, ← hp, show ((π + 2 * p.arg : ℝ) : ℂ) * I = (π : ℂ) * I + (2 : ℕ) * (p.arg * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, h]
  linear_combination p ^ 2 * Complex.I_sq

/-- From the real axis to the circle at `1` the angle is a right angle. -/
theorem isCornerAngle_one {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => horizontal) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => (1 : ℂ)) Θ ↔ Θ = π / 2 := by
  rw [isCornerAngle_iff_of (va := 1) (vb := I * 1) (by simp [horizontal])
    (fun τ => isTangentVector_horizontal_iff (by simp [horizontal]))
    (fun τ => isTangentVector_sphere_iff (by simp)) (by simp), mul_one, lineAngle_one_I]

/-- From the imaginary axis to the circle at `i` the angle is a right angle. -/
theorem isCornerAngle_I {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => vertical) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => I) Θ ↔ Θ = π / 2 := by
  rw [isCornerAngle_iff_of (va := I) (vb := 1) (by simp [vertical])
    (fun τ => isTangentVector_vertical_iff (by simp [vertical]))
    (fun τ => (isTangentVector_sphere_iff (by simp)).trans
      ⟨fun ⟨r, h⟩ => ⟨-r, by rw [h, I_mul_I]; simp⟩, fun ⟨r, h⟩ => ⟨-r, by rw [h, I_mul_I]; simp⟩⟩)
    (by simp), lineAngle_I_one]

end RoundTriangle

end FloerAnalysis
