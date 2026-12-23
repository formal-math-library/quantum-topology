/-
Two closed plane curves: the round circle, and the figure-eight with one transversal double point.
-/
import Canon.Lemmas.Knot.StandardCurves

/-!
# The round circle and the plane figure-eight curve

Two raw closed curves `ℝ → EuclideanSpace ℝ (Fin 2)` from which test diagrams are built.

* `Diagram.roundCurve`: the unit circle `t ↦ (cos t, sin t)`, a smooth closed curve with nowhere
  vanishing velocity and without double points.
* `Diagram.kinkCurve`: the curve `t ↦ (sin t, sin t * cos t)`, a smooth closed curve with nowhere
  vanishing velocity.  It passes twice through the origin, at the parameters `0` and `π` modulo
  `2π`, with the velocities `(1, 1)` and `(-1, 1)`, and is injective otherwise.  It is the picture
  of a circle with one kink, and serves as an example of a plane curve with a single crossing.
-/

open scoped ContDiff

noncomputable section

namespace Diagram

/-- The unit circle of the plane, run counterclockwise: `t ↦ (cos t, sin t)`. -/
def roundCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

theorem roundCurve_apply_zero (t : ℝ) : roundCurve t 0 = Real.cos t := rfl

theorem roundCurve_apply_one (t : ℝ) : roundCurve t 1 = Real.sin t := rfl

/-- The round circle is a smooth curve. -/
theorem contDiff_roundCurve : ContDiff ℝ ∞ roundCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

/-- The round circle has period `2π`. -/
theorem periodic_roundCurve : Function.Periodic roundCurve (2 * Real.pi) := by
  intro t
  simp only [roundCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the round circle. -/
theorem hasDerivAt_roundCurve (t : ℝ) :
    HasDerivAt roundCurve (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

/-- The velocity of the round circle vanishes nowhere. -/
theorem deriv_roundCurve_ne_zero (t : ℝ) : deriv roundCurve t ≠ 0 := by
  rw [(hasDerivAt_roundCurve t).deriv]
  intro h0
  have h1 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  have h3 := Real.sin_sq_add_cos_sq t
  rw [h2, neg_eq_zero.1 h1] at h3
  norm_num at h3

/-- The round circle is injective modulo its period. -/
theorem roundCurve_injective {s t : ℝ} (h : roundCurve s = roundCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (congrFun (congrArg WithLp.ofLp h) 0)
    (congrFun (congrArg WithLp.ofLp h) 1)

/-- The plane figure-eight curve `t ↦ (sin t, sin t * cos t)`. -/
def kinkCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.sin t, Real.sin t * Real.cos t]

/-- The velocity of the plane figure-eight curve: `t ↦ (cos t, cos t ^ 2 - sin t ^ 2)`. -/
def kinkVelocity (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t, Real.cos t * Real.cos t - Real.sin t * Real.sin t]

theorem kinkCurve_apply_zero (t : ℝ) : kinkCurve t 0 = Real.sin t := rfl

theorem kinkCurve_apply_one (t : ℝ) : kinkCurve t 1 = Real.sin t * Real.cos t := rfl

theorem kinkVelocity_apply_zero (t : ℝ) : kinkVelocity t 0 = Real.cos t := rfl

theorem kinkVelocity_apply_one (t : ℝ) :
    kinkVelocity t 1 = Real.cos t * Real.cos t - Real.sin t * Real.sin t := rfl

/-- The plane figure-eight curve is smooth. -/
theorem contDiff_kinkCurve : ContDiff ℝ ∞ kinkCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_sin.mul Real.contDiff_cos

/-- The plane figure-eight curve has period `2π`. -/
theorem periodic_kinkCurve : Function.Periodic kinkCurve (2 * Real.pi) := by
  intro t
  simp only [kinkCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the plane figure-eight curve. -/
theorem hasDerivAt_kinkCurve (t : ℝ) : HasDerivAt kinkCurve (kinkVelocity t) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · have h := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
    have e : Real.cos t * Real.cos t + Real.sin t * -Real.sin t =
        Real.cos t * Real.cos t - Real.sin t * Real.sin t := by ring
    rw [e] at h
    exact h

/-- The derivative of the plane figure-eight curve is `kinkVelocity`. -/
theorem deriv_kinkCurve (t : ℝ) : deriv kinkCurve t = kinkVelocity t :=
  (hasDerivAt_kinkCurve t).deriv

/-- The velocity of the plane figure-eight curve vanishes nowhere. -/
theorem kinkVelocity_ne_zero (t : ℝ) : kinkVelocity t ≠ 0 := by
  intro h0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos t * Real.cos t - Real.sin t * Real.sin t = 0 :=
    congrFun (congrArg WithLp.ofLp h0) 1
  have h3 := Real.sin_sq_add_cos_sq t
  rw [h1] at h2 h3
  nlinarith

/-- The derivative of the plane figure-eight curve vanishes nowhere. -/
theorem deriv_kinkCurve_ne_zero (t : ℝ) : deriv kinkCurve t ≠ 0 := by
  rw [deriv_kinkCurve]
  exact kinkVelocity_ne_zero t

/-- The plane figure-eight curve passes through the origin exactly at the zeros of the sine. -/
theorem kinkCurve_eq_zero_iff (t : ℝ) : kinkCurve t = 0 ↔ Real.sin t = 0 := by
  constructor
  · intro h
    exact congrFun (congrArg WithLp.ofLp h) 0
  · intro h
    ext i
    fin_cases i
    · exact h
    · show Real.sin t * Real.cos t = 0
      rw [h, zero_mul]

/-- Two parameters of the plane figure-eight curve have the same image exactly when they differ by
a multiple of `2π` or both give the origin. -/
theorem kinkCurve_eq_iff (s t : ℝ) :
    kinkCurve s = kinkCurve t ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨ (Real.sin s = 0 ∧ Real.sin t = 0) := by
  constructor
  · intro h
    have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.sin s * Real.cos s = Real.sin t * Real.cos t :=
      congrFun (congrArg WithLp.ofLp h) 1
    by_cases hs : Real.sin s = 0
    · exact Or.inr ⟨hs, h0 ▸ hs⟩
    · left
      have hc : Real.cos s = Real.cos t := by
        rw [← h0] at h1
        exact mul_left_cancel₀ hs h1
      exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc h0
  · rintro (⟨k, hk⟩ | ⟨hs, ht⟩)
    · have hs : s = t + k * (2 * Real.pi) := le_antisymm (sub_le_iff_le_add'.1 hk.le)
        (le_sub_iff_add_le'.1 hk.ge)
      rw [hs]
      exact periodic_kinkCurve.int_mul k t
    · rw [(kinkCurve_eq_zero_iff s).2 hs, (kinkCurve_eq_zero_iff t).2 ht]

/-- At a zero of the sine the cosine is `1` or `-1`. -/
theorem cos_eq_one_or_neg_one_of_sin_eq_zero {t : ℝ} (h : Real.sin t = 0) :
    Real.cos t = 1 ∨ Real.cos t = -1 := by
  have h3 := Real.sin_sq_add_cos_sq t
  rw [h] at h3
  have h4 : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact Or.inl (sub_eq_zero.1 h5)
  · exact Or.inr (add_eq_zero_iff_eq_neg.1 h5)

/-- Two zeros of the sine that do not differ by a multiple of `2π` have opposite cosines. -/
theorem cos_eq_neg_cos_of_sin_eq_zero {s t : ℝ} (hs : Real.sin s = 0) (ht : Real.sin t = 0)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) : Real.cos s = -Real.cos t := by
  rcases cos_eq_one_or_neg_one_of_sin_eq_zero hs with h1 | h1 <;>
    rcases cos_eq_one_or_neg_one_of_sin_eq_zero ht with h2 | h2
  · exact absurd (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (h1.trans h2.symm) (hs.trans ht.symm)) hne
  · rw [h1, h2, neg_neg]
  · rw [h1, h2]
  · exact absurd (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (h1.trans h2.symm) (hs.trans ht.symm)) hne

/-- The two branches of the plane figure-eight curve through the origin: two parameters with the
same image that do not differ by a multiple of `2π` are zeros of the sine with opposite cosines,
each `1` or `-1`. -/
theorem kinkCurve_double_point {s t : ℝ} (h : kinkCurve s = kinkCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Real.sin s = 0 ∧ Real.sin t = 0 ∧ Real.cos s = -Real.cos t ∧
      (Real.cos s = 1 ∨ Real.cos s = -1) := by
  rcases (kinkCurve_eq_iff s t).1 h with h1 | ⟨hs, ht⟩
  · exact absurd h1 hne
  · exact ⟨hs, ht, cos_eq_neg_cos_of_sin_eq_zero hs ht hne, cos_eq_one_or_neg_one_of_sin_eq_zero hs⟩

/-- At the origin the velocities of the two branches of the plane figure-eight curve span the
plane: the determinant of the velocity at `s` and the velocity at `t` is `2 * cos s`. -/
theorem kinkVelocity_det {s t : ℝ} (hs : Real.sin s = 0) (ht : Real.sin t = 0)
    (hc : Real.cos s = -Real.cos t) :
    kinkVelocity s 0 * kinkVelocity t 1 - kinkVelocity s 1 * kinkVelocity t 0 =
      2 * Real.cos s := by
  have h3 := Real.sin_sq_add_cos_sq t
  rw [ht] at h3
  have h4 : Real.cos t * Real.cos t = 1 := by nlinarith
  simp only [kinkVelocity_apply_zero, kinkVelocity_apply_one, hs, ht, hc]
  linear_combination (-2 * Real.cos t) * h4

end Diagram
