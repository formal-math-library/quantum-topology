/-
The circle with two inner loops: a plane diagram with two crossings whose code has no relabelling
that reverses its direction.
-/
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsNatural

/-!
# The circle with two inner loops

The codes of the round circle, of the figure-eight curve and of the trefoil all have a relabelling
that reverses the direction of every dart, so on these diagrams a code is marked with both of its
directions.  This file gives a plane diagram on which the direction of the code is forced.

* `Diagram.twoLoopCurve`: the curve `t ↦ (cos t + cos 3t / 2, sin t + sin 3t / 2)`, a closed curve
  with two inner loops.  It passes twice through the point `(0, √3/2)`, at the parameters `π / 3`
  and `2π / 3`, and twice through `(0, -√3/2)`, at the parameters `4π / 3` and `5π / 3`, and is
  injective otherwise.
* `Diagram.Example.twoLoopPlane`: the plane diagram of this curve in which the second passage
  through each crossing, the one that closes the loop, passes over.
* `Diagram.Example.twoLoopCode`, `Diagram.Example.twoLoopCodeOrientation`: the code with two
  crossings of this diagram and the direction in which the curve runs.

## Main results

* `Diagram.Example.presents_twoLoopCode`: the directed code is the code of the diagram.
* `Diagram.Example.not_presents_twoLoopCode_reverse`: the code with every dart reversed is not the
  code of the diagram; it is the code of the diagram run through backwards
  (`Diagram.Example.presents_twoLoopCode_reverse`).
-/

open scoped ContDiff

open Set

noncomputable section

namespace Diagram

/-! ### The curve -/

/-- The closed plane curve `t ↦ (cos t + cos 3t / 2, sin t + sin 3t / 2)`: a circle with two inner
loops. -/
def twoLoopCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t + Real.cos (3 * t) / 2, Real.sin t + Real.sin (3 * t) / 2]

/-- The velocity of the circle with two inner loops:
`t ↦ (-sin t - 3 sin 3t / 2, cos t + 3 cos 3t / 2)`. -/
def twoLoopVelocity (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin t - 3 * Real.sin (3 * t) / 2, Real.cos t + 3 * Real.cos (3 * t) / 2]

/-- The circle with two inner loops is a smooth curve. -/
theorem contDiff_twoLoopCurve : ContDiff ℝ ∞ twoLoopCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.add
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 2)
  · exact Real.contDiff_sin.add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2)

/-- The circle with two inner loops has period `2π`. -/
theorem periodic_twoLoopCurve : Function.Periodic twoLoopCurve (2 * Real.pi) := by
  intro t
  have e : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [twoLoopCurve, e, Real.cos_add_two_pi, Real.sin_add_two_pi,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The velocity of the circle with two inner loops. -/
theorem hasDerivAt_twoLoopCurve (t : ℝ) : HasDerivAt twoLoopCurve (twoLoopVelocity t) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  have h3 : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  fin_cases i
  · have h := (Real.hasDerivAt_cos t).add (((Real.hasDerivAt_cos (3 * t)).comp t h3).div_const 2)
    have e : -Real.sin t + -Real.sin (3 * t) * 3 / 2 = -Real.sin t - 3 * Real.sin (3 * t) / 2 := by
      ring
    rw [e] at h
    exact h
  · have h := (Real.hasDerivAt_sin t).add (((Real.hasDerivAt_sin (3 * t)).comp t h3).div_const 2)
    have e : Real.cos t + Real.cos (3 * t) * 3 / 2 = Real.cos t + 3 * Real.cos (3 * t) / 2 := by
      ring
    rw [e] at h
    exact h

/-- The derivative of the circle with two inner loops is `twoLoopVelocity`. -/
theorem deriv_twoLoopCurve (t : ℝ) : deriv twoLoopCurve t = twoLoopVelocity t :=
  (hasDerivAt_twoLoopCurve t).deriv

/-- The velocity of the circle with two inner loops vanishes nowhere: its two summands have the
lengths `1` and `3/2`. -/
theorem twoLoopVelocity_ne_zero (t : ℝ) : twoLoopVelocity t ≠ 0 := by
  intro h0
  have h1 : -Real.sin t - 3 * Real.sin (3 * t) / 2 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos t + 3 * Real.cos (3 * t) / 2 = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  have h3 := Real.sin_sq_add_cos_sq t
  have h4 := Real.sin_sq_add_cos_sq (3 * t)
  have h5 : Real.sin t = -(3 * Real.sin (3 * t) / 2) := by linarith
  have h6 : Real.cos t = -(3 * Real.cos (3 * t) / 2) := by linarith
  rw [h5, h6] at h3
  nlinarith

/-- The derivative of the circle with two inner loops vanishes nowhere. -/
theorem deriv_twoLoopCurve_ne_zero (t : ℝ) : deriv twoLoopCurve t ≠ 0 := by
  rw [deriv_twoLoopCurve]
  exact twoLoopVelocity_ne_zero t

/-! ### Double points -/

/-- If the parameters `m + d` and `m - d` have the same image, then `sin d = 0`, or `cos m = 0` and
`sin d ^ 2 = 1 / 4`. -/
theorem twoLoopCurve_eq_add_sub {m d : ℝ}
    (hx : Real.cos (m + d) + Real.cos (3 * (m + d)) / 2 =
      Real.cos (m - d) + Real.cos (3 * (m - d)) / 2)
    (hy : Real.sin (m + d) + Real.sin (3 * (m + d)) / 2 =
      Real.sin (m - d) + Real.sin (3 * (m - d)) / 2) :
    Real.sin d = 0 ∨ (Real.cos m = 0 ∧ Real.sin d ^ 2 = 1 / 4) := by
  have hm := Real.sin_sq_add_cos_sq m
  have hd := Real.sin_sq_add_cos_sq d
  have e1 : (m + d + (m - d)) / 2 = m := by ring
  have e2 : (m + d - (m - d)) / 2 = d := by ring
  have e3 : (3 * (m + d) + 3 * (m - d)) / 2 = 3 * m := by ring
  have e4 : (3 * (m + d) - 3 * (m - d)) / 2 = 3 * d := by ring
  have c1 := Real.cos_sub_cos (m + d) (m - d)
  have c3 := Real.cos_sub_cos (3 * (m + d)) (3 * (m - d))
  have s1 := Real.sin_sub_sin (m + d) (m - d)
  have s3 := Real.sin_sub_sin (3 * (m + d)) (3 * (m - d))
  rw [e1, e2] at c1 s1
  rw [e3, e4] at c3 s3
  rw [Real.sin_three_mul, Real.sin_three_mul] at c3
  have s3' : Real.sin (3 * (m + d)) - Real.sin (3 * (m - d)) =
      2 * (3 * Real.sin d - 4 * Real.sin d ^ 3) * (4 * Real.cos m ^ 3 - 3 * Real.cos m) := by
    rw [s3, Real.sin_three_mul, Real.cos_three_mul]
  have hA : Real.sin m * Real.sin d *
      (2 + (4 * Real.cos m ^ 2 - 1) * (3 - 4 * Real.sin d ^ 2)) = 0 := by
    have h0 : Real.cos (m + d) - Real.cos (m - d) +
        (Real.cos (3 * (m + d)) - Real.cos (3 * (m - d))) / 2 = 0 := by linarith
    rw [c1, c3] at h0
    have h4 : Real.cos m ^ 2 = 1 - Real.sin m ^ 2 := by linarith
    rw [h4]
    linear_combination -h0
  have hB : Real.cos m * Real.sin d *
      (2 + (4 * Real.cos m ^ 2 - 3) * (3 - 4 * Real.sin d ^ 2)) = 0 := by
    have h0 : Real.sin (m + d) - Real.sin (m - d) +
        (Real.sin (3 * (m + d)) - Real.sin (3 * (m - d))) / 2 = 0 := by linarith
    rw [s1, s3'] at h0
    linear_combination h0
  by_cases hsd : Real.sin d = 0
  · exact Or.inl hsd
  right
  have hA' : Real.sin m * (2 + (4 * Real.cos m ^ 2 - 1) * (3 - 4 * Real.sin d ^ 2)) = 0 := by
    have : Real.sin d * (Real.sin m *
        (2 + (4 * Real.cos m ^ 2 - 1) * (3 - 4 * Real.sin d ^ 2))) = 0 := by
      linear_combination hA
    exact (mul_eq_zero.1 this).resolve_left hsd
  have hB' : Real.cos m * (2 + (4 * Real.cos m ^ 2 - 3) * (3 - 4 * Real.sin d ^ 2)) = 0 := by
    have : Real.sin d * (Real.cos m *
        (2 + (4 * Real.cos m ^ 2 - 3) * (3 - 4 * Real.sin d ^ 2))) = 0 := by
      linear_combination hB
    exact (mul_eq_zero.1 this).resolve_left hsd
  have hd1 : Real.sin d ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos d)]
  rcases mul_eq_zero.1 hB' with hc | hB''
  · refine ⟨hc, ?_⟩
    have hs : Real.sin m ≠ 0 := by
      intro h
      rw [h, hc] at hm
      norm_num at hm
    have h := (mul_eq_zero.1 hA').resolve_left hs
    rw [hc] at h
    linarith
  · exfalso
    rcases mul_eq_zero.1 hA' with hs | hA''
    · have hc2 : Real.cos m ^ 2 = 1 := by rw [hs] at hm; linarith
      rw [hc2] at hB''
      linarith
    · have : 2 * (3 - 4 * Real.sin d ^ 2) = 0 := by linear_combination hA'' - hB''
      have h3 : 3 - 4 * Real.sin d ^ 2 = 0 := by linarith
      rw [h3] at hA''
      norm_num at hA''

/-- Two parameters of `twoLoopCurve` with the same image which are different points of the circle
are parameters of a crossing: the cosine of the double of each is `-1/2`, and the two parameters
have the same sine and opposite cosines. -/
theorem twoLoopCurve_double_point {s t : ℝ} (h : twoLoopCurve s = twoLoopCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Real.cos (2 * s) = -1 / 2 ∧ Real.cos (2 * t) = -1 / 2 ∧ Real.sin s = Real.sin t ∧
      Real.cos s = -Real.cos t := by
  obtain ⟨m, d, rfl, rfl⟩ : ∃ m d : ℝ, s = m + d ∧ t = m - d :=
    ⟨(s + t) / 2, (s - t) / 2, by ring, by ring⟩
  have hx : Real.cos (m + d) + Real.cos (3 * (m + d)) / 2 =
      Real.cos (m - d) + Real.cos (3 * (m - d)) / 2 := congrFun (congrArg WithLp.ofLp h) 0
  have hy : Real.sin (m + d) + Real.sin (3 * (m + d)) / 2 =
      Real.sin (m - d) + Real.sin (3 * (m - d)) / 2 := congrFun (congrArg WithLp.ofLp h) 1
  have hm := Real.sin_sq_add_cos_sq m
  rcases twoLoopCurve_eq_add_sub hx hy with h0 | ⟨hc, hs⟩
  · exfalso
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    exact hne ⟨n, by rw [← hn]; ring⟩
  · have hsm : Real.sin m ^ 2 = 1 := by rw [hc] at hm; linarith
    rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_add, Real.cos_sub, Real.sin_add,
      Real.sin_sub, hc]
    refine ⟨?_, ?_, by ring, by ring⟩
    · linear_combination (2 * Real.sin d ^ 2) * hsm + 2 * hs
    · linear_combination (2 * Real.sin d ^ 2) * hsm + 2 * hs

/-- At a parameter of a crossing the squares of the cosine and of the sine are `1/4` and `3/4`. -/
theorem twoLoop_sq {t : ℝ} (h : Real.cos (2 * t) = -1 / 2) :
    Real.cos t ^ 2 = 1 / 4 ∧ Real.sin t ^ 2 = 3 / 4 := by
  have h1 := Real.sin_sq_add_cos_sq t
  rw [Real.cos_two_mul] at h
  constructor <;> linarith

/-- At a parameter of a crossing, `cos 3t = -2 cos t` and `sin 3t = 0`. -/
theorem twoLoop_three_mul {t : ℝ} (h : Real.cos (2 * t) = -1 / 2) :
    Real.cos (3 * t) = -2 * Real.cos t ∧ Real.sin (3 * t) = 0 := by
  obtain ⟨h1, h2⟩ := twoLoop_sq h
  rw [Real.cos_three_mul, Real.sin_three_mul]
  constructor
  · linear_combination (4 * Real.cos t) * h1
  · linear_combination (-4 * Real.sin t) * h2

/-- The crossings of `twoLoopCurve` lie on the second axis: at a parameter of a crossing the point
is `(0, sin t)`. -/
theorem twoLoopCurve_eq_of_cos {t : ℝ} (h : Real.cos (2 * t) = -1 / 2) :
    twoLoopCurve t = !₂[0, Real.sin t] := by
  obtain ⟨h1, h2⟩ := twoLoop_three_mul h
  ext i
  fin_cases i
  · show Real.cos t + Real.cos (3 * t) / 2 = 0
    rw [h1]
    ring
  · show Real.sin t + Real.sin (3 * t) / 2 = Real.sin t
    rw [h2]
    ring

/-- The velocity at a parameter of a crossing is `(-sin t, -2 cos t)`. -/
theorem twoLoopVelocity_eq_of_cos {t : ℝ} (h : Real.cos (2 * t) = -1 / 2) :
    twoLoopVelocity t = !₂[-Real.sin t, -2 * Real.cos t] := by
  obtain ⟨h1, h2⟩ := twoLoop_three_mul h
  ext i
  fin_cases i
  · show -Real.sin t - 3 * Real.sin (3 * t) / 2 = -Real.sin t
    rw [h2]
    ring
  · show Real.cos t + 3 * Real.cos (3 * t) / 2 = -2 * Real.cos t
    rw [h1]
    ring

/-- The curve passes through each crossing a second time, at the parameter `π - t`. -/
theorem twoLoopCurve_pi_sub {t : ℝ} (h : Real.cos (2 * t) = -1 / 2) :
    twoLoopCurve (Real.pi - t) = twoLoopCurve t := by
  have h' : Real.cos (2 * (Real.pi - t)) = -1 / 2 := by
    have e : 2 * (Real.pi - t) = 2 * Real.pi - 2 * t := by ring
    rw [e, Real.cos_two_pi_sub, h]
  rw [twoLoopCurve_eq_of_cos h, twoLoopCurve_eq_of_cos h', Real.sin_pi_sub]

/-- The parameters `t` and `π - t` of a crossing are different points of the circle. -/
theorem twoLoop_not_sameParam {t : ℝ} (h : Real.cos (2 * t) = -1 / 2) :
    ¬ ∃ k : ℤ, t - (Real.pi - t) = k * (2 * Real.pi) := by
  rintro ⟨k, hk⟩
  have e : 2 * t = Real.pi + k * (2 * Real.pi) := by linarith
  rw [e, Real.cos_add_int_mul_two_pi, Real.cos_pi] at h
  norm_num at h

/-- The determinant of the velocities at the two parameters of a crossing is `2 sin 2t`. -/
theorem twoLoopVelocity_det {s t : ℝ} (h : twoLoopCurve s = twoLoopCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    planeDet (twoLoopVelocity s) (twoLoopVelocity t) = 2 * Real.sin (2 * t) := by
  obtain ⟨hs, ht, h1, h2⟩ := twoLoopCurve_double_point h hne
  rw [twoLoopVelocity_eq_of_cos hs, twoLoopVelocity_eq_of_cos ht, Real.sin_two_mul, h1, h2]
  simp only [planeDet]
  show -Real.sin t * (-2 * Real.cos t) - -2 * -Real.cos t * -Real.sin t =
    2 * (2 * Real.sin t * Real.cos t)
  ring

/-- At the two parameters of a crossing the sines of the doubles are opposite and nonzero. -/
theorem twoLoop_sin_two_mul {s t : ℝ} (h : twoLoopCurve s = twoLoopCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Real.sin (2 * s) = -Real.sin (2 * t) ∧ Real.sin (2 * t) ^ 2 = 3 / 4 := by
  obtain ⟨-, ht, h1, h2⟩ := twoLoopCurve_double_point h hne
  obtain ⟨h3, h4⟩ := twoLoop_sq ht
  rw [Real.sin_two_mul, Real.sin_two_mul, h1, h2]
  refine ⟨by ring, ?_⟩
  have : (2 * Real.sin t * Real.cos t) ^ 2 = 4 * Real.sin t ^ 2 * Real.cos t ^ 2 := by ring
  rw [this, h3, h4]
  norm_num

/-! ### Values of the cosine and the sine of a double -/

/-- The cosine of `2π / 3`. -/
theorem cos_two_mul_pi_div_three : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
  rw [Real.cos_two_mul, Real.cos_pi_div_three]
  norm_num

/-- The sine of `2π / 3`. -/
theorem sin_two_mul_pi_div_three : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
  rw [Real.sin_two_mul, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

/-- Adding `π` to a parameter does not change the cosine of its double. -/
theorem cos_two_mul_add_pi (t : ℝ) : Real.cos (2 * (t + Real.pi)) = Real.cos (2 * t) := by
  have e : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  rw [e, Real.cos_add_two_pi]

/-- Adding `π` to a parameter does not change the sine of its double. -/
theorem sin_two_mul_add_pi (t : ℝ) : Real.sin (2 * (t + Real.pi)) = Real.sin (2 * t) := by
  have e : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  rw [e, Real.sin_add_two_pi]

/-- The parameters `t` and `π - t` have the same cosine of the double. -/
theorem cos_two_mul_pi_sub (t : ℝ) : Real.cos (2 * (Real.pi - t)) = Real.cos (2 * t) := by
  have e : 2 * (Real.pi - t) = 2 * Real.pi - 2 * t := by ring
  rw [e, Real.cos_two_pi_sub]

/-- The parameters `t` and `π - t` have opposite sines of the double. -/
theorem sin_two_mul_pi_sub (t : ℝ) : Real.sin (2 * (Real.pi - t)) = -Real.sin (2 * t) := by
  have e : 2 * (Real.pi - t) = 2 * Real.pi - 2 * t := by ring
  rw [e, Real.sin_two_pi_sub]

/-- For `|x| < π / 3` the cosine of `2x` is larger than `-1/2`. -/
theorem neg_half_lt_cos_two_mul {x : ℝ} (h : |x| < Real.pi / 3) :
    -1 / 2 < Real.cos (2 * x) := by
  rw [← Real.cos_abs, ← cos_two_mul_pi_div_three]
  have h1 : |2 * x| = 2 * |x| := by rw [abs_mul, abs_two]
  rw [h1]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    (by linarith)

/-- For `|x| < π / 6` the cosine of `2 (x + π / 2)` is smaller than `-1/2`. -/
theorem cos_two_mul_lt_neg_half {x : ℝ} (h : |x| < Real.pi / 6) :
    Real.cos (2 * (x + Real.pi / 2)) < -1 / 2 := by
  have e : 2 * (x + Real.pi / 2) = 2 * x + Real.pi := by ring
  rw [e, Real.cos_add_pi]
  have h2 : Real.cos (Real.pi / 3) < Real.cos (2 * x) := by
    rw [← Real.cos_abs (2 * x)]
    have h1 : |2 * x| = 2 * |x| := by rw [abs_mul, abs_two]
    rw [h1]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  rw [Real.cos_pi_div_three] at h2
  linarith

namespace Example

/-! ### The plane diagram -/

/-- The circle with two inner loops as a plane diagram with one component and two crossings, at
the points `(0, √3/2)` and `(0, -√3/2)`; at each crossing the branch that closes the loop, the
second passage of the curve, passes over. -/
def twoLoopPlane : PlaneDiagram 1 where
  toFun _ := twoLoopCurve
  contDiff' _ := contDiff_twoLoopCurve
  periodic' _ := periodic_twoLoopCurve
  deriv_ne_zero' _ := deriv_twoLoopCurve_ne_zero
  transversal' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [deriv_twoLoopCurve, deriv_twoLoopCurve, twoLoopVelocity_det h hne']
    have h1 := (twoLoop_sin_two_mul h hne').2
    intro h0
    have h2 : Real.sin (2 * t) = 0 := by linarith
    rw [h2] at h1
    norm_num at h1
  no_triple' i j k s t u h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    have h1' : ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun hk => h1 ⟨Subsingleton.elim i j, hk⟩
    have h2' : ¬ ∃ m : ℤ, t - u = m * (2 * Real.pi) := fun hk => h2 ⟨Subsingleton.elim j k, hk⟩
    have h3' : ¬ ∃ m : ℤ, s - u = m * (2 * Real.pi) := fun hk => h3 ⟨Subsingleton.elim i k, hk⟩
    obtain ⟨a1, a2⟩ := twoLoop_sin_two_mul h h1'
    obtain ⟨b1, -⟩ := twoLoop_sin_two_mul h' h2'
    obtain ⟨c1, -⟩ := twoLoop_sin_two_mul (h.trans h') h3'
    have h0 : Real.sin (2 * t) = 0 := by linarith
    rw [h0] at a2
    norm_num at a2
  IsOver _ t := Real.cos (2 * t) = -1 / 2 ∧ Real.sin (2 * t) < 0
  isOver_periodic' _ t := by
    have e : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  isOver_crossing' i s h :=
    ⟨i, Real.pi - s, (twoLoopCurve_pi_sub h.1).symm, fun hk => twoLoop_not_sameParam h.1 hk.2⟩
  isOver_xor' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨hs, ht, -, -⟩ := twoLoopCurve_double_point h hne'
    obtain ⟨a1, a2⟩ := twoLoop_sin_two_mul h hne'
    constructor
    · rintro ⟨-, h1⟩ ⟨-, h2⟩
      linarith
    · intro h2
      refine ⟨hs, ?_⟩
      have h3 : ¬ Real.sin (2 * t) < 0 := fun h3 => h2 ⟨ht, h3⟩
      have h4 : Real.sin (2 * t) ≠ 0 := by
        intro h0
        rw [h0] at a2
        norm_num at a2
      have h5 : 0 < Real.sin (2 * t) := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h4)
      linarith

/-- The overcrossings of the diagram. -/
theorem twoLoopPlane_isOver_iff (i : Fin 1) (t : ℝ) :
    twoLoopPlane.IsOver i t ↔ Real.cos (2 * t) = -1 / 2 ∧ Real.sin (2 * t) < 0 := Iff.rfl

/-- A point of the diagram is a crossing exactly when the cosine of the double of its parameter
is `-1/2`. -/
theorem twoLoopPlane_mem_crossings_iff (i : Fin 1) (t : ℝ) :
    twoLoopPlane i t ∈ twoLoopPlane.crossings ↔ Real.cos (2 * t) = -1 / 2 := by
  constructor
  · rintro ⟨j, k, s, u, h1, h2, hne⟩
    have hsu : ¬ ∃ m : ℤ, s - u = m * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim j k, hk⟩
    by_cases hts : ∃ m : ℤ, t - s = m * (2 * Real.pi)
    · have htu : ¬ ∃ m : ℤ, t - u = m * (2 * Real.pi) := by
        rintro ⟨m, hm⟩
        obtain ⟨m', hm'⟩ := hts
        exact hsu ⟨m - m', by push_cast; linarith⟩
      exact (twoLoopCurve_double_point (h2.symm : twoLoopCurve t = twoLoopCurve u) htu).1
    · exact (twoLoopCurve_double_point (h1.symm : twoLoopCurve t = twoLoopCurve s) hts).1
  · intro h
    exact ⟨i, i, t, Real.pi - t, rfl, twoLoopCurve_pi_sub h,
      fun hk => twoLoop_not_sameParam h hk.2⟩

/-! ### The code -/

/-- The arcs of the circle with two inner loops: a loop at each crossing, joining the darts `0` and
`1`, and two arcs from one crossing to the other. -/
def twoLoopEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (1, 2)
  | (1, 0) => (1, 1)
  | (1, 1) => (1, 0)
  | (1, 2) => (0, 3)
  | (1, 3) => (0, 2)

instance : Fact (Diagram.IsPlanarPairing twoLoopEdge) := ⟨by decide⟩

/-- `twoLoopEdge` exchanges the two ends of every arc. -/
theorem twoLoopEdge_edge : ∀ d, twoLoopEdge (twoLoopEdge d) = d := by decide

/-- The two ends of an arc of `twoLoopEdge` are different darts. -/
theorem twoLoopEdge_ne : ∀ d, twoLoopEdge d ≠ d := by decide

/-- The code with two crossings of the circle with two inner loops; at both crossings the strand
through the darts `1`, `3` passes over. -/
def twoLoopCode : PD :=
  ⟨2, twoLoopEdge, twoLoopEdge_edge, twoLoopEdge_ne, PD.overOfOdd (fun _ => true),
    PD.overOfOdd_rot _, 0⟩

/-- Each arc of the code has exactly one end among the darts `0` and `3`. -/
theorem twoLoopOut_edge : ∀ d : Fin 2 × ZMod 4,
    decide ((twoLoopEdge d).2 = 0 ∨ (twoLoopEdge d).2 = 3) = !decide (d.2 = 0 ∨ d.2 = 3) := by
  decide

/-- Each strand through a crossing has exactly one end among the darts `0` and `3`. -/
theorem twoLoopOut_opp : ∀ d : Fin 2 × ZMod 4,
    decide (d.2 + 2 = 0 ∨ d.2 + 2 = 3) = !decide (d.2 = 0 ∨ d.2 = 3) := by
  decide

/-- The orientation of the code in which the curve runs out of each crossing along the darts `0`
and `3`, and arrives along the darts `1` and `2`: out of a crossing into its loop, back to the
crossing, and on to the other crossing. -/
def twoLoopCodeOrientation : twoLoopCode.Orientation where
  out d := decide (d.2 = 0 ∨ d.2 = 3)
  out_edge := twoLoopOut_edge
  out_opp := twoLoopOut_opp
  loopDir i := i.elim0

/-- The code has no relabelling that reverses the direction of every dart. -/
theorem twoLoopCode_no_reversal :
    ¬ ∃ (e : Fin 2 ≃ Fin 2) (r : Fin 2 → ZMod 4),
      (∀ c i, twoLoopEdge (e c, i + r c) =
        (e (twoLoopEdge (c, i)).1, (twoLoopEdge (c, i)).2 + r (twoLoopEdge (c, i)).1)) ∧
      ∀ c i, (!decide (i + r c = 0 ∨ i + r c = 3)) = decide (i = 0 ∨ i = 3) := by
  decide

/-- Parameters for the darts of the code on the diagram: at the first crossing the darts `0`, `2`
sit at the parameter `π / 3` and the darts `1`, `3` at `π - π / 3`; at the second crossing the
darts `0`, `2` sit at `π / 3 + π` and the darts `1`, `3` at `π - (π / 3 + π)`. -/
def twoLoopPar : Fin 2 × ZMod 4 → ℝ
  | (0, 0) => Real.pi / 3
  | (0, 1) => Real.pi - Real.pi / 3
  | (0, 2) => Real.pi / 3
  | (0, 3) => Real.pi - Real.pi / 3
  | (1, 0) => Real.pi / 3 + Real.pi
  | (1, 1) => Real.pi - (Real.pi / 3 + Real.pi)
  | (1, 2) => Real.pi / 3 + Real.pi
  | (1, 3) => Real.pi - (Real.pi / 3 + Real.pi)

/-- The parameter of the first passage through a crossing: `π / 3` and `π / 3 + π`. -/
def twoLoopFirst (c : Fin 2) : ℝ := twoLoopPar (c, 0)

/-- The darts `0` of the crossings sit at the first passages. -/
theorem twoLoopPar_even (c : Fin 2) : twoLoopPar (c, 0) = twoLoopFirst c := rfl

/-- The darts `1` of the crossings sit at the second passages. -/
theorem twoLoopPar_odd (c : Fin 2) : twoLoopPar (c, 1) = Real.pi - twoLoopFirst c := by
  fin_cases c <;> rfl

/-- Opposite darts sit at the same parameter. -/
theorem twoLoopPar_opp (d : Fin 2 × ZMod 4) : twoLoopPar (d.1, d.2 + 2) = twoLoopPar d := by
  obtain ⟨c, i⟩ := d
  fin_cases c <;> fin_cases i <;> rfl

/-- The first passages are parameters of crossings. -/
theorem cos_two_mul_twoLoopFirst (c : Fin 2) : Real.cos (2 * twoLoopFirst c) = -1 / 2 := by
  fin_cases c
  · exact cos_two_mul_pi_div_three
  · exact (cos_two_mul_add_pi _).trans cos_two_mul_pi_div_three

/-- At the first passage through a crossing the sine of the double of the parameter is
positive. -/
theorem sin_two_mul_twoLoopFirst (c : Fin 2) : Real.sin (2 * twoLoopFirst c) = Real.sqrt 3 / 2 := by
  fin_cases c
  · exact sin_two_mul_pi_div_three
  · exact (sin_two_mul_add_pi _).trans sin_two_mul_pi_div_three

/-! ### The code on the diagram -/

/-- The two passages of the curve through a crossing. -/
theorem twoLoopPlane_first_eq (c : Fin 2) :
    twoLoopPlane 0 (twoLoopPar (c, 0)) = twoLoopPlane 0 (twoLoopPar (c, 1)) := by
  rw [twoLoopPar_odd, twoLoopPar_even]
  exact (twoLoopCurve_pi_sub (cos_two_mul_twoLoopFirst c)).symm

/-- The two passages through a crossing are different points of the circle. -/
theorem not_sameParam_twoLoopPar (c : Fin 2) :
    ¬ SameParam (0 : Fin 1) 0 (twoLoopPar (c, 0)) (twoLoopPar (c, 1)) := by
  rw [twoLoopPar_odd, twoLoopPar_even]
  exact fun hk => twoLoop_not_sameParam (cos_two_mul_twoLoopFirst c) hk.2

/-- At each crossing the second passage is the overcrossing. -/
theorem twoLoopPlane_isOver_odd (c : Fin 2) : twoLoopPlane.IsOver 0 (twoLoopPar (c, 1)) := by
  rw [twoLoopPar_odd, twoLoopPlane_isOver_iff, cos_two_mul_pi_sub, sin_two_mul_pi_sub,
    cos_two_mul_twoLoopFirst, sin_two_mul_twoLoopFirst]
  exact ⟨rfl, by linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]⟩

/-- The velocities at the first and at the second passage through a crossing, in this order, form
a negative pair. -/
theorem planeDet_deriv_twoLoopPlane (c : Fin 2) :
    planeDet (deriv (twoLoopPlane 0) (twoLoopPar (c, 0)))
      (deriv (twoLoopPlane 0) (twoLoopPar (c, 1))) = -Real.sqrt 3 := by
  show planeDet (deriv twoLoopCurve (twoLoopPar (c, 0))) (deriv twoLoopCurve (twoLoopPar (c, 1))) =
    -Real.sqrt 3
  rw [deriv_twoLoopCurve, deriv_twoLoopCurve,
    twoLoopVelocity_det (twoLoopPlane_first_eq c) fun hk => not_sameParam_twoLoopPar c ⟨rfl, hk⟩,
    twoLoopPar_odd, sin_two_mul_pi_sub, sin_two_mul_twoLoopFirst]
  ring

/-- The first crossing is the point `(0, √3/2)`, the second the point `(0, -√3/2)`. -/
theorem twoLoopPlane_first (c : Fin 2) :
    twoLoopPlane 0 (twoLoopPar (c, 0)) =
      !₂[0, if c = 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)] := by
  show twoLoopCurve (twoLoopFirst c) = _
  rw [twoLoopCurve_eq_of_cos (cos_two_mul_twoLoopFirst c)]
  fin_cases c
  · show !₂[0, Real.sin (Real.pi / 3)] = _
    rw [Real.sin_pi_div_three]
    rfl
  · show !₂[0, Real.sin (Real.pi / 3 + Real.pi)] = _
    rw [Real.sin_add_pi, Real.sin_pi_div_three]
    rfl

/-- The crossings of the diagram are the images of the two crossings of the code. -/
theorem bijOn_twoLoopPlane :
    BijOn (fun c : Fin 2 => twoLoopPlane 0 (twoLoopPar (c, 0))) univ twoLoopPlane.crossings := by
  refine ⟨fun c _ => ?_, fun a _ b _ hab => ?_, fun p hp => ?_⟩
  · exact (twoLoopPlane_mem_crossings_iff 0 _).2 (cos_two_mul_twoLoopFirst c)
  · have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    simp only [twoLoopPlane_first] at hab
    have h1 := congrFun (congrArg WithLp.ofLp hab) 1
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have h2 : Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2) := h1
      linarith
    · exfalso
      have h2 : -(Real.sqrt 3 / 2) = Real.sqrt 3 / 2 := h1
      linarith
    · rfl
  · obtain ⟨i, j, s, t, h1, h2, hne⟩ := hp
    have hs : Real.cos (2 * s) = -1 / 2 :=
      (twoLoopPlane_mem_crossings_iff i s).1 ⟨i, j, s, t, rfl, h2.trans h1.symm, hne⟩
    have hp : p = !₂[0, Real.sin s] := by
      rw [← h1]
      exact twoLoopCurve_eq_of_cos hs
    have h4 : Real.sin s ^ 2 = 3 / 4 := (twoLoop_sq hs).2
    have h5 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sin s - Real.sqrt 3 / 2) * (Real.sin s + Real.sqrt 3 / 2) = 0 := by
      linear_combination h4 - h5 / 4
    rcases mul_eq_zero.1 h6 with h7 | h7
    · refine ⟨0, mem_univ _, ?_⟩
      have h8 : Real.sin s = Real.sqrt 3 / 2 := by linarith
      show twoLoopPlane 0 (twoLoopPar (0, 0)) = p
      rw [twoLoopPlane_first, hp, h8, if_pos rfl]
    · refine ⟨1, mem_univ _, ?_⟩
      have h8 : Real.sin s = -(Real.sqrt 3 / 2) := by linarith
      show twoLoopPlane 0 (twoLoopPar (1, 0)) = p
      rw [twoLoopPlane_first, hp, h8, if_neg (by decide)]

/-- The curve runs from a crossing round its loop back to the crossing without meeting a crossing
in between. -/
theorem twoLoopPlane_loop (c : Fin 2) :
    ∀ θ ∈ Ioo 0 (Real.pi / 3), twoLoopPlane 0 (twoLoopFirst c + θ) ∉ twoLoopPlane.crossings := by
  intro θ hθ
  rw [twoLoopPlane_mem_crossings_iff]
  have key : Real.cos (2 * (Real.pi / 3 + θ)) < -1 / 2 := by
    have e : Real.pi / 3 + θ = θ - Real.pi / 6 + Real.pi / 2 := by ring
    rw [e]
    exact cos_two_mul_lt_neg_half (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  fin_cases c
  · exact ne_of_lt key
  · show Real.cos (2 * (Real.pi / 3 + Real.pi + θ)) ≠ -1 / 2
    have e : Real.pi / 3 + Real.pi + θ = Real.pi / 3 + θ + Real.pi := by ring
    rw [e, cos_two_mul_add_pi]
    exact ne_of_lt key

/-- The curve runs from the second passage through a crossing to the other crossing without
meeting a crossing in between. -/
theorem twoLoopPlane_long (c : Fin 2) :
    ∀ θ ∈ Ioo 0 (2 * Real.pi / 3),
      twoLoopPlane 0 (Real.pi - twoLoopFirst c + θ) ∉ twoLoopPlane.crossings := by
  intro θ hθ
  rw [twoLoopPlane_mem_crossings_iff]
  have key : -1 / 2 < Real.cos (2 * (θ - Real.pi / 3)) :=
    neg_half_lt_cos_two_mul (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  fin_cases c
  · show Real.cos (2 * (Real.pi - Real.pi / 3 + θ)) ≠ -1 / 2
    have e : Real.pi - Real.pi / 3 + θ = θ - Real.pi / 3 + Real.pi := by ring
    rw [e, cos_two_mul_add_pi]
    exact ne_of_gt key
  · show Real.cos (2 * (Real.pi - (Real.pi / 3 + Real.pi) + θ)) ≠ -1 / 2
    have e : Real.pi - (Real.pi / 3 + Real.pi) + θ = θ - Real.pi / 3 := by ring
    rw [e]
    exact ne_of_gt key

/-- The arcs of the code on the diagram: the curve runs from the dart `0` of each crossing round
the loop to the dart `1`, and from the dart `3` to the dart `2` of the other crossing, without
meeting a crossing in between. -/
theorem twoLoopPlane_arcs (d : Fin 2 × ZMod 4) (hd : decide (d.2 = 0 ∨ d.2 = 3) = true) :
    ∃ δ > 0, SameParam (0 : Fin 1) 0 (twoLoopPar (twoLoopEdge d)) (twoLoopPar d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, twoLoopPlane 0 (twoLoopPar d + θ) ∉ twoLoopPlane.crossings := by
  have hpi := Real.pi_pos
  obtain ⟨c, i⟩ := d
  fin_cases c <;> fin_cases i
  · exact ⟨Real.pi / 3, by positivity, ⟨rfl, 0, by
      show Real.pi - Real.pi / 3 - (Real.pi / 3 + Real.pi / 3) = ((0 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast; ring⟩, twoLoopPlane_loop 0⟩
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact ⟨2 * Real.pi / 3, by positivity, ⟨rfl, 0, by
      show Real.pi / 3 + Real.pi - (Real.pi - Real.pi / 3 + 2 * Real.pi / 3) =
        ((0 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast; ring⟩, twoLoopPlane_long 0⟩
  · exact ⟨Real.pi / 3, by positivity, ⟨rfl, -1, by
      show Real.pi - (Real.pi / 3 + Real.pi) - (Real.pi / 3 + Real.pi + Real.pi / 3) =
        ((-1 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast; ring⟩, twoLoopPlane_loop 1⟩
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · exact ⟨2 * Real.pi / 3, by positivity, ⟨rfl, 0, by
      show Real.pi / 3 - (Real.pi - (Real.pi / 3 + Real.pi) + 2 * Real.pi / 3) =
        ((0 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast; ring⟩, twoLoopPlane_long 1⟩

/-- The single component of the diagram passes through a crossing. -/
theorem card_twoLoopPlane_free :
    Nat.card {i : Fin 1 // ∀ t, twoLoopPlane i t ∉ twoLoopPlane.crossings} = 0 := by
  have : IsEmpty {i : Fin 1 // ∀ t, twoLoopPlane i t ∉ twoLoopPlane.crossings} :=
    ⟨fun ⟨i, hi⟩ => hi (Real.pi / 3)
      ((twoLoopPlane_mem_crossings_iff i _).2 cos_two_mul_pi_div_three)⟩
  exact Nat.card_of_isEmpty

/-- The code of the circle with two inner loops, directed out of each crossing into its loop as
the curve runs, is the code of the plane diagram `twoLoopPlane`. -/
theorem presents_twoLoopCode : twoLoopCode.Presents twoLoopCodeOrientation twoLoopPlane :=
  ⟨fun _ => 0, twoLoopPar, fun d => ⟨rfl, twoLoopPar_opp d⟩,
    fun c => ⟨twoLoopPlane_first_eq c, not_sameParam_twoLoopPar c⟩,
    fun c => ⟨fun _ => twoLoopPlane_isOver_odd c, fun _ => rfl⟩,
    fun c => ⟨fun h => absurd h (show ¬ (decide ((0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 3) =
        decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3)) by decide), fun h => absurd h
      (not_lt.2 ((planeDet_deriv_twoLoopPlane c).le.trans
        (neg_nonpos.2 (Real.sqrt_nonneg 3))))⟩,
    bijOn_twoLoopPlane, twoLoopPlane_arcs, card_twoLoopPlane_free.symm⟩

/-- With the direction of every dart reversed, the code of the circle with two inner loops is not
the code of the plane diagram `twoLoopPlane`: a plane diagram fixes the directions of the darts of
its code up to relabelling, and this code has no relabelling that reverses them. -/
theorem not_presents_twoLoopCode_reverse (o : twoLoopCode.Orientation)
    (ho : ∀ d, o.out d = !twoLoopCodeOrientation.out d) :
    ¬ twoLoopCode.Presents o twoLoopPlane := by
  intro h
  obtain ⟨-, e, r, h1, -, h3⟩ := presents_twoLoopCode.exists_relabelling h
  refine twoLoopCode_no_reversal ⟨e, r, h1, fun c i => ?_⟩
  have h4 := h3 c i
  rw [ho] at h4
  exact h4

/-- With the direction of every dart reversed, the code of the circle with two inner loops is the
code of the diagram run through backwards. -/
theorem presents_twoLoopCode_reverse (o : twoLoopCode.Orientation)
    (ho : ∀ d, o.out d = !twoLoopCodeOrientation.out d) :
    twoLoopCode.Presents o twoLoopPlane.reverse :=
  presents_twoLoopCode.reverse ho

/-- The code of the circle with two inner loops, directed as the curve runs, is not the code of
the diagram run through backwards. -/
theorem not_presents_twoLoopCode_planeReverse :
    ¬ twoLoopCode.Presents twoLoopCodeOrientation twoLoopPlane.reverse := by
  intro h
  obtain ⟨o, ho⟩ := twoLoopCodeOrientation.exists_reverse
  have h2 := h.reverse ho
  rw [PlaneDiagram.reverse_reverse] at h2
  exact not_presents_twoLoopCode_reverse o ho h2

end Example

end Diagram
