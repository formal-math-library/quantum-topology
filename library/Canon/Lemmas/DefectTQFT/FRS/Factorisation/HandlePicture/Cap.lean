/-
The heights of the points of a bent cap band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Curves

/-!
# Heights in a cap

The point of depth `t` in the direction `φ` of the band under the line `ρ = r φ` has the height
`(1 - t) sin φ + t r φ sin φ`.  It falls with the depth and rises with the angle up to the middle,
so of two points of one height the less deep one is further out.

## Main results

* `DefectTQFT.FRS.legPoint_fst`: the first coordinate is the cotangent times the height.
* `DefectTQFT.FRS.IsHandleRadius.cot_lt_of_height_eq`: of two points of one height.
* `DefectTQFT.FRS.IsLineRadius.archPoint_archStart`, `archPoint_archFinish`: the ends of the line.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-! ### Cotangents -/

theorem cotAngle_zero : cotAngle 0 = π / 2 := by
  simp [cotAngle]

theorem cotAngle_mem (q : ℝ) : cotAngle q ∈ Ioo 0 π := by
  have h := arctan_lt_pi_div_two q
  have h' := neg_pi_div_two_lt_arctan q
  constructor <;> simp only [cotAngle] <;> linarith

theorem cotAngle_le {q : ℝ} (hq : 0 ≤ q) : cotAngle q ≤ π / 2 := by
  simp only [cotAngle]
  linarith [arctan_nonneg.2 hq]

theorem strictAnti_cotAngle : StrictAnti cotAngle := fun a b h => by
  simp only [cotAngle]
  linarith [arctan_strictMono h]

theorem sin_cotAngle (q : ℝ) : sin (cotAngle q) = 1 / √(1 + q ^ 2) := by
  rw [cotAngle, sin_pi_div_two_sub, cos_arctan]

theorem cos_cotAngle (q : ℝ) : cos (cotAngle q) = q * sin (cotAngle q) := by
  rw [sin_cotAngle, cotAngle, cos_pi_div_two_sub, sin_arctan, mul_one_div]

theorem sin_cotAngle_pos (q : ℝ) : 0 < sin (cotAngle q) :=
  sin_pos_of_pos_of_lt_pi (cotAngle_mem q).1 (cotAngle_mem q).2

/-- Every angle of the upper half plane has a cotangent. -/
theorem cotAngle_cot {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : cotAngle (cos φ / sin φ) = φ := by
  have h : tan (π / 2 - φ) = cos φ / sin φ := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  rw [cotAngle, ← h, arctan_tan (by linarith [hφ.2]) (by linarith [hφ.1])]
  ring

/-- The first coordinate is the cotangent times the height. -/
theorem legPoint_fst (r : ℝ → ℝ) (q t : ℝ) :
    (legPoint r q t).1 = q * (legPoint r q t).2 := by
  simp only [legPoint, cos_cotAngle]
  ring

/-- The line is the depth one. -/
theorem legPoint_one (r : ℝ → ℝ) (q : ℝ) : legPoint r q 1 = capArchPoint r (cotAngle q) := by
  simp [legPoint, capArchPoint]

variable {r : ℝ → ℝ}

/-- The radii of the band are positive. -/
theorem IsLineRadius.radius_pos (hr : IsLineRadius r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
    r φ ≤ 1 - t * (1 - r φ) ∧ 1 - t * (1 - r φ) ≤ 1 ∧ 0 < 1 - t * (1 - r φ) := by
  obtain ⟨h1, h2⟩ := hr.mem φ
  have h0 := mul_nonneg ht.1 (sub_nonneg.2 h2.le)
  have h3 := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 h2.le)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem IsLineRadius.legPoint_snd_pos (hr : IsLineRadius r) {q t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (legPoint r q t).2 :=
  mul_pos (hr.radius_pos ht _).2.2 (sin_cotAngle_pos q)

/-- The height falls with the depth. -/
theorem IsLineRadius.legPoint_snd_lt (hr : IsLineRadius r) {q t t' : ℝ} (h : t < t') :
    (legPoint r q t').2 < (legPoint r q t).2 :=
  mul_lt_mul_of_pos_right (by nlinarith [(hr.mem (cotAngle q)).2]) (sin_cotAngle_pos q)

/-- A vertical leg. -/
theorem legPoint_zero (r : ℝ → ℝ) (t : ℝ) : legPoint r 0 t = (0, 1 - t * (1 - r (π / 2))) := by
  simp [legPoint, cotAngle_zero]

/-- Where the line is straight its height is `2/5` times the tangent. -/
theorem IsLineRadius.archPoint_of_cos (hr : IsLineRadius r) {φ : ℝ} (h : 1 / 2 ≤ cos φ) :
    capArchPoint r φ = (2 / 5, 2 / 5 * tan φ) := by
  have hc : 0 < cos φ := lt_of_lt_of_le (by norm_num) h
  have e := hr.straight φ (h.trans (le_abs_self _))
  rw [abs_of_pos hc] at e
  refine Prod.ext e ?_
  show r φ * sin φ = 2 / 5 * tan φ
  rw [tan_eq_sin_div_cos, mul_div_assoc', eq_div_iff hc.ne', ← e]
  ring

/-- The line at its mirrored angle. -/
theorem IsLineRadius.archPoint_mirror (hr : IsLineRadius r) (φ : ℝ) :
    capArchPoint r (π - φ) = (-(capArchPoint r φ).1, (capArchPoint r φ).2) := by
  simp [capArchPoint, hr.mirror, cos_pi_sub, sin_pi_sub]

/-- The line enters the coupons at the height `3/8`. -/
theorem IsLineRadius.archPoint_archStart (hr : IsLineRadius r) :
    capArchPoint r archStart = (2 / 5, 3 / 8) := by
  have hc : 1 / 2 ≤ cos archStart := by
    rw [archStart, cos_arctan, le_div_iff₀ (by positivity)]
    have h : √(1 + (15 / 16 : ℝ) ^ 2) ≤ 2 := by
      rw [sqrt_le_iff]
      norm_num
    linarith
  rw [hr.archPoint_of_cos hc, archStart, tan_arctan]
  norm_num

/-- The line leaves the picture at the height `-1/2`. -/
theorem IsLineRadius.archPoint_archFinish (hr : IsLineRadius r) :
    capArchPoint r archFinish = (-(2 / 5), -(1 / 2)) := by
  have hc : 1 / 2 ≤ cos (-arctan (5 / 4)) := by
    rw [cos_neg, cos_arctan, le_div_iff₀ (by positivity)]
    have h : √(1 + (5 / 4 : ℝ) ^ 2) ≤ 2 := by
      rw [sqrt_le_iff]
      norm_num
    linarith
  rw [archFinish, show π + arctan (5 / 4) = π - -arctan (5 / 4) by ring, hr.archPoint_mirror,
    hr.archPoint_of_cos hc, tan_neg, tan_arctan]
  norm_num

namespace IsHandleRadius

theorem differentiableAt_height (hr : IsHandleRadius r) (φ : ℝ) :
    DifferentiableAt ℝ (fun φ => r φ * sin φ) φ :=
  (hr.smooth.differentiable (by simp) φ).mul differentiableAt_sin

/-- Beyond the middle the line falls. -/
theorem fall (hr : IsHandleRadius r) {φ : ℝ} (h : cos φ < 0) :
    deriv (fun φ => r φ * sin φ) φ < 0 := by
  have hpos := hr.rise (π - φ) (by rw [cos_pi_sub]; linarith)
  have e : (fun φ => r φ * sin φ) = fun φ => (fun φ => r φ * sin φ) (π - φ) :=
    funext fun φ => by simp [hr.mirror]
  rw [e, deriv_comp_const_sub (f := fun φ => r φ * sin φ)]
  linarith

/-- Up to the middle the line rises. -/
theorem strictMonoOn_height (hr : IsHandleRadius r) :
    StrictMonoOn (fun φ => r φ * sin φ) (Icc (-(π / 2)) (π / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun φ _ => (hr.differentiableAt_height φ).continuousAt.continuousWithinAt) fun φ hφ => by
      rw [interior_Icc] at hφ
      exact hr.rise φ (cos_pos_of_mem_Ioo hφ)

/-- Beyond it, it falls. -/
theorem strictAntiOn_height (hr : IsHandleRadius r) :
    StrictAntiOn (fun φ => r φ * sin φ) (Icc (π / 2) (3 * π / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun φ _ => (hr.differentiableAt_height φ).continuousAt.continuousWithinAt) fun φ hφ => by
      rw [interior_Icc] at hφ
      exact hr.fall (cos_neg_of_pi_div_two_lt_of_lt hφ.1 (by linarith [hφ.2]))

/-- At each depth the height rises with the angle up to the middle. -/
theorem legPoint_snd_strictAnti (hr : IsHandleRadius r) {t q q' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : 0 ≤ q) (h : q < q') : (legPoint r q' t).2 < (legPoint r q t).2 := by
  have hφ := strictAnti_cotAngle h
  have h1 := (cotAngle_mem q').1
  have h2 := cotAngle_le hq
  have hm : ∀ {φ}, 0 < φ → φ ≤ π / 2 → φ ∈ Icc (-(π / 2)) (π / 2) := fun {φ} a b =>
    ⟨by linarith [pi_pos], b⟩
  have hs : sin (cotAngle q') < sin (cotAngle q) :=
    strictMonoOn_sin (hm h1 (by linarith)) (hm (by linarith) h2) hφ
  have hz : r (cotAngle q') * sin (cotAngle q') < r (cotAngle q) * sin (cotAngle q) :=
    hr.strictMonoOn_height (hm h1 (by linarith)) (hm (by linarith) h2) hφ
  have e : ∀ φ, (1 - t * (1 - r φ)) * sin φ = (1 - t) * sin φ + t * (r φ * sin φ) := fun φ => by
    ring
  show (1 - t * (1 - r (cotAngle q'))) * _ < (1 - t * (1 - r (cotAngle q))) * _
  rw [e, e]
  rcases ht.2.eq_or_lt with rfl | ht'
  · linarith
  · nlinarith [mul_lt_mul_of_pos_left hs (sub_pos.2 ht'), mul_le_mul_of_nonneg_left hz.le ht.1]

/-- Of two points of one height the less deep one is further out. -/
theorem cot_lt_of_height_eq (hr : IsHandleRadius r) {t t' q q' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t < t') (hq : 0 ≤ q) (e : (legPoint r q t).2 = (legPoint r q' t').2) : q' < q := by
  by_contra! hle
  have h1 := hr.legPoint_snd_lt (q := q') h
  rcases hle.eq_or_lt with rfl | hlt
  · linarith
  · linarith [hr.legPoint_snd_strictAnti ht hq hlt]

/-- The line is highest over the middle. -/
theorem height_le (hr : IsHandleRadius r) {φ : ℝ} (hφ : φ ∈ Icc (-(π / 2)) (3 * π / 2)) :
    r φ * sin φ ≤ r (π / 2) := by
  have e : r (π / 2) = r (π / 2) * sin (π / 2) := by simp
  have hπ := pi_pos
  rw [e]
  rcases le_total φ (π / 2) with h | h
  · exact hr.strictMonoOn_height.monotoneOn ⟨hφ.1, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact hr.strictAntiOn_height.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, hφ.2⟩ h

end IsHandleRadius

end DefectTQFT.FRS

end
