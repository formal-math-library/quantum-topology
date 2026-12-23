/-
Cylindrical coordinates of space, for closing bands outside a wall cylinder.
-/
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Cylindrical coordinates for closing bands

The map `ClosingBand.cyl` sends a triple (radius, angle, height) to the point of the Euclidean
space with these cylindrical coordinates.  It is smooth, immersive where the radius is positive
(`ClosingBand.injective_fderiv_cyl`), and injective on the triples of positive radius whose
angles differ by less than a full turn (`ClosingBand.cyl_inj`); the distance of the point from
the axis is the absolute value of the radius (`ClosingBand.norm_cyl`).  On the half space of the
points whose direction from the axis makes an angle less than `π / 2` with the direction `θ`, it
has the smooth inverse `ClosingBand.cylInv θ` (`ClosingBand.cyl_cylInv`,
`ClosingBand.cylInv_cyl`, `ClosingBand.contDiffAt_cylInv`).

In these coordinates a wall cylinder about the axis is a plane, and the closing bands of
`Canon.Lemmas.Analysis.ClosingFlat` close band germs that leave the wall.
-/

open Set Function Filter
open scoped ContDiff Topology Real

noncomputable section

namespace ClosingBand

/-- The point of space with the cylindrical coordinates `q`: radius, angle and height. -/
def cyl (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 * Real.cos q.2.1, q.1 * Real.sin q.2.1, q.2.2]

/-- Cylindrical coordinates of the points of the half space of the directions near the angle
`θ`, with angles in `(θ - π / 2, θ + π / 2)`. -/
def cylInv (θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (√(P 0 ^ 2 + P 1 ^ 2), θ + Real.arctan ((P 1 * Real.cos θ - P 0 * Real.sin θ) /
    (P 0 * Real.cos θ + P 1 * Real.sin θ)), P 2)

/-- The first coordinate of the point with given cylindrical coordinates. -/
theorem cyl_apply_zero (q : ℝ × ℝ × ℝ) : cyl q 0 = q.1 * Real.cos q.2.1 := rfl

/-- The second coordinate of the point with given cylindrical coordinates. -/
theorem cyl_apply_one (q : ℝ × ℝ × ℝ) : cyl q 1 = q.1 * Real.sin q.2.1 := rfl

/-- The point of space is a smooth function of its cylindrical coordinates. -/
theorem contDiff_cyl : ContDiff ℝ ∞ cyl := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd.fst)
  · exact contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd.fst)
  · exact contDiff_snd.snd

/-- The distance from the axis is the absolute value of the radius. -/
theorem norm_cyl (q : ℝ × ℝ × ℝ) : ‖!₂[cyl q 0, cyl q 1]‖ = |q.1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← Real.sqrt_sq_eq_abs]
  congr 1
  change ‖cyl q 0‖ ^ 2 + ‖cyl q 1‖ ^ 2 = q.1 ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, cyl_apply_zero, cyl_apply_one]
  linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2.1

/-- Points of positive radius whose angles differ by less than a full turn are equal if they
have the same cylindrical coordinates. -/
theorem cyl_inj {q q' : ℝ × ℝ × ℝ} (hx : 0 < q.1) (hx' : 0 < q'.1)
    (hy : |q.2.1 - q'.2.1| < 2 * π) (h : cyl q = cyl q') : q = q' := by
  have h0 : q.1 * Real.cos q.2.1 = q'.1 * Real.cos q'.2.1 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 0
    simpa [cyl] using this
  have h1 : q.1 * Real.sin q.2.1 = q'.1 * Real.sin q'.2.1 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 1
    simpa [cyl] using this
  have h2 : q.2.2 = q'.2.2 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 2
    simpa [cyl] using this
  have hsq : q.1 ^ 2 = q'.1 ^ 2 := by
    have e1 := Real.cos_sq_add_sin_sq q.2.1
    have e2 := Real.cos_sq_add_sin_sq q'.2.1
    have : (q.1 * Real.cos q.2.1) ^ 2 + (q.1 * Real.sin q.2.1) ^ 2 =
        (q'.1 * Real.cos q'.2.1) ^ 2 + (q'.1 * Real.sin q'.2.1) ^ 2 := by rw [h0, h1]
    nlinarith
  have hr : q.1 = q'.1 := by nlinarith
  have hc : Real.cos q.2.1 = Real.cos q'.2.1 := by
    rw [hr] at h0
    exact mul_left_cancel₀ hx'.ne' h0
  have hs : Real.sin q.2.1 = Real.sin q'.2.1 := by
    rw [hr] at h1
    exact mul_left_cancel₀ hx'.ne' h1
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hm0 : m = 0 := by
    rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hy
    have h3 : |(m : ℝ)| < 1 := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [Real.two_pi_pos]
    rw [← Int.cast_abs] at h3
    have h4 : |m| < 1 := by exact_mod_cast h3
    have h5 := abs_nonneg m
    exact abs_eq_zero.1 (by omega)
  rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hm
  exact Prod.ext hr (Prod.ext hm h2)

/-- `ClosingBand.cylInv` gives cylindrical coordinates. -/
theorem cyl_cylInv {θ : ℝ} {P : EuclideanSpace ℝ (Fin 3)}
    (hP : 0 < P 0 * Real.cos θ + P 1 * Real.sin θ) : cyl (cylInv θ P) = P := by
  set u := P 0 * Real.cos θ + P 1 * Real.sin θ with hu
  set v := P 1 * Real.cos θ - P 0 * Real.sin θ with hv
  have hcs := Real.cos_sq_add_sin_sq θ
  have huv : P 0 ^ 2 + P 1 ^ 2 = u ^ 2 + v ^ 2 := by
    rw [hu, hv]
    linear_combination -(P 0 ^ 2 + P 1 ^ 2) * hcs
  have hr : 0 < √(P 0 ^ 2 + P 1 ^ 2) := Real.sqrt_pos.2 (by rw [huv]; positivity)
  have hden : √(1 + (v / u) ^ 2) = √(P 0 ^ 2 + P 1 ^ 2) / u := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
      Real.mul_self_sqrt (by positivity), huv]
    field_simp
  have hcos : √(P 0 ^ 2 + P 1 ^ 2) * Real.cos (Real.arctan (v / u)) = u := by
    rw [Real.cos_arctan, hden]
    field_simp
  have hsin : √(P 0 ^ 2 + P 1 ^ 2) * Real.sin (Real.arctan (v / u)) = v := by
    rw [Real.sin_arctan, hden]
    field_simp
  ext i
  fin_cases i
  · change √(P 0 ^ 2 + P 1 ^ 2) * Real.cos (θ + Real.arctan (v / u)) = P 0
    rw [Real.cos_add]
    linear_combination Real.cos θ * hcos - Real.sin θ * hsin + P 0 * hcs
  · change √(P 0 ^ 2 + P 1 ^ 2) * Real.sin (θ + Real.arctan (v / u)) = P 1
    rw [Real.sin_add]
    linear_combination Real.sin θ * hcos + Real.cos θ * hsin + P 1 * hcs
  · rfl

/-- The cylindrical coordinates `ClosingBand.cylInv` of the point with the cylindrical
coordinates `q` are `q`, if the radius is positive and the angle is in the range. -/
theorem cylInv_cyl {θ : ℝ} {q : ℝ × ℝ × ℝ} (hx : 0 < q.1) (hy : |q.2.1 - θ| < π / 2) :
    cylInv θ (cyl q) = q := by
  have hu : cyl q 0 * Real.cos θ + cyl q 1 * Real.sin θ = q.1 * Real.cos (q.2.1 - θ) := by
    rw [cyl_apply_zero, cyl_apply_one, Real.cos_sub]
    ring
  have hv : cyl q 1 * Real.cos θ - cyl q 0 * Real.sin θ = q.1 * Real.sin (q.2.1 - θ) := by
    rw [cyl_apply_zero, cyl_apply_one, Real.sin_sub]
    ring
  have hr : √(cyl q 0 ^ 2 + cyl q 1 ^ 2) = q.1 := by
    rw [← Real.sqrt_sq hx.le]
    congr 1
    rw [cyl_apply_zero, cyl_apply_one]
    linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2.1
  rw [abs_lt] at hy
  refine Prod.ext hr (Prod.ext ?_ rfl)
  change θ + Real.arctan ((cyl q 1 * Real.cos θ - cyl q 0 * Real.sin θ) /
    (cyl q 0 * Real.cos θ + cyl q 1 * Real.sin θ)) = q.2.1
  rw [hu, hv, mul_div_mul_left _ _ hx.ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- The cylindrical coordinates `ClosingBand.cylInv` are smooth. -/
theorem contDiffAt_cylInv {θ : ℝ} {P : EuclideanSpace ℝ (Fin 3)}
    (hP : 0 < P 0 * Real.cos θ + P 1 * Real.sin θ) : ContDiffAt ℝ ∞ (cylInv θ) P := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun Q : EuclideanSpace ℝ (Fin 3) => Q i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have hne : P 0 ^ 2 + P 1 ^ 2 ≠ 0 := by
    intro h0
    have h1 : P 0 = 0 := by nlinarith [sq_nonneg (P 0), sq_nonneg (P 1)]
    have h2 : P 1 = 0 := by nlinarith [sq_nonneg (P 0), sq_nonneg (P 1)]
    rw [h1, h2] at hP
    simp at hP
  have h1 : ContDiffAt ℝ ∞ (fun Q : EuclideanSpace ℝ (Fin 3) => √(Q 0 ^ 2 + Q 1 ^ 2)) P :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).contDiffAt.sqrt hne
  have h2 : ContDiffAt ℝ ∞ (fun Q : EuclideanSpace ℝ (Fin 3) =>
      θ + Real.arctan ((Q 1 * Real.cos θ - Q 0 * Real.sin θ) /
        (Q 0 * Real.cos θ + Q 1 * Real.sin θ))) P := by
    refine contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp P ?_)
    exact ((((hc 1).mul contDiff_const).sub ((hc 0).mul contDiff_const)).contDiffAt).div
      ((((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)).contDiffAt) hP.ne'
  exact h1.prodMk (h2.prodMk (hc 2).contDiffAt)

/-- Cylindrical coordinates are immersive off the axis. -/
theorem injective_fderiv_cyl {q : ℝ × ℝ × ℝ} (hx : 0 < q.1) : Injective (fderiv ℝ cyl q) := by
  have hu : 0 < cyl q 0 * Real.cos q.2.1 + cyl q 1 * Real.sin q.2.1 := by
    rw [cyl_apply_zero, cyl_apply_one]
    have h := Real.cos_sq_add_sin_sq q.2.1
    have e : q.1 * Real.cos q.2.1 * Real.cos q.2.1 + q.1 * Real.sin q.2.1 * Real.sin q.2.1 =
        q.1 := by linear_combination q.1 * h
    rw [e]
    exact hx
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ |p.2.1 - q.2.1| < π / 2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt ((continuous_snd.fst.sub continuous_const).abs) continuous_const)
  have e : cylInv q.2.1 ∘ cyl =ᶠ[𝓝 q] id := by
    filter_upwards [hopen.mem_nhds ⟨hx, by simpa using Real.pi_div_two_pos⟩] with p hp
    exact cylInv_cyl hp.1 hp.2
  refine injective_fderiv_of_comp (P := cylInv q.2.1)
    ((contDiffAt_cylInv hu).differentiableAt (by simp))
    (contDiff_cyl.differentiable (by simp) q) ?_
  rw [e.fderiv_eq, fderiv_id]
  exact injective_id

end ClosingBand
