/-
The map of the plane that exchanges two neighbouring marked points.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.PathValue
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# Exchanges of neighbouring marked points

A half twist exchanges two neighbouring marked points and translates small discs around them.  What
it does to the straight paths from above to the marked points is read off from the places where
their images cross the real line.

## Main definitions

* `DefectTQFT.RTDefect.exchange i`: the map that exchanges `i` and `i + 1`.
-/

open OnePoint Set Surface.Planar
open Complex (I exp)

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- The half twist that exchanges `i` and `i + 1` counterclockwise and translates the discs of
radius `1 / 4` around them. -/
def exchange (i : ℕ) : ℂ ≃ₜ ℂ :=
  let A := (Homeomorph.addRight (-(i + 1 / 2 : ℂ))).trans (Homeomorph.mulRight₀ 2 two_ne_zero)
  A⁻¹ * (halfTwistHomeo * A)

theorem exchange_apply (i : ℕ) (z : ℂ) :
    exchange i z = halfTwist ((z - (i + 1 / 2)) * 2) / 2 + (i + 1 / 2) := by
  show halfTwist ((z + -(i + 1 / 2)) * 2) * 2⁻¹ + - -(i + 1 / 2 : ℂ) = _
  ring_nf

theorem norm_sub_mul_two (z w : ℂ) : ‖(z - w) * 2‖ = 2 * ‖z - w‖ := by
  rw [norm_mul, Complex.norm_two, mul_comm]

/-- The half twist fixes the points far from the midpoint. -/
theorem exchange_of_le {i : ℕ} {z : ℂ} (h : 1 ≤ ‖z - (i + 1 / 2)‖) : exchange i z = z := by
  rw [exchange_apply, halfTwist_outer (by rw [norm_sub_mul_two]; linarith)]
  ring

/-- The disc around `i` is translated. -/
theorem exchange_left {i : ℕ} {z : ℂ} (h : ‖z - i‖ ≤ 1 / 4) : exchange i z = z + 1 := by
  rw [exchange_apply, halfTwist_left]
  · ring
  · rw [show (z - (i + 1 / 2)) * 2 + 1 = (z - i) * 2 by ring, norm_sub_mul_two]
    linarith

/-- The disc around `i + 1` is translated. -/
theorem exchange_right {i : ℕ} {z : ℂ} (h : ‖z - (i + 1)‖ ≤ 1 / 4) : exchange i z = z - 1 := by
  rw [exchange_apply, halfTwist_right]
  · ring
  · rw [show (z - (i + 1 / 2)) * 2 - 1 = (z - (i + 1)) * 2 by ring, norm_sub_mul_two]
    linarith

/-- Outside the collars of the two discs the half twist turns about the midpoint. -/
theorem halfTwist_of_le {w : ℂ} (h : 3 / 5 ≤ ‖w + 1‖) (h' : 3 / 5 ≤ ‖w - 1‖) :
    halfTwist w = w * exp ((Real.pi * profile (8 / 5) 2 ‖w‖ : ℝ) * I) := by
  rw [halfTwist, Function.comp_apply, Function.comp_apply, turn_of_ge (by norm_num) h',
    turn_of_ge (a := -1) (by norm_num) (by rwa [sub_neg_eq_add]), turn, zero_add, sub_zero]

theorem profile_mem (r s x : ℝ) : profile r s x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A point above the discs is turned counterclockwise, so it meets the real line on the left. -/
theorem re_halfTwist_of_im_eq_zero {a v : ℝ} (ha : |a| = 1) (hv : 3 / 5 ≤ v)
    (h : (halfTwist (a + v * I)).im = 0) : (halfTwist (a + v * I)).re = -√(1 + v ^ 2) := by
  have hn : ‖(a + v * I : ℂ)‖ = √(1 + v ^ 2) := by
    rw [Complex.norm_add_mul_I, ← sq_abs a, ha, one_pow]
  have hle (b : ℝ) : 3 / 5 ≤ ‖(a + v * I : ℂ) + b‖ := by
    have h := Complex.abs_im_le_norm ((a + v * I : ℂ) + b)
    simp at h
    exact hv.trans ((le_abs_self v).trans h)
  have h1 := halfTwist_of_le (by simpa using hle 1) (by simpa [sub_eq_add_neg] using hle (-1))
  set θ := Real.pi * profile (8 / 5) 2 ‖(a + v * I : ℂ)‖ with hθ
  obtain ⟨hp0, hp1⟩ := profile_mem (8 / 5) 2 ‖(a + v * I : ℂ)‖
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right Real.pi_pos.le hp1)
  have him : (halfTwist (a + v * I)).im = a * Real.sin θ + v * Real.cos θ := by
    rw [h1, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
  have hre : (halfTwist (a + v * I)).re = a * Real.cos θ - v * Real.sin θ := by
    rw [h1, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
  have hnorm : ‖halfTwist (a + v * I)‖ = √(1 + v ^ 2) := by
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hn]
  have hneg : (halfTwist (a + v * I)).re ≤ 0 := by
    rw [him] at h
    rw [hre]
    have h2 : a * a = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
    have h3 : a * Real.cos θ * v = -(Real.sin θ) := by
      linear_combination a * h - Real.sin θ * h2
    have h4 : a * Real.cos θ ≤ 0 := by
      by_contra h5
      nlinarith
    nlinarith
  rw [← hnorm, ← Complex.abs_re_eq_norm.2 h, abs_of_nonpos hneg, neg_neg]

/-- The values of the half twist straight above the centres of the two discs, within their
collars. -/
theorem halfTwist_collar {a v : ℝ} (ha : a = 1 ∨ a = -1) (hv0 : 0 ≤ v) (hv : v ≤ 3 / 5) :
    ∃ θ ∈ Icc 0 Real.pi, (v = 3 / 5 → θ = 0) ∧ halfTwist (a + v * I) =
      (-a - v * Real.sin θ : ℝ) - (v * Real.cos θ : ℝ) * I := by
  obtain ⟨hp0, hp1⟩ := profile_mem (1 / 2) (3 / 5) v
  set θ := Real.pi * profile (1 / 2) (3 / 5) v
  set u : ℂ := v * I * exp ((-Real.pi * profile (1 / 2) (3 / 5) v : ℝ) * I) with hu
  have hvn : ‖(v * I : ℂ)‖ = v := by
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hv0, mul_one]
  have hun : ‖u‖ = v := by rw [hu, norm_mul, Complex.norm_exp_ofReal_mul_I, hvn, mul_one]
  have hu' : u = (v * Real.sin θ : ℝ) + (v * Real.cos θ : ℝ) * I := by
    rw [hu, show -Real.pi * profile (1 / 2) (3 / 5) v = -θ from neg_mul _ _, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    linear_combination (-(v * Complex.sin θ) : ℂ) * Complex.I_sq
  refine ⟨θ, ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hp1⟩, fun h => ?_, ?_⟩
  · simp only [θ]
    rw [profile_eq_zero (by norm_num) h.ge, mul_zero]
  have hout {w : ℂ} (hw : ‖w‖ ≤ 8 / 5) : turn 0 Real.pi (8 / 5) 2 w = -w := turn_pi_of_le hw
  have hval : halfTwist (a + v * I) = -(a + u) := by
    have hle : ‖(a : ℂ) + u‖ ≤ 8 / 5 := by
      have h := norm_add_le (a : ℂ) u
      have ha' : |a| = 1 := by rcases ha with rfl | rfl <;> simp
      rw [hun, Complex.norm_real, Real.norm_eq_abs, ha'] at h
      linarith
    rw [← hout hle, halfTwist, Function.comp_apply, Function.comp_apply]
    congr 1
    rcases ha with rfl | rfl
    · have h1 : turn 1 (-Real.pi) (1 / 2) (3 / 5) ((1 : ℝ) + v * I) = (1 : ℝ) + u := by
        rw [turn, Complex.ofReal_one, add_sub_cancel_left, hvn]
      rw [h1, turn_of_ge (by norm_num)]
      have h := norm_sub_norm_le (2 : ℂ) (-u)
      rw [norm_neg, hun, Complex.norm_two, sub_neg_eq_add] at h
      rw [Complex.ofReal_one, show (1 : ℂ) + u - -1 = 2 + u by ring]
      linarith
    · rw [turn_of_ge (a := 1) (by norm_num), turn, Complex.ofReal_neg, Complex.ofReal_one,
        sub_neg_eq_add, neg_add_cancel_comm, hvn]
      have h := norm_sub_norm_le (2 : ℂ) (v * I)
      rw [hvn, Complex.norm_two] at h
      rw [← norm_neg, show -(((-1 : ℝ) : ℂ) + v * I - 1) = 2 - v * I by push_cast; ring]
      linarith
  rw [hval, hu']
  push_cast
  ring

end DefectTQFT.RTDefect
