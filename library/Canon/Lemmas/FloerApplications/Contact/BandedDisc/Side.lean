/-
The sides of the cut of a disc with bands.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Plane

/-!
# The sides of the cut

The band `i` is cut along its middle line, whose two copies are the arcs of the unit circle about
the angles of the ends `e (i, true)` and `e (i, false)`, run through in opposite directions.

## Main definitions

* `FarFloer.Contact.BandedDisc.side`: the sides.
* `FarFloer.Contact.BandedDisc.sideSign`: the directions.
-/

open Set Function Complex
open scoped Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

/-- The direction of a side. -/
def sideSign (b : Bool) : ℝ := if b then 1 else -1

/-- The side `p` of the cut. -/
def side {d : ℕ} (e : Fin d × Bool → Fin (2 * d)) (p : Fin d × Bool) (s : ℝ) : ℂ :=
  exp (((π * (e p : ℕ) / d + sideSign p.2 * s * (π / (4 * d)) : ℝ) : ℂ) * I)

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}

@[simp] theorem sideSign_mul_self (b : Bool) : sideSign b * sideSign b = 1 := by
  cases b <;> simp [sideSign]

theorem abs_sideSign (b : Bool) : |sideSign b| = 1 := by cases b <;> simp [sideSign]

/-- The sides are continuous. -/
theorem continuous_side (e : Fin d × Bool → Fin (2 * d)) (p : Fin d × Bool) :
    Continuous (side e p) := by
  unfold side
  fun_prop

/-- The sides are in the unit circle. -/
theorem norm_side (p : Fin d × Bool) (s : ℝ) : ‖side e p s‖ = 1 := norm_exp_ofReal_mul_I _

/-- The real coordinate of a side in its end. -/
theorem sqrt_smul_side (p : Fin d × Bool) (s : ℝ) :
    √5 • side e p s = endMap d (e p) ((sideSign p.2 * s * (π / (4 * d)) : ℝ) : ℂ) := by
  simp only [side, endMap, ofReal_im, ofReal_re, sub_zero]
  rw [real_smul, exp_add, ← ofReal_exp, ← Real.log_sqrt (by norm_num),
    Real.exp_log (by positivity)]

/-- The real coordinate of a side is in the band. -/
theorem abs_sideSign_mul_lt (p : Fin d × Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |sideSign p.2 * s * (π / (4 * d))| < π / (2 * d) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos p.1
  have h : (0 : ℝ) < π / (4 * d) := by positivity
  rw [abs_mul, abs_mul, abs_sideSign, one_mul, abs_of_pos h]
  refine (mul_le_of_le_one_left h.le (abs_le.2 hs)).trans_lt ?_
  exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)

/-- The lobes on a side. -/
theorem lobes_side (p : Fin d × Bool) (s : ℝ) :
    lobes d (√5 • side e p s) = 5 ^ d * Real.cos (sideSign p.2 * (s * (π / 2))) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos p.1
  rw [sqrt_smul_side, lobes_endMap (Fin.pos p.1) (by rw [ofReal_im]; norm_num)]
  simp only [ofReal_im, ofReal_re, sub_zero]
  congr 2
  field_simp
  ring

/-- On a side the lobes are not negative. -/
theorem lobes_side_nonneg (p : Fin d × Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 ≤ lobes d (side e p s) := by
  have h : 0 ≤ lobes d (√5 • side e p s) := by
    rw [lobes_side]
    refine mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ?_)
    have h1 : |sideSign p.2 * (s * (π / 2))| ≤ π / 2 := by
      rw [abs_mul, abs_sideSign, one_mul, abs_mul, abs_of_pos Real.pi_div_two_pos]
      exact mul_le_of_le_one_left Real.pi_div_two_pos.le (abs_le.2 hs)
    exact abs_le.1 h1
  rw [lobes_real_smul] at h
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h

/-- Two points of sides are equal only if the sides and the parameters are. -/
theorem side_eq_side (he : Injective e) {p q : Fin d × Bool} {s t : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) (h : side e p s = side e q t) :
    p = q ∧ s = t := by
  have h2 : √5 • side e p s = √5 • side e q t := by rw [h]
  rw [sqrt_smul_side, sqrt_smul_side] at h2
  obtain ⟨hj, hz⟩ := endMap_eq_endMap (Fin.pos p.1) (e p).2 (e q).2 (by rw [ofReal_im]; norm_num)
    (by rw [ofReal_im]; norm_num) (by rw [ofReal_re]; exact abs_sideSign_mul_lt p hs)
    (by rw [ofReal_re]; exact abs_sideSign_mul_lt q ht) h2
  obtain rfl := he (Fin.ext hj)
  refine ⟨rfl, ?_⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos p.1
  have hc : sideSign p.2 ≠ 0 := by cases p.2 <;> simp [sideSign]
  rw [ofReal_inj, mul_left_inj' (by positivity), mul_right_inj' hc] at hz
  exact hz

/-- A point of the circle of radius `√5` where the lobes are not negative is on a side. -/
theorem exists_side_eq (he : Bijective e) (hd : 0 < d) {ζ : ℂ} (h5 : normSq ζ = 5)
    (hl : 0 ≤ lobes d ζ) : ∃ p, ∃ s ∈ Icc (-1 : ℝ) 1, ζ = √5 • side e p s := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [lobes, if_neg hd.ne', sub_zero] at hl
  have hne : ζ ^ (2 * d) ≠ 0 := pow_ne_zero _ fun h => by simp [h] at h5
  have hslit : ζ ^ (2 * d) ∈ slitPlane := by
    rcases hl.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr fun him => hne (Complex.ext h.symm him)
  obtain ⟨j, hj, z, hre, him, hz⟩ := exists_endMap_eq hd hslit
  rw [h5, sub_self] at him
  obtain ⟨p, hp⟩ := he.2 ⟨j, hj⟩
  have hcos : 0 ≤ Real.cos (2 * d * z.re) := by
    rw [← hz, endMap_pow hd (by rw [him]; norm_num), re_ofReal_mul, exp_ofReal_mul_I_re] at hl
    exact (mul_nonneg_iff_of_pos_left (by rw [him]; positivity)).1 hl
  have hle : |2 * d * z.re| ≤ π / 2 := by
    by_contra! hgt
    have h2 : |2 * d * z.re| < π := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d), mul_comm]
      exact (lt_div_iff₀ (by positivity)).1 hre
    rw [← Real.cos_abs] at hcos
    exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)).not_ge hcos
  refine ⟨p, sideSign p.2 * (z.re * (4 * d / π)), abs_le.1 ?_, ?_⟩
  · rw [abs_mul, abs_sideSign, one_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * d / π), ← mul_div_assoc, div_le_one Real.pi_pos]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)] at hle
    linarith
  · rw [sqrt_smul_side, hp, ← mul_assoc (sideSign p.2) (sideSign p.2), sideSign_mul_self, one_mul]
    refine hz.symm.trans (congrArg _ (Complex.ext ?_ (by rw [him, ofReal_im])))
    rw [ofReal_re]
    field_simp

/-- On an open side the profile is positive, at its ends zero. -/
theorem profile_side (p : Fin d × Bool) (s : ℝ) :
    profile d (√5 • side e p s) = Real.cos (sideSign p.2 * (s * (π / 2))) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos p.1
  rw [sqrt_smul_side, profile_endMap (Fin.pos p.1) (by rw [ofReal_im]; norm_num), bandProfile]
  simp only [ofReal_im, ofReal_re]
  rw [zero_pow two_ne_zero, zero_div, add_zero]
  congr 1
  field_simp
  ring

end FarFloer.Contact.BandedDisc
