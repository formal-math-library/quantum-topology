/-
The ends of the triangle: smoothness of the strip coordinate, and cutoff functions at the vertices.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The ends of the triangle

The triangle is the closed unit disc with the vertices `-i`, `-1`, `i`.  The strip coordinate is a
smooth function on the disc without `±i`, with values in `[0, 1]`.  The ends of length `T ≥ 1` lie
within distance `1/7` of their vertices, so they have disjoint neighbourhoods; smooth cutoffs
there turn paths of structures given at the vertices into families over the triangle.

## Main results

* `FloerAnalysis.stripCoordinate_mem_Icc_of_norm_le`: the values of the strip coordinate.
* `FloerAnalysis.contDiffOn_stripCoordinate`: its smoothness up to the boundary.
* `FloerAnalysis.norm_add_I_le_of_mem_end`: the ends are small.
* `FloerAnalysis.exists_contDiff_vertexCutoff`: cutoff functions at the vertices.
-/

open Complex Set Metric HeegaardFloer
open scoped Real ContDiff Topology

namespace FloerAnalysis

/-- The quotient that the strip coordinate takes the argument of, turned by `-i`, lies in the
closed right half plane without zero. -/
theorem stripQuotient_re_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -I) (h₂ : z ≠ I) :
    0 ≤ ((1 + I * z) / (1 - I * z)).re ∧ (1 + I * z) / (1 - I * z) ≠ 0 := by
  have hd : (1 : ℂ) - I * z ≠ 0 := fun h => h₁ (by linear_combination I * h + z * I_mul_I)
  have hn : (1 : ℂ) + I * z ≠ 0 := fun h => h₂ (by linear_combination (-I) * h + z * I_mul_I)
  refine ⟨?_, div_ne_zero hn hd⟩
  rw [div_re, ← add_div]
  refine div_nonneg ?_ (normSq_nonneg _)
  have h : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp only [normSq_apply] at h
  simp [mul_re, mul_im]
  nlinarith

/-- On the closed disc without `±i` the strip coordinate is one half plus an argument in
`[-π/2, π/2]` divided by `π`. -/
theorem stripCoordinate_eq_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -I) (h₂ : z ≠ I) :
    stripCoordinate z = 1 / 2 + arg ((1 + I * z) / (1 - I * z)) / π := by
  obtain ⟨hre, hne⟩ := stripQuotient_re_nonneg hz h₁ h₂
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
  have h : arg (I * (1 + I * z) / (1 - I * z)) = π / 2 + arg ((1 + I * z) / (1 - I * z)) := by
    rw [mul_div_assoc, arg_mul I_ne_zero hne, arg_I]
    rw [arg_I, mem_Ioc]
    constructor <;> linarith [Real.pi_pos]
  rw [stripCoordinate, h]
  field_simp

/-- The strip coordinate of a point of the closed disc without `±i` lies in `[0, 1]`. -/
theorem stripCoordinate_mem_Icc_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -I) (h₂ : z ≠ I) :
    stripCoordinate z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_arg_le_pi_div_two_iff.2 (stripQuotient_re_nonneg hz h₁ h₂).1)
  rw [stripCoordinate_eq_of_norm_le hz h₁ h₂, mem_Icc]
  constructor
  · have : -(1 / 2 : ℝ) ≤ arg ((1 + I * z) / (1 - I * z)) / π := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    linarith
  · have : arg ((1 + I * z) / (1 - I * z)) / π ≤ 1 / 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith
    linarith

/-- The strip coordinate is smooth on the closed disc without `±i`, boundary included. -/
theorem contDiffOn_stripCoordinate :
    ContDiffOn ℝ ∞ stripCoordinate {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ -I ∧ z ≠ I} := by
  have h : ContDiffOn ℝ ∞ (fun z : ℂ => 1 / 2 + (Complex.log ((1 + I * z) / (1 - I * z))).im / π)
      {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ -I ∧ z ≠ I} := by
    intro z hz
    obtain ⟨hre, hne⟩ := stripQuotient_re_nonneg hz.1 hz.2.1 hz.2.2
    have hd : (1 : ℂ) - I * z ≠ 0 := fun h =>
      hz.2.1 (by linear_combination I * h + z * I_mul_I)
    have hq : ContDiffAt ℝ ∞ (fun z : ℂ => (1 + I * z) / (1 - I * z)) z :=
      (((contDiffAt_const (c := (1 : ℂ))).add ((contDiffAt_const (c := I)).mul contDiffAt_id)).div
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
          hd).restrict_scalars ℝ
    have hmem : (1 + I * z) / (1 - I * z) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases hre.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => hne (Complex.ext h.symm h')
    have hlog := ((contDiffAt_log (n := ∞) hmem).restrict_scalars ℝ).comp z hq
    exact (contDiffAt_const.add
      ((imCLM.contDiff.contDiffAt.comp z hlog).div_const π)).contDiffWithinAt
  refine h.congr fun z hz => ?_
  rw [stripCoordinate_eq_of_norm_le hz.1 hz.2.1 hz.2.2, log_im]

/-- Turning the disc by a number `r` of modulus one, the strip coordinate is smooth away from the
two turned ends. -/
theorem contDiffOn_stripCoordinate_mul {r : ℂ} (hr : ‖r‖ = 1) :
    ContDiffOn ℝ ∞ (fun z => stripCoordinate (r * z))
      {z : ℂ | ‖z‖ ≤ 1 ∧ r * z ≠ -I ∧ r * z ≠ I} :=
  contDiffOn_stripCoordinate.comp (contDiff_const.mul contDiff_id).contDiffOn
    fun z hz => ⟨by simpa [hr] using hz.1, hz.2⟩

/-- An end of length `T ≥ 1` of the strip lies within distance `1/7` of its point at infinity. -/
theorem norm_add_I_le_of_mem_end {T : ℝ} (hT : 1 ≤ T) {z : ℂ}
    (h : Real.exp (π * T) * ‖1 - I * z‖ < ‖1 + I * z‖) : ‖z + I‖ ≤ 1 / 7 := by
  have h15 : (15 : ℝ) ≤ Real.exp (π * T) := by
    have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 :=
      le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg zero_le_one)
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (15 : ℝ) ≤ Real.exp 3 := by
      rw [h2]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)
    exact h3.trans (Real.exp_le_exp.2
      ((le_of_lt Real.pi_gt_three).trans (le_mul_of_one_le_right Real.pi_pos.le hT)))
  have e1 : (1 : ℂ) - I * z = -I * (z + I) := by linear_combination I_mul_I
  have e2 : ‖(1 : ℂ) + I * z‖ ≤ 2 + ‖z + I‖ := by
    have e3 : (1 : ℂ) + I * z = 2 + I * (z + I) := by linear_combination -I_mul_I
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, Complex.norm_ofNat]
  rw [e1, norm_mul, norm_neg, norm_I, one_mul] at h
  nlinarith [norm_nonneg (z + I)]

/-- Near every point `c` there is a smooth cutoff with values in `[0, 1]` that is one within
distance `1/4` of `c` and vanishes beyond distance `1/2`. -/
theorem exists_contDiff_vertexCutoff (c : ℂ) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, ‖z - c‖ ≤ 1 / 4 → χ z = 1) ∧ ∀ z, 1 / 2 ≤ ‖z - c‖ → χ z = 0 := by
  let f : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  exact ⟨f, f.contDiff, fun z => ⟨f.nonneg, f.le_one⟩,
    fun z hz => f.one_of_mem_closedBall (mem_closedBall_iff_norm.2 hz),
    fun z hz => f.zero_of_le_dist (by rw [dist_eq_norm]; exact hz)⟩

/-- The three vertices of the triangle are at distance more than one from each other, so the
cutoffs at two of them never act together. -/
theorem half_lt_norm_sub_of_near {z a b : ℂ} (hab : 1 ≤ ‖a - b‖) (hz : ‖z - a‖ < 1 / 2) :
    1 / 2 < ‖z - b‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub a z b
  rw [norm_sub_rev a z] at h
  linarith

end FloerAnalysis
