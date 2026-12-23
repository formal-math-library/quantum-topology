/-
Interpolation on the circle by trigonometric Lagrange functions.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Interpolation on the circle

The circle is the real line modulo `2π`.  For a finite set `S` of parameters which are pairwise
distinct modulo `2π` this file constructs smooth `2π`-periodic functions `lagrange S s`, one for
each `s ∈ S`, which take the value `1` at `s` and `0` at the other points of `S`, and uses them to
move the points of `S` by prescribed small amounts by a change of parameter of the circle.

## Main definitions

* `CircleInterpolation.lagrange S s`: the product of the functions
  `t ↦ (sin ((t - s') / 2) / sin ((s - s') / 2)) ^ 2` over the points `s' ≠ s` of `S`.
* `CircleInterpolation.shift S d`: the map `t ↦ t + ∑ s ∈ S, lagrange S s t * d s`, which moves
  every `s ∈ S` to `s + d s`.

## Main results

* `CircleInterpolation.shift_apply_mem`: the map `shift S d` moves `s ∈ S` to `s + d s`.
* `CircleInterpolation.exists_forall_deriv_shift_pos`: if all displacements `d s` are small, the
  map `shift S d` has positive derivative everywhere.
-/

open Set Function
open scoped ContDiff

namespace CircleInterpolation

/-- The trigonometric Lagrange function of the point `s` of the finite set `S` of parameters of
the circle `ℝ / 2πℤ`: the product over the points `s' ≠ s` of `S` of the functions
`t ↦ (sin ((t - s') / 2) / sin ((s - s') / 2)) ^ 2`. -/
noncomputable def lagrange (S : Finset ℝ) (s t : ℝ) : ℝ :=
  ∏ s' ∈ S.erase s, (Real.sin ((t - s') / 2) / Real.sin ((s - s') / 2)) ^ 2

/-- The trigonometric Lagrange functions are smooth. -/
theorem contDiff_lagrange (S : Finset ℝ) (s : ℝ) : ContDiff ℝ ∞ (lagrange S s) := by
  unfold lagrange
  refine contDiff_prod fun s' _ => ContDiff.pow (ContDiff.div_const ?_ _) 2
  exact Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)

/-- The trigonometric Lagrange functions have period `2π`. -/
theorem lagrange_periodic (S : Finset ℝ) (s : ℝ) : Periodic (lagrange S s) (2 * Real.pi) := by
  intro t
  unfold lagrange
  refine Finset.prod_congr rfl fun s' _ => ?_
  have e : (t + 2 * Real.pi - s') / 2 = (t - s') / 2 + Real.pi := by ring
  rw [e, Real.sin_add_pi, neg_div, neg_sq]

/-- The trigonometric Lagrange function of `s` takes the value `1` at `s`, if no other point of
the set is congruent to `s` modulo `2π`. -/
theorem lagrange_self {S : Finset ℝ} {s : ℝ}
    (hS : ∀ s' ∈ S, s' ≠ s → ∀ k : ℤ, s - s' ≠ k * (2 * Real.pi)) : lagrange S s s = 1 := by
  unfold lagrange
  refine Finset.prod_eq_one fun s' hs' => ?_
  have hne : Real.sin ((s - s') / 2) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    exact hS s' (Finset.mem_of_mem_erase hs') (Finset.ne_of_mem_erase hs') k (by linarith)
  rw [div_self hne, one_pow]

/-- The trigonometric Lagrange function of `s` vanishes at the other points of the set. -/
theorem lagrange_of_mem_of_ne {S : Finset ℝ} {s s' : ℝ} (hs' : s' ∈ S) (hne : s' ≠ s) :
    lagrange S s s' = 0 := by
  unfold lagrange
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hs'⟩) ?_
  rw [sub_self, zero_div, Real.sin_zero, zero_div, zero_pow two_ne_zero]

/-- The map of the line that moves each point `s` of the finite set `S` of parameters of the
circle `ℝ / 2πℤ` by the amount `d s`, interpolating by the trigonometric Lagrange functions:
`t ↦ t + ∑ s ∈ S, lagrange S s t * d s`. -/
noncomputable def shift (S : Finset ℝ) (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  t + ∑ s ∈ S, lagrange S s t * d s

/-- The interpolating map is smooth. -/
theorem contDiff_shift (S : Finset ℝ) (d : ℝ → ℝ) : ContDiff ℝ ∞ (shift S d) := by
  unfold shift
  exact contDiff_id.add (ContDiff.sum fun s _ => (contDiff_lagrange S s).mul contDiff_const)

/-- The interpolating map commutes with the translation by `2π`. -/
theorem shift_add_two_pi (S : Finset ℝ) (d : ℝ → ℝ) (t : ℝ) :
    shift S d (t + 2 * Real.pi) = shift S d t + 2 * Real.pi := by
  unfold shift
  simp only [lagrange_periodic S _ t]
  ring

/-- The interpolating map commutes with the translations by multiples of `2π`. -/
theorem shift_add_int_mul (S : Finset ℝ) (d : ℝ → ℝ) (t : ℝ) (k : ℤ) :
    shift S d (t + k * (2 * Real.pi)) = shift S d t + k * (2 * Real.pi) := by
  unfold shift
  simp only [((lagrange_periodic S _).int_mul k) t]
  ring

/-- The interpolating map with zero displacements on the set is the identity. -/
theorem shift_of_forall_eq_zero {S : Finset ℝ} {d : ℝ → ℝ} (hd : ∀ s ∈ S, d s = 0) (t : ℝ) :
    shift S d t = t := by
  unfold shift
  rw [Finset.sum_eq_zero fun s hs => by rw [hd s hs, mul_zero], add_zero]

/-- The interpolating map moves the point `s` of the set to `s + d s`, if the points of the set
are pairwise distinct modulo `2π`. -/
theorem shift_apply_mem {S : Finset ℝ} (d : ℝ → ℝ)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, s' ≠ s → ∀ k : ℤ, s - s' ≠ k * (2 * Real.pi)) {s : ℝ} (hs : s ∈ S) :
    shift S d s = s + d s := by
  unfold shift
  rw [Finset.sum_eq_single_of_mem s hs fun s' hs' hne => by
    rw [lagrange_of_mem_of_ne hs (Ne.symm hne), zero_mul], lagrange_self (hS s hs), one_mul]

/-- The derivative of the interpolating map. -/
theorem deriv_shift (S : Finset ℝ) (d : ℝ → ℝ) (t : ℝ) :
    deriv (shift S d) t = 1 + ∑ s ∈ S, deriv (lagrange S s) t * d s := by
  have h : ∀ s ∈ S, HasDerivAt (fun t => lagrange S s t * d s) (deriv (lagrange S s) t * d s) t :=
    fun s _ => (((contDiff_lagrange S s).differentiable (by simp)) t).hasDerivAt.mul_const (d s)
  exact ((hasDerivAt_id t).add (HasDerivAt.fun_sum h)).deriv

/-- **Small displacements give a change of parameter.** For every finite set `S` there is
`ρ > 0` such that the interpolating map with displacements bounded by `ρ` on `S` has positive
derivative everywhere. -/
theorem exists_forall_deriv_shift_pos (S : Finset ℝ) :
    ∃ ρ > 0, ∀ d : ℝ → ℝ, (∀ s ∈ S, |d s| ≤ ρ) → ∀ t, 0 < deriv (shift S d) t := by
  -- the sum of the absolute values of the derivatives is continuous and periodic, hence bounded
  have hcont : Continuous fun t => ∑ s ∈ S, |deriv (lagrange S s) t| :=
    continuous_finsetSum _ fun s _ =>
      ((contDiff_lagrange S s).continuous_deriv (by simp)).abs
  have hper : Periodic (fun t => ∑ s ∈ S, |deriv (lagrange S s) t|) (2 * Real.pi) := by
    intro t
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : (fun y => lagrange S s (y + 2 * Real.pi)) = lagrange S s :=
      funext (lagrange_periodic S s)
    rw [← deriv_comp_add_const, h]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hM' : ∀ t, ∑ s ∈ S, |deriv (lagrange S s) t| ≤ M := by
    intro t
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hpi t 0
    have h1 := hM (t + k • (2 * Real.pi)) (Ico_subset_Icc_self (by simpa using hk))
    rw [zsmul_eq_mul] at h1
    have h2 : ∑ s ∈ S, |deriv (lagrange S s) (t + k * (2 * Real.pi))| =
        ∑ s ∈ S, |deriv (lagrange S s) t| := (hper.int_mul k) t
    rw [h2, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun s _ => abs_nonneg _).trans (hM' 0)
  refine ⟨1 / (2 * (M + 1)), by positivity, fun d hd t => ?_⟩
  rw [deriv_shift]
  have h1 : |∑ s ∈ S, deriv (lagrange S s) t * d s| ≤ M * (1 / (2 * (M + 1))) := by
    calc |∑ s ∈ S, deriv (lagrange S s) t * d s|
        ≤ ∑ s ∈ S, |deriv (lagrange S s) t * d s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ S, |deriv (lagrange S s) t| * (1 / (2 * (M + 1))) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hd s hs) (abs_nonneg _)
      _ = (∑ s ∈ S, |deriv (lagrange S s) t|) * (1 / (2 * (M + 1))) := by
          rw [Finset.sum_mul]
      _ ≤ M * (1 / (2 * (M + 1))) := mul_le_mul_of_nonneg_right (hM' t) (by positivity)
  have h2 : M * (1 / (2 * (M + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have h3 := (abs_le.1 h1).1
  exact neg_lt_iff_pos_add.1 ((neg_le.2 h3).trans_lt h2)

end CircleInterpolation
