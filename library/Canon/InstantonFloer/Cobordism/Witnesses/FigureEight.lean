/-
A figure eight on the sphere of unit quaternions.
-/
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A figure eight on the 3-sphere

The curve `cos² s + (cos s sin s) i + (sin s) j` is closed and passes the point `1` twice, in two
directions.  Near `1` it is the image of an injective curve on an open interval whose two ends come
back to `1`.  So it shows that such images need not be embedded.

## Main results

* `SingularInstanton.FigureEight.exists_piece`: the figure eight near its points.
* `SingularInstanton.FigureEight.hasDerivAt_curve`: its velocity.
-/

open scoped Quaternion ContDiff
open Set

noncomputable section

namespace SingularInstanton.FigureEight

/-- The figure eight. -/
def curve (s : ℝ) : ℍ[ℝ] := ⟨Real.cos s ^ 2, Real.cos s * Real.sin s, Real.sin s, 0⟩

/-- The velocity of the figure eight. -/
def velocity (s : ℝ) : ℍ[ℝ] :=
  ⟨-(2 * Real.cos s * Real.sin s), Real.cos s ^ 2 - Real.sin s ^ 2, Real.cos s, 0⟩

private theorem units : ((imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧
    (imUnit 0).imK = 0) ∧ (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧
      (imUnit 1).imK = 0 := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem curve_eq (s : ℝ) : curve s =
    Real.cos s ^ 2 • 1 + (Real.cos s * Real.sin s) • imUnit 0 + Real.sin s • imUnit 1 := by
  ext <;> simp [curve, units]

theorem velocity_eq (s : ℝ) : velocity s = (-(2 * Real.cos s * Real.sin s)) • 1 +
    (Real.cos s ^ 2 - Real.sin s ^ 2) • imUnit 0 + Real.cos s • imUnit 1 := by
  ext <;> simp [velocity, units]

theorem norm_curve (s : ℝ) : ‖curve s‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [curve]
  linear_combination (Real.cos s ^ 2 + 1) * Real.sin_sq_add_cos_sq s

theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  rw [funext curve_eq]
  exact (((Real.contDiff_cos.pow 2).smul contDiff_const).add
    ((Real.contDiff_cos.mul Real.contDiff_sin).smul contDiff_const)).add
      (Real.contDiff_sin.smul contDiff_const)

theorem hasDerivAt_curve (s : ℝ) : HasDerivAt curve (velocity s) s := by
  rw [funext curve_eq, velocity_eq]
  refine ((((Real.hasDerivAt_cos s).fun_pow 2).smul_const (1 : ℍ[ℝ])).add
    (((Real.hasDerivAt_cos s).mul (Real.hasDerivAt_sin s)).smul_const (imUnit 0))).add
      ((Real.hasDerivAt_sin s).smul_const (imUnit 1)) |>.congr_deriv ?_
  congr 3 <;> ring

theorem velocity_ne_zero (s : ℝ) : velocity s ≠ 0 := fun h => by
  have h1 : Real.cos s = 0 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h2 : Real.cos s ^ 2 - Real.sin s ^ 2 = 0 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h3 := Real.sin_sq_add_cos_sq s
  rw [h1] at h2 h3
  linarith

theorem periodic_curve : Function.Periodic curve (2 * Real.pi) := fun s => by
  rw [curve, Real.cos_add_two_pi, Real.sin_add_two_pi, curve]

/-- The only double point is at the zeros of the sine. -/
theorem eq_of_curve_eq {s s' : ℝ} (h : curve s = curve s') (h0 : Real.sin s ≠ 0) :
    ∃ n : ℤ, s = s' + n * (2 * Real.pi) := by
  have h1 : Real.sin s = Real.sin s' := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h2 : Real.cos s * Real.sin s = Real.cos s' * Real.sin s' :=
    congrArg (fun q : ℍ[ℝ] => q.imI) h
  rw [← h1] at h2
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_right_cancel₀ h0 h2) h1)
  exact ⟨n, by linarith⟩

/-- On an interval of length at most `2π` about `0`, and on every one of length at most `π`, the
figure eight has no double point. -/
theorem injOn_curve {a ε : ℝ} (h : a = 0 ∧ ε ≤ Real.pi ∨ 2 * ε ≤ Real.pi) :
    InjOn curve (Ioo (a - ε) (a + ε)) := by
  intro s hs s' hs' e
  have hd : |s - s'| < 2 * ε := abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
  have hε : ε ≤ Real.pi := h.elim And.right fun h => by linarith [Real.pi_pos]
  by_cases h0 : Real.sin s = 0
  · have h1 : Real.sin s' = 0 := (congrArg (fun q : ℍ[ℝ] => q.imJ) e).symm.trans h0
    rcases h with ⟨rfl, -⟩ | h
    · rw [(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hs.1]) (by linarith [hs.2])).1 h0,
        (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hs'.1]) (by linarith [hs'.2])).1 h1]
    · have h2 : Real.sin (s - s') = 0 := by rw [Real.sin_sub, h0, h1]; ring
      have h3 := abs_lt.1 (hd.trans_le h)
      exact sub_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt h3.1 h3.2).1 h2)
  · obtain ⟨n, hn⟩ := eq_of_curve_eq e h0
    have h1 : |(n : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
      rw [hn, add_sub_cancel_left] at hd
      linarith
    have h2 : |n| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    rw [hn, Int.abs_lt_one_iff.1 h2, Int.cast_zero, zero_mul, add_zero]

/-- **The figure eight near one of its points** is the image of an injective curve on an open
interval. -/
theorem exists_piece (s₀ : ℝ) : ∃ (a ε : ℝ) (V : Set ℍ[ℝ]), 0 < ε ∧ IsOpen V ∧ curve s₀ ∈ V ∧
    curve a = curve s₀ ∧ InjOn curve (Ioo (a - ε) (a + ε)) ∧
      range curve ∩ V ⊆ curve '' Ioo (a - ε) (a + ε) := by
  have hπ := Real.pi_gt_three
  by_cases h0 : Real.sin s₀ = 0
  · refine ⟨0, Real.pi, univ, Real.pi_pos, isOpen_univ, mem_univ _, ?_,
      injOn_curve (.inl ⟨rfl, le_rfl⟩), ?_⟩
    · have h1 := Real.sin_sq_add_cos_sq s₀
      rw [h0] at h1
      ext <;> simp [curve, h0]
      linarith
    · rintro _ ⟨⟨s, rfl⟩, -⟩
      obtain ⟨s', hs', e⟩ := periodic_curve.exists_mem_Ico Real.two_pi_pos s (-Real.pi)
      rw [e]
      rcases hs'.1.eq_or_lt with h1 | h1
      · exact ⟨0, by constructor <;> linarith, by rw [← h1]; ext <;> simp [curve]⟩
      · exact ⟨s', ⟨by linarith, by linarith [hs'.2]⟩, rfl⟩
  · refine ⟨s₀, 1, (curve '' Icc (s₀ + 1) (s₀ + 2 * Real.pi - 1))ᶜ, one_pos,
      (isCompact_Icc.image contDiff_curve.continuous).isClosed.isOpen_compl, ?_, rfl,
      injOn_curve (.inr (by linarith)), ?_⟩
    · rintro ⟨s, hs, e⟩
      obtain ⟨n, hn⟩ := eq_of_curve_eq e.symm h0
      have h1 : |(n : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos,
          show (n : ℝ) * (2 * Real.pi) = s₀ - s by linarith]
        exact abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h2 : |n| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
      rw [Int.abs_lt_one_iff.1 h2] at hn
      linarith [hs.1, show s₀ = s by simpa using hn]
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      obtain ⟨s', hs', e⟩ := periodic_curve.exists_mem_Ico Real.two_pi_pos s (s₀ - 1)
      rw [e] at hs ⊢
      have h1 : s' < s₀ + 1 := by
        by_contra! h1
        exact hs ⟨s', ⟨h1, by linarith [hs'.2]⟩, rfl⟩
      rcases hs'.1.eq_or_lt with h2 | h2
      · exact (hs ⟨s' + 2 * Real.pi, ⟨by linarith, by linarith⟩, periodic_curve s'⟩).elim
      · exact ⟨s', ⟨h2, h1⟩, rfl⟩

end SingularInstanton.FigureEight
