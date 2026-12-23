/-
A full turn about a point of the plane cannot be undone away from the point.
-/
import Canon.Export.CGP.IsotopyOff
import Canon.Lemmas.Lasagna.Twist.Shells.Angles
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The full turn about a point

The plane is turned about the origin by an angle that falls from `2π` near the origin to `0` far
away.  The turn is the end of an isotopy that fixes the origin and moves points in a disc only, but
no isotopy that moves points only in a compact set without the origin ends there: the angle of the
image of a ray would be continuous, the same near the origin and far away.

## Main results

* `Export.exists_isotopy_not_isIsotopicToIdOff`: a compactly supported isotopy of the plane that
  fixes the origin, and whose end is not isotopic to the identity off the origin.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

/-- The angle of the turn at distance `√s` from the origin: `2π` near the origin, `0` far away. -/
def turnAngle (s : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition (2 - s)

/-- The turn of the plane by `t` times the angle. -/
def turnAbout (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((t * turnAngle (‖z‖ ^ 2) : ℝ) * Complex.I) * z

theorem norm_turnAbout (t : ℝ) (z : ℂ) : ‖turnAbout t z‖ = ‖z‖ := by
  rw [turnAbout, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem turnAbout_neg (t : ℝ) (z : ℂ) : turnAbout (-t) (turnAbout t z) = z := by
  rw [turnAbout, norm_turnAbout, turnAbout, ← mul_assoc, ← Complex.exp_add]
  simp

theorem contDiff_turnAbout : ContDiff ℝ ∞ fun p : ℝ × ℂ => turnAbout p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.1 * turnAngle (‖p.2‖ ^ 2) :=
    contDiff_fst.mul (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_snd.norm_sq ℝ))))
  exact (((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp).mul contDiff_snd

/-- The turn by `t` times the angle as a diffeomorphism. -/
def turnDiffeomorph (t : ℝ) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun := turnAbout t
  invFun := turnAbout (-t)
  left_inv := turnAbout_neg t
  right_inv z := by simpa using turnAbout_neg (-t) z
  contMDiff_toFun := (contDiff_turnAbout.comp (contDiff_prodMk_right t)).contMDiff
  contMDiff_invFun := (contDiff_turnAbout.comp (contDiff_prodMk_right (-t))).contMDiff

/-- The turns form an isotopy with support in a disc. -/
theorem isCompactlySupportedIsotopy_turnDiffeomorph :
    Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, ℂ) turnDiffeomorph := by
  refine ⟨?_, Diffeomorph.ext fun z => ?_, Metric.closedBall 0 2, isCompact_closedBall 0 2,
    fun t z hz => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_turnAbout.contMDiff
  · change turnAbout 0 z = z
    simp [turnAbout]
  · change turnAbout t z = z
    have h : 2 - ‖z‖ ^ 2 ≤ 0 := by
      rw [mem_closedBall_zero_iff, not_le] at hz
      nlinarith
    simp [turnAbout, turnAngle, Real.smoothTransition.zero_of_nonpos h]

/-- **A full turn about a point.**  The plane has a compactly supported isotopy whose stages fix the
origin and whose end is not isotopic to the identity in the complement of the origin. -/
theorem exists_isotopy_not_isIsotopicToIdOff :
    ∃ ψ : ℝ → ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, ℂ) ψ ∧
      (∀ t, ψ t 0 = 0) ∧ ¬ IsIsotopicToIdOff 𝓘(ℝ, ℂ) {0} (ψ 1) := by
  refine ⟨turnDiffeomorph, isCompactlySupportedIsotopy_turnDiffeomorph, fun t => mul_zero _, ?_⟩
  rintro ⟨φ, ⟨hφ, hφ0, -⟩, ⟨K, hK, hK0, hfix⟩, hφ1⟩
  -- the images of the positive ray never meet the origin
  have hzero : ∀ t, φ t 0 = 0 := fun t => hfix t 0 fun h => disjoint_left.1 hK0 h rfl
  have hf : Continuous fun p : ℝ × ℝ => φ p.1 (Real.exp p.2 : ℂ) :=
    hφ.continuous.comp (continuous_fst.prodMk
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)))
  obtain ⟨θ, hθ, hcs⟩ := Lasagna.exists_angle_plane hf fun p hp => by
    have := (φ p.1).injective (hp.trans (hzero p.1).symm)
    exact (Real.exp_pos p.2).ne' (by exact_mod_cast this)
  -- where a point of the ray stays, the angle is a multiple of `2π`
  have hcos : ∀ t s, φ t (Real.exp s : ℂ) = (Real.exp s : ℂ) → Real.cos (θ (t, s)) = 1 := by
    intro t s h
    have h1 := (hcs (t, s)).1
    simp only [h, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at h1
    exact mul_left_cancel₀ (Real.exp_pos s).ne' (by rw [← h1, mul_one])
  -- parameters near the origin and far away
  obtain ⟨s₀, hs₀, hs₀K⟩ : ∃ s : ℝ, s ≤ 0 ∧ (Real.exp s : ℂ) ∉ K := by
    obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0
      fun h => disjoint_left.1 hK0 h rfl
    refine ⟨min 0 (Real.log (ε / 2)), min_le_left _ _, hεK ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    calc Real.exp (min 0 (Real.log (ε / 2))) ≤ Real.exp (Real.log (ε / 2)) :=
          Real.exp_le_exp.2 (min_le_right _ _)
      _ = ε / 2 := Real.exp_log (half_pos hε)
      _ < ε := half_lt_self hε
  obtain ⟨s₁, hs₁, hs₁K⟩ : ∃ s : ℝ, 1 ≤ s ∧ (Real.exp s : ℂ) ∉ K := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨max 1 R, le_max_left _ _, fun h => ?_⟩
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at h1
    linarith [Real.add_one_le_exp (max 1 R), le_max_right 1 R]
  -- the angle is the same at the two ends of the image of the ray
  have hrow : ∀ s, (Real.exp s : ℂ) ∉ K → θ (1, s) = θ (0, s) := fun s hs =>
    Lasagna.eq_of_cos_eq_one (φ := fun t => θ (t, s))
      (hθ.comp (continuous_id.prodMk continuous_const)) (fun t => hcos t s (hfix t _ hs)) 1 0
  have hstart : θ (0, s₀) = θ (0, s₁) :=
    Lasagna.eq_of_cos_eq_one (φ := fun s => θ (0, s))
      (hθ.comp (continuous_const.prodMk continuous_id))
      (fun s => hcos 0 s (by rw [hφ0]; rfl)) s₀ s₁
  -- but it makes a full turn along it
  have hend := Lasagna.eq_of_cos_eq_one (φ := fun s => θ (1, s) - turnAngle (Real.exp s ^ 2))
    ((hθ.comp (continuous_const.prodMk continuous_id)).sub (continuous_const.mul
      (Real.smoothTransition.continuous.comp (continuous_const.sub (Real.continuous_exp.pow 2)))))
    (fun s => by
      have h1 : φ 1 (Real.exp s : ℂ) = turnAbout 1 (Real.exp s : ℂ) := congrFun hφ1 _
      have h2 := hcs (1, s)
      simp only [h1, norm_turnAbout, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at h2
      simp only [turnAbout, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
        Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, mul_comm _ (Real.exp s)] at h2
      have hne := (Real.exp_pos s).ne'
      rw [Real.cos_sub, ← mul_left_cancel₀ hne h2.1, ← mul_left_cancel₀ hne h2.2]
      linarith [Real.cos_sq_add_sin_sq (turnAngle (Real.exp s ^ 2))]) s₀ s₁
  have h0 : turnAngle (Real.exp s₀ ^ 2) = 2 * Real.pi := by
    rw [turnAngle, Real.smoothTransition.one_of_one_le, mul_one]
    nlinarith [Real.exp_pos s₀, Real.exp_le_one_iff.2 hs₀]
  have h1 : turnAngle (Real.exp s₁ ^ 2) = 0 := by
    rw [turnAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
    nlinarith [Real.add_one_le_exp s₁]
  simp only [h0, h1, hrow s₀ hs₀K, hrow s₁ hs₁K, hstart] at hend
  linarith [Real.pi_pos]

end Export

end
