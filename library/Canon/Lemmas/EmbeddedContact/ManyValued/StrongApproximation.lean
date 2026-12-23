/-
Smooth approximation of continuous functions on the plane with square integrable weak derivatives.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakDerivative
import Canon.Lemmas.MeasurableRiemannMapping.Jacobian

/-!
# Smooth approximation

Near a compact set a continuous function on the plane with square integrable weak derivatives is a
uniform limit of smooth functions whose derivatives converge in square mean.

## Main results

* `EmbeddedContact.exists_smooth_approx`: the approximation.
-/

open Complex MeasureTheory Metric Set Filter Topology
open MeasurableRiemann StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {u p q : ℂ → ℂ}

/-- The weak derivatives along vectors. -/
theorem isWeakDeriv_of_hasWeakWirtinger (hu : Continuous u) (h : HasWeakWirtinger u p q) (ρ : ℝ)
    (v : ℂ) : IsWeakDeriv ρ v u fun x => p x * v + q x * conj v where
  continuousOn := hu.continuousOn
  memLp := by
    have h1 := (h.memLp_left _ (isCompact_closedBall 0 ρ)).mul_const v
    have h2 := (h.memLp_right _ (isCompact_closedBall 0 ρ)).mul_const (conj v)
    exact (h1.add h2).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  integral_eq φ hφ hc _ := by
    obtain ⟨h1, h2⟩ := continuous_wirtinger_of_contDiff (hφ.of_le (by simp))
    obtain ⟨s1, s2⟩ := hasCompactSupport_wirtinger hc
    have i1 : Integrable fun x => u x * wirtinger φ x * v :=
      ((hu.mul h1).integrable_of_hasCompactSupport s1.mul_left).mul_const v
    have i2 : Integrable fun x => u x * wirtingerBar φ x * conj v :=
      ((hu.mul h2).integrable_of_hasCompactSupport s2.mul_left).mul_const _
    have i3 : Integrable fun x => p x * φ x * v := by
      simpa only [mul_comm (φ _)] using
        (memLp_continuous_mul hφ.continuous hc h.memLp_left).2.mul_const v
    have i4 : Integrable fun x => q x * φ x * conj v := by
      simpa only [mul_comm (φ _)] using
        (memLp_continuous_mul hφ.continuous hc h.memLp_right).2.mul_const (conj v)
    simp only [fderiv_apply_eq, mul_add, add_mul, ← mul_assoc, mul_right_comm _ _ (φ _)]
    rw [integral_add i1 i2, integral_add i3 i4, integral_mul_const, integral_mul_const,
      integral_mul_const, integral_mul_const, h.integral_left φ hφ hc, h.integral_right φ hφ hc]
    ring

/-- **Smooth approximation** of a function and its weak derivatives near a compact set. -/
theorem exists_smooth_approx (hu : Continuous u) (h : HasWeakWirtinger u p q) {S : Set ℂ}
    (hS : IsCompact S) : ∃ f : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n, ∀ x ∈ S, ‖f n x - u x‖ ≤ 1 / (n + 1)) ∧ ∀ v, Tendsto (fun n =>
        ∫ x in S, ‖fderiv ℝ (f n) x v - (p x * v + q x * conj v)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨R, hR, hSR⟩ := hS.isBounded.subset_closedBall_lt 0 0
  set χ : ContDiffBump (0 : ℂ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  set X : ℂ → ℂ := fun x => (χ x : ℂ)
  have hX : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp χ.contDiff
  have hXc : HasCompactSupport X := χ.hasCompactSupport.comp_left ofReal_zero
  have hXρ : tsupport X ⊆ ball 0 (R + 3) := by
    refine (closure_mono (Function.support_comp_subset ofReal_zero χ)).trans ?_
    rw [← tsupport, χ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [χ]; linarith)
  have hX1 : ∀ x ∈ S, X x = 1 ∧ fderiv ℝ X x = 0 := fun x hx => by
    have h1 : X =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (lt_add_one R) (hSR hx))]
        with z hz
      simp only [X]
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), ofReal_one]
    exact ⟨h1.eq_of_nhds, by rw [h1.fderiv_eq]; simp⟩
  set b : ℂ → ℂ := fun x => u x * X x
  have hb : Continuous b := hu.mul hX.continuous
  have hbc : HasCompactSupport b := hXc.mul_left
  have hb2 : MemLp b 2 volume := hb.memLp_of_hasCompactSupport hbc
  have huc : UniformContinuous b := hbc.uniformContinuous_of_continuous hb
  choose δ hδ hδb using fun n : ℕ => Metric.uniformContinuous_iff.1 huc (1 / (n + 1))
    Nat.one_div_pos_of_nat
  set ε : ℕ → ℝ := fun n => min (δ n) (1 / (n + 1))
  have hε : ∀ n, 0 < ε n := fun n => lt_min (hδ n) Nat.one_div_pos_of_nat
  have hεt : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨squeeze_zero (fun n => (hε n).le) (fun n => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hε⟩
  refine ⟨fun n => DiracSystem.mollify volume (ε n) b, fun n => DiracSystem.contDiff_mollify (hε n)
    hb.locallyIntegrable, fun n x hx => ?_, fun v => ?_⟩
  · have h1 : b x = u x := by simp only [b, (hX1 x hx).1, mul_one]
    rw [← h1, ← dist_eq_norm]
    refine dist_convolution_le (by positivity) (R := ε n) (fun z hz => ?_)
      (DiracSystem.mollifier_nonneg (hε n)) (DiracSystem.integral_mollifier (hε n))
      hb.aestronglyMeasurable fun z hz => ?_
    · by_contra h2
      exact hz (DiracSystem.mollifier_eq_zero (hε n) (by simpa using h2))
    · exact (hδb n (hz.trans_le (min_le_left _ _))).le
  · obtain ⟨h1, h2⟩ := (isWeakDeriv_of_hasWeakWirtinger hu h (R + 3) v).hasWeakDeriv_mul hX hXc hXρ
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_)
      ((DiracSystem.tendsto_integral_norm_sq_mollify_sub h1).comp hεt)
    refine (setIntegral_congr_fun hS.measurableSet fun x hx => ?_).trans_le
      (setIntegral_le_integral ((DiracSystem.memLp_mollify (hε n) h1).1.sub h1).norm.integrable_sq
        (.of_forall fun x => sq_nonneg _))
    simp only [b]
    rw [h2.fderiv_mollify hb2 h1 (hε n)]
    simp [hX1 x hx]

end EmbeddedContact
