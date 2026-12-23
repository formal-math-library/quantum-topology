/-
Functions on open sets of the plane whose weak derivatives grow slowly in small discs.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.DiscKernel
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Morrey's criterion

If the integrals of the weak derivatives of a function over small discs are bounded by a power of
the radius that is greater than one, then its means over discs converge uniformly, and the function
is continuous up to a null set.

## Main results

* `EmbeddedContact.exists_continuousOn_ae_eq`: this criterion.
-/

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace EmbeddedContact

/-- Means with kernels that concentrate at a point converge at Lebesgue points. -/
theorem ae_tendsto_integral_kernel {f : ℂ → ℝ} (hf : Integrable f) {B : ℝ} {κ : ℕ → ℂ → ℝ}
    (hκc : ∀ n, Continuous (κ n)) (hκB : ∀ n u, |κ n u| ≤ B * 4 ^ n)
    (hκ0 : ∀ n u, (1 / 2) ^ n ≤ ‖u‖ → κ n u = 0) (hκ1 : ∀ n, ∫ u, κ n u = 1) :
    ∀ᵐ x, Tendsto (fun n => ∫ w, κ n (w - x) * f w) atTop (𝓝 (f x)) := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hκB 0 0)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hf.locallyIntegrable 1] with x hx
  have h1 := hx (l := atTop) (fun _ : ℕ => x) (fun n => (1 / 2) ^ n) ?_
    (.of_forall fun n => by simp)
  · have h2 (n : ℕ) : |(∫ w, κ n (w - x) * f w) - f x| ≤
        B * π * ⨍ w in closedBall x ((1 / 2) ^ n), ‖f w - f x‖ := by
      have h3 : Integrable fun w => κ n (w - x) := by
        refine ((hκc n).integrable_of_hasCompactSupport (HasCompactSupport.intro
          (isCompact_closedBall (0 : ℂ) ((1 / 2) ^ n)) fun u hu => hκ0 n u ?_)).comp_sub_right x
        rw [mem_closedBall_zero_iff, not_le] at hu
        exact hu.le
      have h4 : Integrable fun w => κ n (w - x) * f w :=
        hf.bdd_mul ((hκc n).comp (by fun_prop)).aestronglyMeasurable (c := B * 4 ^ n)
          (.of_forall fun w => hκB n _)
      have h5 : (∫ w, κ n (w - x) * f w) - f x = ∫ w, κ n (w - x) * (f w - f x) := by
        have h6 : ∫ w, κ n (w - x) * f x = f x := by
          rw [integral_mul_const, integral_sub_right_eq_self (κ n), hκ1, one_mul]
        conv_lhs => rw [← h6]
        rw [← integral_sub h4 (h3.mul_const _)]
        congr with w
        ring
      have h6 : IntegrableOn (fun w => ‖f w - f x‖) (closedBall x ((1 / 2) ^ n)) :=
        (hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
      have h7 : volume.real (closedBall x ((1 / 2) ^ n)) = π * (1 / 4) ^ n := by
        rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
        simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
        norm_num
        ring
      rw [h5, setAverage_eq, h7, smul_eq_mul, ← Real.norm_eq_abs,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x ((1 / 2) ^ n))
          fun w hw => by
            rw [mem_closedBall, dist_eq_norm, not_le] at hw
            rw [hκ0 n _ hw.le, zero_mul]]
      calc ‖∫ w in closedBall x ((1 / 2) ^ n), κ n (w - x) * (f w - f x)‖ ≤
            ∫ w in closedBall x ((1 / 2) ^ n), B * 4 ^ n * ‖f w - f x‖ :=
            norm_integral_le_of_norm_le (h6.const_mul _) (.of_forall fun w => by
              rw [norm_mul]
              gcongr
              exact hκB n _)
        _ = _ := by
            rw [integral_const_mul]
            have h8 : (π * (1 / 4) ^ n)⁻¹ = π⁻¹ * 4 ^ n := by
              rw [mul_inv, ← inv_pow]
              norm_num
            rw [h8]
            field_simp
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) h2 ?_
    simpa using h1.const_mul (B * π)
  · exact tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num), .of_forall fun n => by simp⟩

/-- **Morrey's criterion.**  A function on an open set of the plane is continuous, up to a null
set, if the integrals of its weak derivatives over small discs are bounded by a power of the radius
that is greater than one. -/
theorem exists_continuousOn_ae_eq {S g : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hS : IntegrableOn S Ω)
    (hg : IntegrableOn g Ω) (hV : ∀ V : ℂ → ℂ, ContDiff ℝ ∞ V → HasCompactSupport V →
      tsupport V ⊆ Ω → |∫ x in Ω, ((fderiv ℝ V x 1).re + (fderiv ℝ V x I).im) * S x| ≤
        ∫ x in Ω, ‖V x‖ * g x)
    (hgr : ∀ x₀ ∈ Ω, ∃ r C δ : ℝ, 0 < r ∧ 0 < δ ∧ ball x₀ (2 * r) ⊆ Ω ∧ ∀ x ∈ ball x₀ r, ∀ s,
      0 < s → s < r → ∫ w in ball x s, |g w| ≤ C * (s * s ^ δ)) :
    ∃ S₁ : ℂ → ℝ, ContinuousOn S₁ Ω ∧ ∀ᵐ x, x ∈ Ω → S₁ x = S x := by
  obtain ⟨B, κ, V, hB, hκc, hκB, hκ0, hκ1, hVs, hVB, hVt, hd⟩ := exists_kernel_seq
  set A : ℕ → ℂ → ℝ := fun n x => ∫ w in Ω, κ n (w - x) * S w with hA
  have hAc (n : ℕ) : Continuous (A n) := by
    refine continuous_of_dominated (bound := fun w => B * 4 ^ n * ‖S w‖) (fun x => ?_)
      (fun x => .of_forall fun w => ?_) (hS.norm.const_mul _) (.of_forall fun w => ?_)
    · exact ((hκc n).comp (by fun_prop)).aestronglyMeasurable.mul hS.aestronglyMeasurable
    · rw [norm_mul]
      gcongr
      exact hκB n _
    · exact ((hκc n).comp (by fun_prop)).mul continuous_const
  have h1 (n : ℕ) (x : ℂ) (hx : ball x ((1 / 2) ^ n) ⊆ Ω) :
      |A n x - A (n + 1) x| ≤ B * 2 ^ n * ∫ w in ball x ((1 / 2) ^ n), |g w| := by
    have e1 (m : ℕ) : IntegrableOn (fun w => κ m (w - x) * S w) Ω :=
      hS.bdd_mul ((hκc m).comp (by fun_prop)).aestronglyMeasurable (c := B * 4 ^ m)
        (.of_forall fun w => hκB m _)
    have e2 : ContDiff ℝ ∞ fun w => V n (w - x) := (hVs n).comp (contDiff_id.sub contDiff_const)
    have e3 : tsupport (fun w => V n (w - x)) ⊆ ball x ((1 / 2) ^ n) := by
      have e4 : tsupport (fun w => V n (w - x)) ⊆ (fun w => w - x) ⁻¹' tsupport (V n) :=
        closure_minimal (fun w hw => subset_tsupport (V n) hw)
          ((isClosed_tsupport (V n)).preimage (by fun_prop))
      intro w hw
      have e5 := hVt n (e4 hw)
      rwa [mem_ball_zero_iff, ← dist_eq_norm] at e5
    have e4 := hV _ e2 ((isCompact_closedBall x ((1 / 2) ^ n)).of_isClosed_subset
      (isClosed_tsupport _) (e3.trans ball_subset_closedBall)) (e3.trans hx)
    have e5 : A n x - A (n + 1) x = ∫ w in Ω, ((fderiv ℝ (fun w => V n (w - x)) w 1).re +
        (fderiv ℝ (fun w => V n (w - x)) w I).im) * S w := by
      rw [hA, ← integral_sub (e1 n) (e1 (n + 1))]
      congr with w
      rw [fderiv_comp_sub, hd]
      ring
    have e6 : IntegrableOn (fun w => ‖V n (w - x)‖ * g w) Ω :=
      hg.bdd_mul e2.continuous.norm.aestronglyMeasurable (c := B * 2 ^ n)
        (.of_forall fun w => by rw [norm_norm]; exact hVB n _)
    have e7 : IntegrableOn ((ball x ((1 / 2) ^ n)).indicator fun w => B * 2 ^ n * |g w|) Ω :=
      (hg.norm.const_mul _).indicator measurableSet_ball
    rw [e5]
    refine e4.trans ((integral_mono e6 e7 fun w => ?_).trans ?_)
    · by_cases hw : w ∈ ball x ((1 / 2) ^ n)
      · rw [indicator_of_mem hw]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hVB n _) (abs_nonneg _))
      · rw [indicator_of_notMem hw, image_eq_zero_of_notMem_tsupport fun h => hw (e3 h)]
        simp
    · rw [setIntegral_indicator measurableSet_ball, inter_eq_right.2 hx, integral_const_mul]
  have h2 : ∀ x₀ ∈ Ω, ∃ (r D q : ℝ) (n₀ : ℕ), 0 < r ∧ 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ ball x₀ r, ∀ n,
      dist (A (n + n₀) x) (A (n + 1 + n₀) x) ≤ D * q ^ n := by
    intro x₀ hx₀
    obtain ⟨r, C, δ, hr, hδ, hrΩ, hC⟩ := hgr x₀ hx₀
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hr (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨r, B * C * ((1 / 2) ^ δ) ^ n₀, (1 / 2) ^ δ, n₀, hr, by positivity,
      Real.rpow_lt_one (by norm_num) (by norm_num) hδ, fun x hx n => ?_⟩
    have e1 : ((1 / 2) ^ (n + n₀) : ℝ) < r :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp)).trans_lt hn₀
    have e2 : ball x ((1 / 2) ^ (n + n₀)) ⊆ Ω := fun w hw => hrΩ (by
      rw [mem_ball] at hw hx ⊢
      linarith [dist_triangle w x x₀])
    rw [Real.dist_eq, show n + 1 + n₀ = n + n₀ + 1 by ring]
    have e3 : ((1 / 2 : ℝ) ^ (n + n₀)) ^ δ = ((1 / 2) ^ δ) ^ (n + n₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have e4 : (2 : ℝ) ^ (n + n₀) * (1 / 2) ^ (n + n₀) = 1 := by
      rw [← mul_pow]
      norm_num
    calc |A (n + n₀) x - A (n + n₀ + 1) x| ≤ B * 2 ^ (n + n₀) * (C * ((1 / 2) ^ (n + n₀) *
          ((1 / 2) ^ (n + n₀)) ^ δ)) := by
          refine (h1 _ x e2).trans ?_
          gcongr
          exact hC x hx _ (by positivity) e1
      _ = B * C * ((1 / 2) ^ δ) ^ n₀ * ((1 / 2) ^ δ) ^ n := by
          rw [e3]
          linear_combination (B * C * ((1 / 2) ^ δ) ^ (n + n₀)) * e4
  have h3 : ∀ x ∈ Ω, Tendsto (fun n => A n x) atTop (𝓝 (limUnder atTop fun n => A n x)) := by
    intro x hx
    obtain ⟨r, D, q, n₀, hr, hq0, hq1, h3⟩ := h2 x hx
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q D hq1
      (h3 x (mem_ball_self hr)))
    exact tendsto_nhds_limUnder ⟨a, (tendsto_add_atTop_iff_nat n₀).1 ha⟩
  refine ⟨fun x => limUnder atTop fun n => A n x, fun x₀ hx₀ => ?_, ?_⟩
  · obtain ⟨r, D, q, n₀, hr, hq0, hq1, h4⟩ := h2 x₀ hx₀
    have h5 : TendstoUniformlyOn (fun n x => A (n + n₀) x) (fun x => limUnder atTop fun n => A n x)
        atTop (ball x₀ r ∩ Ω) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h6 : Tendsto (fun n => D * q ^ n / (1 - q)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul D).div_const (1 - q)
      filter_upwards [h6.eventually (gt_mem_nhds hε)] with n hn x hx
      rw [dist_comm]
      exact (dist_le_of_le_geometric_of_tendsto q D hq1 (h4 x hx.1)
        ((tendsto_add_atTop_iff_nat n₀).2 (h3 x hx.2)) n).trans_lt hn
    exact ((h5.continuousOn (.of_forall fun n => (hAc _).continuousOn)).continuousAt
      (inter_mem (ball_mem_nhds x₀ hr) (hΩ.mem_nhds hx₀))).continuousWithinAt
  · filter_upwards [ae_tendsto_integral_kernel (hS.integrable_indicator hΩ.measurableSet) hκc hκB
      hκ0 hκ1] with x hx hxΩ
    rw [indicator_of_mem hxΩ] at hx
    refine tendsto_nhds_unique (h3 x hxΩ) (hx.congr fun n => ?_)
    simp only [hA]
    rw [← integral_indicator hΩ.measurableSet]
    congr with w
    by_cases hw : w ∈ Ω <;> simp [hw]

end EmbeddedContact
