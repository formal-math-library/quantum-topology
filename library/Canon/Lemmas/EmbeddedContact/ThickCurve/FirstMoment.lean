/-
The first absolute moment of nearly positive forms with integral values.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Concentration
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearlyPositive
import Canon.Lemmas.EmbeddedContact.ThickCurve.StripForm
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The first absolute moment

A closed two-form over a disc is nearly positive, its integrals over the fibres are one, and its
integrals over large discs across its support are integers. If its first moment in the fibres is
nearly constant, then most of the form is near this constant.

## Main result

* `EmbeddedContact.IsStripForm.setIntegral_norm_sub_mul_le`: the first absolute moment is small.
-/

open Complex MeasureTheory Metric Set
open scoped Convolution Real

noncomputable section

namespace EmbeddedContact

/-- The integral of the masses of discs. -/
private theorem setIntegral_mass_le {h : ℂ × ℂ → ℝ} (h0 : ∀ p, 0 ≤ h p) (hi : Integrable h) {d : ℝ}
    (hd : 0 ≤ d) (S : Set ℂ) : IntegrableOn (fun w => ∫ q in ball w d ×ˢ univ, h q) S ∧
      ∫ w in S, ∫ q in ball w d ×ˢ univ, h q ≤ π * d ^ 2 * ∫ q, h q := by
  let g (w : ℂ) : ℝ := ∫ z, h (w, z)
  let k : ℂ → ℝ := (ball 0 d).indicator 1
  have hg : Integrable g := hi.integral_prod_left
  have hk : Integrable k := (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_const measure_ball_lt_top.ne)
  have h1 (w : ℂ) : ∫ q in ball w d ×ˢ univ, h q =
      (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) w := by
    rw [(setIntegral_strip hi.integrableOn).2.2, convolution_def,
      ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [ContinuousLinearMap.mul_apply', k, indicator, mem_ball, dist_eq_norm, sub_zero,
      norm_sub_rev w v, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rfl
  simp only [h1]
  have hc : Integrable (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) :=
    hg.integrable_convolution _ hk
  refine ⟨hc.integrableOn, (setIntegral_le_integral hc (.of_forall fun w => ?_)).trans_eq ?_⟩
  · rw [← h1]
    exact integral_nonneg h0
  · have h2 : ∫ w, k w = π * d ^ 2 := by
      rw [integral_indicator_one measurableSet_ball, Measure.real, Complex.volume_ball]
      simp [hd, mul_comm]
    rw [integral_convolution _ hg hk, h2, ContinuousLinearMap.mul_apply', mul_comm]
    exact congrArg _ (integral_prod h hi).symm

namespace IsStripForm

/-- One fibre. -/
private theorem integral_fibre_le {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {r δ : ℝ}
    (hτ : IsStripForm τ r δ) (h1 : ∫ z, τ (0, z) ![(0, 1), (0, I)] = 1) {w : ℂ} (hw : w ∈ ball 0 r)
    {e : ℂ → ℝ} (he : Integrable e) (hp : ∀ z, IsNearlyPositive (τ (w, z)) (e z)) {c : ℂ}
    {A R s : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z, A < ‖z - c‖ → τ (w, z) = 0 ∧ e z = 0) (hs : 0 < s)
    (hR : 2 * s ≤ R) (hAR : A ^ 2 ≤ 2 * R * s) {h : ℂ × ℂ → ℝ} (h0 : ∀ p, 0 ≤ h p)
    (hi : Integrable h) {Z : Set (ℂ × ℂ)} {d m : ℝ} {n : ℕ} (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    (hns : 2 * d * n ≤ s) (hZ : ∀ z, (w, z) ∈ Z → m ≤ ∫ q in ball (w, z) d, h q)
    (hk : ∀ (a : ℂ) (ρ : ℝ), ‖a - c‖ = R → R - 2 * s ≤ ρ → ρ ≤ R - s →
      (∀ z, ‖z - a‖ = ρ → (w, z) ∉ Z) →
        ∃ k : ℤ, ∫ z in ball a ρ, τ (w, z) ![(0, 1), (0, I)] = k) :
    ∫ z, ‖z - c‖ * (τ (w, z) ![(0, 1), (0, I)] + e z) ≤
      5 * s + (5 * s + 5 * A + 8 * A ^ 2 / s) * (∫ z, e z) +
        A / (n * m) * (∫ q in ball w d ×ˢ univ, h q) + 4 * A / s * ‖fibreMoment τ w - c‖ := by
  have hμ := hτ.integrable_apply hw (0, 1) (0, I)
  have hμ1 : ∫ z, τ (w, z) ![(0, 1), (0, I)] = 1 := by rw [hτ.integral_fibre_eq hw, h1]
  have he0 : 0 ≤ ∫ z, e z := integral_nonneg fun z => (hp z).nonneg
  have hN0 : 0 ≤ ∫ q in ball w d ×ˢ univ, h q := integral_nonneg h0
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hA2 : 0 ≤ 8 * A ^ 2 / s * ∫ z, e z := by positivity
  have hN : 0 ≤ A / (n * m) * ∫ q in ball w d ×ˢ univ, h q := by positivity
  have hf : 0 ≤ 4 * A / s * ‖fibreMoment τ w - c‖ := by positivity
  by_cases hgood : (∫ z, e z) < 1 ∧ A * ∫ z, e z ≤ s / 4 ∧ ‖fibreMoment τ w - c‖ ≤ s / 4 ∧
      ∫ q in ball w d ×ˢ univ, h q < n * m
  · obtain ⟨hg1, hg2, hg3, hg4⟩ := hgood
    refine (integral_norm_mul_le (m := fun z => τ (w, z) ![(0, 1), (0, I)])
      (fun z => (hp z).nonneg) (fun z => (hp z).vertical_nonneg) hμ he hμ1 hs hA0
      (fun z hz => ?_) hR hAR (fun u hu => ?_) hg3 hg1 hg2).trans ?_
    · obtain ⟨h2, h3⟩ := hA z hz
      exact ⟨by rw [h2]; rfl, h3⟩
    · obtain ⟨j, hj, hj'⟩ := exists_forall_norm_sub_ne h0 hi (S := {z | (w, z) ∈ Z}) (c + R * u)
        (R - 2 * s) hZ hg4
      have h2 : (j : ℝ) ≤ n := by exact_mod_cast hj.le
      have h3 : 2 * d * j ≤ 2 * d * n := by gcongr
      have h4 : 0 ≤ 2 * d * j := by positivity
      refine ⟨R - 2 * s + 2 * d * j, by linarith, by linarith, hk _ _ ?_ (by linarith)
        (by linarith) fun z hz hzZ => hj' z hzZ hz⟩
      rw [add_sub_cancel_left, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    · linarith [mul_nonneg hA0 he0]
  · have h2 : ∫ z, ‖z - c‖ * (τ (w, z) ![(0, 1), (0, I)] + e z) ≤ A * (1 + ∫ z, e z) := by
      rw [← hμ1, ← integral_add hμ he, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (norm_nonneg _)
        (hp z).vertical_nonneg) ((hμ.add he).const_mul A) (.of_forall fun z => ?_)
      rcases lt_or_ge A ‖z - c‖ with h3 | h3
      · obtain ⟨h4, h5⟩ := hA z h3
        simp [h4, h5]
      · exact mul_le_mul_of_nonneg_right h3 (hp z).vertical_nonneg
    have h3 : 0 ≤ A * ∫ z, e z := mul_nonneg hA0 he0
    have h4 : 0 ≤ s * ∫ z, e z := mul_nonneg hs.le he0
    have h5 (h : s / 4 < A * ∫ z, e z) : A ≤ 8 * A ^ 2 / s * ∫ z, e z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      nlinarith
    refine h2.trans ?_
    simp only [not_and_or, not_lt, not_le] at hgood
    rcases hgood with h6 | h6 | h6 | h6
    · rcases lt_or_ge (s / 4) (A * ∫ z, e z) with h7 | h7
      · linarith [h5 h7]
      · nlinarith
    · linarith [h5 h6]
    · have h7 : A ≤ 4 * A / s * ‖fibreMoment τ w - c‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs]
        nlinarith
      linarith
    · have h7 : A ≤ A / (n * m) * ∫ q in ball w d ×ˢ univ, h q := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h6 hA0
      linarith

/-- **The first absolute moment** of a nearly positive form with integral values is small if the
first moment is nearly constant. -/
theorem setIntegral_norm_sub_mul_le {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {r δ : ℝ}
    (hτ : IsStripForm τ r δ) (h1 : ∫ z, τ (0, z) ![(0, 1), (0, I)] = 1) {t : ℝ} (ht : 0 < t)
    (htr : 3 * t < r) {e : ℂ × ℂ → ℝ} (he : IntegrableOn e (ball 0 (2 * t) ×ˢ univ))
    (hp : ∀ p : ℂ × ℂ, ‖p.1‖ < 2 * t → IsNearlyPositive (τ p) (e p)) {c : ℂ} {A R s : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ p : ℂ × ℂ, ‖p.1‖ < 2 * t → A < ‖p.2 - c‖ → τ p = 0 ∧ e p = 0)
    (hs : 0 < s) (hR : 2 * s ≤ R) (hAR : A ^ 2 ≤ 2 * R * s) {Z : Set (ℂ × ℂ)} {d m : ℝ} {n : ℕ}
    (hd : 0 < d) (hdt : d ≤ t) (hm : 0 < m) (hn : 0 < n) (hns : 2 * d * n ≤ s)
    (hZ : ∀ p ∈ Z, ‖p.1‖ < 2 * t → m ≤ ∫ q in ball p d, ‖τ q‖)
    (hk : ∀ (w a : ℂ) (ρ : ℝ), ‖w‖ < 2 * t → ‖a - c‖ = R → R - 2 * s ≤ ρ → ρ ≤ R - s →
      (∀ z, ‖z - a‖ = ρ → (w, z) ∉ Z) →
        ∃ k : ℤ, ∫ z in ball a ρ, τ (w, z) ![(0, 1), (0, I)] = k) :
    ∫ p in ball 0 (2 * t) ×ˢ univ, ‖p.2 - c‖ * (τ p ![(0, 1), (0, I)] + e p) ≤
      20 * π * s * t ^ 2 +
        (5 * s + 5 * A + 8 * A ^ 2 / s) * (∫ p in ball 0 (2 * t) ×ˢ univ, e p) +
        A * π * d ^ 2 / (n * m) * (∫ p in ball 0 (3 * t) ×ˢ univ, ‖τ p‖) +
        4 * A / s * ∫ w in ball 0 (2 * t), ‖fibreMoment τ w - c‖ := by
  set D := ball (0 : ℂ) (2 * t) ×ˢ (univ : Set ℂ) with hD
  set D' := ball (0 : ℂ) (3 * t) ×ˢ (univ : Set ℂ) with hD'
  have hDm : MeasurableSet D := measurableSet_ball.prod .univ
  have hD'm : MeasurableSet D' := measurableSet_ball.prod .univ
  let h : ℂ × ℂ → ℝ := D'.indicator fun p => ‖τ p‖
  have hh0 (p : ℂ × ℂ) : 0 ≤ h p := indicator_nonneg (fun _ _ => norm_nonneg _) p
  have hhi : Integrable h := (integrable_indicator_iff hD'm).2 (hτ.integrableOn htr).norm
  have hμ : IntegrableOn (fun p => τ p ![(0, 1), (0, I)] + e p) D :=
    (hτ.integrableOn_apply (by linarith) _ _).add he
  have hX : IntegrableOn (fun p => ‖p.2 - c‖ * (τ p ![(0, 1), (0, I)] + e p)) D := by
    refine (hμ.norm.const_mul A).mono' ((by fun_prop : AEStronglyMeasurable
      (fun p : ℂ × ℂ => ‖p.2 - c‖) (volume.restrict D)).mul hμ.aestronglyMeasurable)
      ((ae_restrict_iff' hDm).2 (.of_forall fun p h => ?_))
    rw [norm_mul, norm_norm]
    rcases lt_or_ge A ‖p.2 - c‖ with h1 | h1
    · obtain ⟨h2, h3⟩ := hA p (mem_ball_zero_iff.1 h.1) h1
      simp [h2, h3]
    · exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  obtain ⟨hX1, hX2, hX3⟩ := setIntegral_strip hX
  obtain ⟨he1, he2, he3⟩ := setIntegral_strip he
  obtain ⟨hN1, hN2⟩ := setIntegral_mass_le hh0 hhi hd.le (ball 0 (2 * t))
  have hf : IntegrableOn (fun w => ‖fibreMoment τ w - c‖) (ball 0 (2 * t)) :=
    (((hτ.contDiffOn_fibreMoment.continuousOn.sub continuousOn_const).norm.mono
      (closedBall_subset_ball (by linarith))).integrableOn_compact
        (isCompact_closedBall 0 (2 * t))).mono_set ball_subset_closedBall
  have hc : IntegrableOn (fun _ : ℂ => 5 * s) (ball 0 (2 * t)) :=
    integrableOn_const measure_ball_lt_top.ne
  have hle : ∫ w in ball 0 (2 * t), ∫ z, ‖z - c‖ * (τ (w, z) ![(0, 1), (0, I)] + e (w, z)) ≤
      ∫ w in ball 0 (2 * t), (5 * s + (5 * s + 5 * A + 8 * A ^ 2 / s) * (∫ z, e (w, z)) +
        A / (n * m) * (∫ q in ball w d ×ˢ univ, h q) + 4 * A / s * ‖fibreMoment τ w - c‖) := by
    refine integral_mono_ae hX2 (((hc.add (he2.const_mul _)).add (hN1.const_mul _)).add
      (hf.const_mul _)) ?_
    filter_upwards [he1, ae_restrict_mem measurableSet_ball] with w hw hwt
    have hwt' := mem_ball_zero_iff.1 hwt
    refine hτ.integral_fibre_le h1 (ball_subset_ball (by linarith) hwt) hw
      (fun z => hp (w, z) hwt') hA0 (fun z => hA (w, z) hwt') hs hR hAR hh0 hhi hd hm hn hns
      (fun z hz => ?_) fun a ρ => hk w a ρ hwt'
    refine (hZ _ hz hwt').trans_eq (setIntegral_congr_fun measurableSet_ball fun q hq => ?_)
    have hq1 := (norm_fst_le (q - (w, z))).trans_lt (mem_ball_iff_norm.1 hq)
    have hq2 := norm_le_norm_add_norm_sub' q.1 w
    rw [Prod.fst_sub] at hq1
    have hqD : q ∈ D' := ⟨mem_ball_zero_iff.2 (by linarith), mem_univ _⟩
    simp only [h, indicator_of_mem hqD]
  rw [hX3]
  have hv : volume.real (ball (0 : ℂ) (2 * t)) = 4 * π * t ^ 2 := by
    rw [Measure.real, Complex.volume_ball]
    simp [mul_pow, ht.le]
    ring
  have hsum := (integral_add ((hc.add (he2.const_mul (5 * s + 5 * A + 8 * A ^ 2 / s))).add
    (hN1.const_mul (A / (n * m)))) (hf.const_mul (4 * A / s))).trans (congrArg (· + _)
      ((integral_add (hc.add (he2.const_mul (5 * s + 5 * A + 8 * A ^ 2 / s)))
        (hN1.const_mul (A / (n * m)))).trans (congrArg (· + _)
          (integral_add hc (he2.const_mul (5 * s + 5 * A + 8 * A ^ 2 / s))))))
  refine (hle.trans_eq hsum).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    setIntegral_const, hv, smul_eq_mul, ← he3, ← hD]
  rw [integral_indicator hD'm] at hN2
  have h2 : A / (n * m) * ∫ w in ball 0 (2 * t), ∫ q in ball w d ×ˢ univ, h q ≤
      A * π * d ^ 2 / (n * m) * ∫ p in D', ‖τ p‖ :=
    (mul_le_mul_of_nonneg_left hN2 (by positivity)).trans_eq (by ring)
  linarith

end IsStripForm

end EmbeddedContact
