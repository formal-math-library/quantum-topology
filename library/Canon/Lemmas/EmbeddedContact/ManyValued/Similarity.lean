/-
The similarity principle for several functions.
-/
import Canon.Lemmas.MeasurableRiemannMapping.CauchyTransform
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The similarity principle for several functions

Let `E` be a continuous vector-valued function on a disc with `|∂̄E| ≤ g |E|`, where the integral of
`g` over discs of radius `s` is at most a multiple of `s ^ (1 + δ)`.  Near the centre `E` is the sum
of a holomorphic function and of the Cauchy transform of `∂̄E`, which is small against `E`.  If `E`
vanishes at the centre, its quotient by the variable has the same properties.  So `E` vanishes near
the centre, or looks there like a multiple of a power.

## Main results

* `EmbeddedContact.exists_tendsto_of_norm_le`: the similarity principle.
-/

open Complex Filter MeasureTheory Metric Set Topology
open MeasurableRiemann StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

namespace EmbeddedContact

variable {m : ℕ} {E q : ℂ → Fin m → ℂ} {g : ℂ → ℝ} {C δ r ρ : ℝ}

/-- The Cauchy kernel against a function of small mass on small discs. -/
private theorem exists_lintegral_mul_inv_le (hδ : 0 < δ) (hg : Measurable g)
    (hgC : ∀ x s, 0 < s → ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (g w) ≤
      ENNReal.ofReal (C * s ^ (1 + δ))) :
    ∃ D, 0 ≤ D ∧ ∀ w s, 0 < s → ∫⁻ x in ball 0 r ∩ ball w s, ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤
      ENNReal.ofReal (D * s ^ δ) := by
  have h2 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ)
  refine ⟨4 * |C| * 2 ^ δ * (1 - 2 ^ (-δ))⁻¹,
    mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.2 h2.le)), fun w s hs => ?_⟩
  set t : ℕ → ℝ := fun k => s * 2 / 2 ^ k
  have ht : ∀ k, 0 < t k := fun k => by positivity
  have hcover : ∀ x ∈ ball w s, x ≠ w → ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤
      ∑' k : ℕ, (ball w (t k)).indicator
        (fun x => ENNReal.ofReal (4 / t k) * ENNReal.ofReal (g x)) x := fun x hx hne => by
    have hd : 0 < ‖w - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    have hds : ‖w - x‖ < s := by rwa [norm_sub_rev, ← dist_eq_norm]
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hd).2 hds.le) one_lt_two
    rw [le_div_iff₀ hd] at hk
    rw [div_lt_iff₀ hd] at hk'
    refine le_trans ?_ (ENNReal.le_tsum k)
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    rw [indicator_of_mem, mul_comm]
    · refine mul_le_mul_left ?_ _
      rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hd]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [t]
      rw [inv_le_comm₀ hd (by positivity), inv_div, div_div, div_le_iff₀ (by positivity)]
      rw [pow_succ] at hk'
      nlinarith
    · rw [mem_ball', dist_eq_norm, lt_div_iff₀ hp]
      nlinarith
  have hpow : ∀ k, t k ^ δ = 2 ^ δ * s ^ δ * (2 ^ (-δ)) ^ k := fun k => by
    simp only [t]
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hs.le zero_le_two,
      Real.rpow_neg zero_le_two, inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm δ, div_eq_mul_inv,
      mul_comm (s ^ δ)]
  have hm : ∀ k, Measurable fun x => ENNReal.ofReal (4 / t k) * ENNReal.ofReal (g x) := fun k =>
    hg.ennreal_ofReal.const_mul _
  calc ∫⁻ x in ball 0 r ∩ ball w s, ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹
      ≤ ∫⁻ x in ball 0 r ∩ ball w s, ∑' k : ℕ, (ball w (t k)).indicator
          (fun x => ENNReal.ofReal (4 / t k) * ENNReal.ofReal (g x)) x := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.inter measurableSet_ball),
          ae_restrict_of_ae (Measure.ae_ne volume w)] with x hx hne
        exact hcover x hx.2 hne
    _ = ∑' k : ℕ, ∫⁻ x in ball 0 r ∩ ball w s, (ball w (t k)).indicator
          (fun x => ENNReal.ofReal (4 / t k) * ENNReal.ofReal (g x)) x :=
        lintegral_tsum fun k => ((hm k).indicator measurableSet_ball).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * |C| * 2 ^ δ * s ^ δ * (2 ^ (-δ)) ^ k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
          lintegral_const_mul _ hg.ennreal_ofReal]
        calc _ ≤ ENNReal.ofReal (4 / t k) * ENNReal.ofReal (|C| * t k ^ (1 + δ)) := by
              refine mul_le_mul_right ((lintegral_mono_set ?_).trans ((hgC w (t k) (ht k)).trans
                (ENNReal.ofReal_le_ofReal ?_))) _
              · exact fun x hx => ⟨hx.2.1, hx.1⟩
              · exact mul_le_mul_of_nonneg_right (le_abs_self C) (by have := ht k; positivity)
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by have := ht k; positivity), Real.rpow_add (ht k),
                Real.rpow_one]
              congr 1
              rw [hpow]
              have := (ht k).ne'
              field_simp
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one (by positivity) h2).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one (by positivity) h2]
        congr 1
        ring

/-- The norm of an inverse. -/
private theorem enorm_inv_le (z : ℂ) : ‖z⁻¹‖ₑ ≤ ‖z‖ₑ⁻¹ := by
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · rw [enorm_inv h]

/-- The Cauchy transform on a disc. -/
private def transform (ρ : ℝ) (q : ℂ → Fin m → ℂ) (w : ℂ) : Fin m → ℂ :=
  (Real.pi : ℂ)⁻¹ • ∫ x in ball 0 ρ, (w - x)⁻¹ • q x

section Transform

variable {D M : ℝ}
  (hκ : ∀ w s, 0 < s → ∫⁻ x in ball 0 ρ ∩ ball w s, ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤
    ENNReal.ofReal (D * s ^ δ))
  (hqm : AEStronglyMeasurable q (volume.restrict (ball 0 ρ)))
  (hq : ∀ᵐ x ∂volume.restrict (ball 0 ρ), ‖q x‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (g x))
include hκ hq

/-- The integrand of the transform near a point. -/
private theorem lintegral_enorm_le (w : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in ball 0 ρ ∩ ball w s, ‖(w - x)⁻¹ • q x‖ₑ ≤
      ENNReal.ofReal M * ENNReal.ofReal (D * s ^ δ) := by
  refine le_trans ?_ (mul_le_mul_right (hκ w s hs) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hq] with x hx
  rw [enorm_smul, mul_comm ‖_‖ₑ, ← mul_assoc]
  exact mul_le_mul' hx (enorm_inv_le _)

include hqm

/-- The integrand of the transform is integrable. -/
private theorem integrable_transform (w : ℂ) :
    IntegrableOn (fun x => (w - x)⁻¹ • q x) (ball 0 ρ) := by
  refine ⟨(measurable_const.sub measurable_id).inv.aestronglyMeasurable.smul hqm, ?_⟩
  have hsub : ball 0 ρ ⊆ ball w (|ρ| + ‖w‖ + 1) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := norm_sub_le x w
    rw [sub_zero] at hx
    linarith [le_abs_self ρ]
  have h := lintegral_enorm_le hκ hq w (s := |ρ| + ‖w‖ + 1) (by positivity)
  rw [inter_eq_left.2 hsub] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- **The transform is continuous.** -/
private theorem continuous_transform (hδ : 0 < δ) (hi : IntegrableOn q (ball 0 ρ)) :
    Continuous (transform ρ q) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 2 * (|M| * (|D| * η ^ δ)) < ε := by
    have h : Tendsto (fun η : ℝ => 2 * (|M| * (|D| * η ^ δ))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => η ^ δ) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto
        rw [Real.zero_rpow hδ.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using ((h1.const_mul |D|).const_mul |M|).const_mul 2
    obtain ⟨η, h1, h2⟩ := ((h.eventually (eventually_lt_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  set k : ℂ → ℂ := fun x => conj x * ((max (‖x‖ ^ 2) (η ^ 2) : ℝ) : ℂ)⁻¹
  have hpos : ∀ x : ℂ, 0 < max (‖x‖ ^ 2) (η ^ 2) := fun x => lt_max_of_lt_right (by positivity)
  have hk : Continuous k := by
    refine continuous_conj.mul (Continuous.inv₀ (by fun_prop) fun x => ?_)
    exact_mod_cast (hpos x).ne'
  have hkn : ∀ x, ‖k x‖ = ‖x‖ / max (‖x‖ ^ 2) (η ^ 2) := fun x => by
    rw [norm_mul, RCLike.norm_conj, norm_inv, norm_real, Real.norm_of_nonneg (hpos x).le,
      div_eq_mul_inv]
  have hkη : ∀ x, ‖k x‖ ≤ η⁻¹ := fun x => by
    rw [hkn, div_le_iff₀ (hpos x), inv_mul_eq_div, le_div_iff₀ hη]
    rcases le_total ‖x‖ η with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have hkd : ∀ x, ‖x⁻¹ - k x‖ ≤ 2 * ‖x⁻¹‖ := fun x => by
    have h : ‖k x‖ ≤ ‖x⁻¹‖ := by
      rcases eq_or_ne x 0 with rfl | h
      · simp [k]
      · rw [hkn, norm_inv, div_le_iff₀ (hpos x), inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 h),
          ← sq]
        exact le_max_left _ _
    linarith [norm_sub_le x⁻¹ (k x)]
  have hk0 : ∀ x, η ≤ ‖x‖ → k x = x⁻¹ := fun x hx => by
    simp only [k]
    rw [max_eq_left (pow_le_pow_left₀ hη.le hx 2), inv_def x, normSq_eq_norm_sq, ofReal_inv]
  have hc : Continuous fun w => ∫ x in ball 0 ρ, k (w - x) • q x := by
    refine continuous_of_dominated (bound := fun x => η⁻¹ * ‖q x‖) (fun w => ?_) (fun w => ?_)
      (hi.norm.const_mul _) ?_
    · exact (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hqm
    · exact .of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hkη _) (norm_nonneg _)
    · exact .of_forall fun x => (hk.comp (by fun_prop)).smul continuous_const
  refine ⟨fun w => (Real.pi : ℂ)⁻¹ • ∫ x in ball 0 ρ, k (w - x) • q x,
    (continuous_const_smul _).comp hc, fun w => hεu ?_⟩
  have hi2 : IntegrableOn (fun x => k (w - x) • q x) (ball 0 ρ) :=
    (hi.norm.const_mul η⁻¹).mono'
      ((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hqm)
      (.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hkη _) (norm_nonneg _))
  rw [dist_eq_norm, transform, ← smul_sub,
    ← integral_sub (integrable_transform hκ hqm hq w) hi2]
  have hle : ‖∫ x in ball 0 ρ, ((w - x)⁻¹ • q x - k (w - x) • q x)‖ₑ ≤
      ENNReal.ofReal (2 * (|M| * (|D| * η ^ δ))) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ x in ball 0 ρ, ‖(w - x)⁻¹ • q x - k (w - x) • q x‖ₑ
        ≤ ∫⁻ x in ball 0 ρ, (ball w η).indicator (fun x => 2 * ‖(w - x)⁻¹ • q x‖ₑ) x := by
          refine lintegral_mono fun x => ?_
          rw [← sub_smul]
          by_cases hx : x ∈ ball w η
          · rw [indicator_of_mem hx, enorm_smul, enorm_smul, ← mul_assoc]
            refine mul_le_mul_left ?_ _
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_mul (by simp)]
            exact ENNReal.ofReal_le_ofReal (hkd _)
          · rw [mem_ball', dist_eq_norm, not_lt] at hx
            rw [hk0 _ hx]
            simp
      _ ≤ 2 * (ENNReal.ofReal M * ENNReal.ofReal (D * η ^ δ)) := by
          rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
            inter_comm, lintegral_const_mul' _ _ (by simp)]
          exact mul_le_mul_right (lintegral_enorm_le hκ hq w hη) _
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (abs_nonneg M),
            ENNReal.ofReal_ofNat]
          refine mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self M))
            (ENNReal.ofReal_le_ofReal ?_)) _
          exact mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
  rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  refine lt_of_le_of_lt ?_ (hle.trans_lt hηε)
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))

end Transform

/-- A continuous function on a disc that is holomorphic up to the transform of a term bounded by
it. -/
private def IsSolution (g : ℂ → ℝ) (ρ : ℝ) (E : ℂ → Fin m → ℂ) : Prop :=
  ContinuousOn E (closedBall 0 ρ) ∧ ∃ H q : ℂ → Fin m → ℂ, DiffContOnCl ℂ H (ball 0 ρ) ∧
    AEStronglyMeasurable q (volume.restrict (ball 0 ρ)) ∧
    (∀ᵐ x ∂volume.restrict (ball 0 ρ), ‖q x‖ₑ ≤ ENNReal.ofReal (g x) * ‖E x‖ₑ) ∧
    ∀ w ∈ closedBall 0 ρ, E w = H w + transform ρ q w

section Solution

variable {D : ℝ} (hρ : 0 < ρ) (hg : Measurable g)
  (hκ : ∀ w ∈ closedBall (0 : ℂ) ρ, ∫⁻ x in ball 0 ρ, ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤
    ENNReal.ofReal (1 / 4))
include hκ

/-- The bound of the transform. -/
private theorem norm_transform_le {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ᵐ x ∂volume.restrict (ball 0 ρ), ‖q x‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (g x))
    {w : ℂ} (hw : w ∈ closedBall 0 ρ) : ‖transform ρ q w‖ ≤ M / 4 := by
  have h : ‖∫ x in ball 0 ρ, (w - x)⁻¹ • q x‖ₑ ≤ ENNReal.ofReal (M / 4) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ x in ball 0 ρ, ‖(w - x)⁻¹ • q x‖ₑ
        ≤ ∫⁻ x in ball 0 ρ, ENNReal.ofReal M * (ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hq] with x hx
          rw [enorm_smul, mul_comm ‖_‖ₑ, ← mul_assoc]
          exact mul_le_mul' hx (enorm_inv_le _)
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (1 / 4) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hκ w hw) _
      _ = _ := by rw [← ENNReal.ofReal_mul hM]; congr 1; ring
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [transform, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))).trans h

include hρ in
/-- Solutions are bounded by their values on the boundary. -/
private theorem IsSolution.norm_le (h : IsSolution g ρ E) {B : ℝ}
    (hB : ∀ w ∈ sphere (0 : ℂ) ρ, ‖E w‖ ≤ B) {w : ℂ} (hw : w ∈ closedBall 0 ρ) : ‖E w‖ ≤ 2 * B := by
  obtain ⟨hE, H, q, hH, hqm, hq, heq⟩ := h
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn
    (nonempty_closedBall.2 hρ.le) hE.norm
  have hT : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖transform ρ q w‖ ≤ ‖E w₀‖ / 4 := fun w hw =>
    norm_transform_le hκ (norm_nonneg _) (by
      filter_upwards [hq, ae_restrict_mem measurableSet_ball] with x hx hxb
      rw [mul_comm]
      refine hx.trans (mul_le_mul_right ?_ _)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hmax (ball_subset_closedBall hxb))) hw
  have hHb : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖H w‖ ≤ B + ‖E w₀‖ / 4 := fun w hw => by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH (fun z hz => ?_)
      (by rwa [closure_ball _ hρ.ne'])
    rw [frontier_ball _ hρ.ne'] at hz
    have h1 := hT z (sphere_subset_closedBall hz)
    rw [← sub_eq_iff_eq_add.2 (heq z (sphere_subset_closedBall hz))]
    linarith [norm_sub_le (E z) (transform ρ q z), hB z hz]
  have h1 : ‖E w₀‖ ≤ B + ‖E w₀‖ / 4 + ‖E w₀‖ / 4 := by
    conv_lhs => rw [heq w₀ hw₀]
    exact (norm_add_le _ _).trans (add_le_add (hHb _ hw₀) (hT _ hw₀))
  exact (hmax hw).trans (by linarith)

/-- Two kernels against the coefficient. -/
private theorem lintegral_mul_inv_mul_inv_le (hg : Measurable g) (hρ : 0 < ρ) {w : ℂ}
    (hw : w ∈ closedBall 0 ρ) (hw0 : w ≠ 0) :
    ∫⁻ x in ball 0 ρ, ENNReal.ofReal (g x) * (‖x‖ₑ⁻¹ * ‖w - x‖ₑ⁻¹) ≤
      ENNReal.ofReal (1 / 2 * ‖w‖⁻¹) := by
  have h0 : ∀ x : ℂ, x ≠ 0 → x ≠ w →
      ‖x‖ₑ⁻¹ * ‖w - x‖ₑ⁻¹ ≤ ‖w‖ₑ⁻¹ * (‖0 - x‖ₑ⁻¹ + ‖w - x‖ₑ⁻¹) := fun x hx hxw => by
    have h1 := norm_pos_iff.2 hx
    have h2 := norm_pos_iff.2 (sub_ne_zero.2 hxw.symm)
    have h3 := norm_pos_iff.2 hw0
    rw [zero_sub, enorm_neg, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
      ← ENNReal.ofReal_inv_of_pos h3, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := norm_add_le x (w - x)
    rw [add_sub_cancel] at h4
    rw [inv_add_inv h1.ne' h2.ne', ← mul_inv, inv_mul_eq_div, div_div, le_div_iff₀ (by positivity),
      inv_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos h1 h2]
  calc ∫⁻ x in ball 0 ρ, ENNReal.ofReal (g x) * (‖x‖ₑ⁻¹ * ‖w - x‖ₑ⁻¹)
      ≤ ∫⁻ x in ball 0 ρ, ‖w‖ₑ⁻¹ * (ENNReal.ofReal (g x) * ‖0 - x‖ₑ⁻¹ +
          ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [Measure.ae_ne volume w, Measure.ae_ne volume (0 : ℂ)] with x hxw hx
        rw [← mul_add, mul_left_comm ‖w‖ₑ⁻¹]
        exact mul_le_mul_right (h0 x hx hxw) _
    _ ≤ ‖w‖ₑ⁻¹ * (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)) := by
        rw [lintegral_const_mul' _ _ (by simpa using hw0), lintegral_add_left (by fun_prop)]
        exact mul_le_mul_right (add_le_add (hκ 0 (by simp [hρ.le])) (hκ w hw)) _
    _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ofReal_norm,
          ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.2 hw0), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- **Division**: a solution with a zero at the centre is a multiple of the variable. -/
private theorem IsSolution.exists_smul_eq (h : IsSolution g ρ E) (hg : Measurable g) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hκ' : ∀ w s, 0 < s → ∫⁻ x in ball 0 ρ ∩ ball w s,
      ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤ ENNReal.ofReal (D * s ^ δ)) (h0 : E 0 = 0) :
    ∃ E₁, IsSolution g ρ E₁ ∧ ∀ w ∈ closedBall 0 ρ, E w = w • E₁ w := by
  obtain ⟨hE, H, q, hH, hqm, hq, heq⟩ := h
  have h0c : (0 : ℂ) ∈ closedBall 0 ρ := by simp [hρ.le]
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ w ∈ closedBall (0 : ℂ) ρ, ‖E w‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hE
    exact ⟨M, (norm_nonneg _).trans (hM 0 h0c), hM⟩
  set q₁ : ℂ → Fin m → ℂ := fun x => x⁻¹ • q x
  set E₁ : ℂ → Fin m → ℂ := fun w => dslope H 0 w + transform ρ q₁ w
  have hq₁m : AEStronglyMeasurable q₁ (volume.restrict (ball 0 ρ)) :=
    measurable_id.inv.aestronglyMeasurable.smul hqm
  have hqb : ∀ᵐ x ∂volume.restrict (ball 0 ρ),
      ‖q x‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (g x) := by
    filter_upwards [hq, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [mul_comm]
    refine hx.trans (mul_le_mul_right ?_ _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x (ball_subset_closedBall hxb))
  have hi := integrable_transform hκ' hqm hqb
  have hmul : ∀ w ∈ closedBall (0 : ℂ) ρ, E w = w • E₁ w := fun w hw => by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [h0, zero_smul]
    have h1 := sub_smul_dslope H 0 w
    rw [sub_zero] at h1
    have h2 : w • transform ρ q₁ w = transform ρ q w - transform ρ q 0 := by
      rw [transform, transform, transform, ← smul_sub, ← integral_sub (hi w) (hi 0), smul_comm,
        ← integral_smul]
      congr 1
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [Measure.ae_ne volume w, Measure.ae_ne volume (0 : ℂ)] with x hxw hx
      have h3 : w - x ≠ 0 := sub_ne_zero.2 hxw.symm
      simp only [q₁, ← sub_smul, smul_smul, zero_sub, inv_neg, sub_neg_eq_add]
      congr 1
      field_simp
      ring
    have h3 := heq w hw
    have h4 := heq 0 h0c
    rw [smul_add, h1, h2, h3, ← sub_eq_zero, ← h0, h4]
    abel
  have hq₁ : ∀ᵐ x ∂volume.restrict (ball 0 ρ), ‖q₁ x‖ₑ ≤ ENNReal.ofReal (g x) * ‖E₁ x‖ₑ := by
    filter_upwards [hq, ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with x hx hxb hx0
    rw [hmul x (ball_subset_closedBall hxb), enorm_smul] at hx
    rw [enorm_smul, enorm_inv hx0]
    refine (mul_le_mul_right hx _).trans_eq ?_
    rw [mul_left_comm, ← mul_assoc ‖x‖ₑ⁻¹, ENNReal.inv_mul_cancel (by simpa using hx0) (by simp),
      one_mul]
  have hdc : ContinuousOn (dslope H 0) (closedBall 0 ρ) :=
    (continuousOn_dslope (closedBall_mem_nhds 0 hρ)).2 ⟨hH.continuousOn_ball,
      hH.differentiableOn.differentiableAt (ball_mem_nhds 0 hρ)⟩
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hdc
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0c)
  have hstep : ∀ N : ℝ, 0 ≤ N → (∀ w ∈ closedBall (0 : ℂ) ρ, w ≠ 0 → ‖E₁ w‖ ≤ 2 * A + N * ‖w‖⁻¹) →
      ∀ w ∈ closedBall (0 : ℂ) ρ, w ≠ 0 → ‖E₁ w‖ ≤ 2 * A + N / 2 * ‖w‖⁻¹ := by
    intro N hN hle w hw hw0
    have h : ‖∫ x in ball 0 ρ, (w - x)⁻¹ • q₁ x‖ₑ ≤
        ENNReal.ofReal (2 * A * (1 / 4) + N * (1 / 2 * ‖w‖⁻¹)) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      calc ∫⁻ x in ball 0 ρ, ‖(w - x)⁻¹ • q₁ x‖ₑ
          ≤ ∫⁻ x in ball 0 ρ, (ENNReal.ofReal (2 * A) * (ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹) +
              ENNReal.ofReal N * (ENNReal.ofReal (g x) * (‖x‖ₑ⁻¹ * ‖w - x‖ₑ⁻¹))) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hq₁, ae_restrict_mem measurableSet_ball,
              ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with x hx hxb hx0
            have h1 : ‖E₁ x‖ₑ ≤ ENNReal.ofReal (2 * A) + ENNReal.ofReal N * ‖x‖ₑ⁻¹ := by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.2 hx0),
                ← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (hle x (ball_subset_closedBall hxb) hx0)
            rw [enorm_smul]
            refine (mul_le_mul' (enorm_inv_le _) (hx.trans (mul_le_mul_right h1 _))).trans_eq ?_
            ring
        _ ≤ ENNReal.ofReal (2 * A) * ENNReal.ofReal (1 / 4) +
              ENNReal.ofReal N * ENNReal.ofReal (1 / 2 * ‖w‖⁻¹) := by
            rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact add_le_add (mul_le_mul_right (hκ w hw) _)
              (mul_le_mul_right (lintegral_mul_inv_mul_inv_le hκ hg hρ hw hw0) _)
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hN,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    have h2 : ‖transform ρ q₁ w‖ ≤ ‖∫ x in ball 0 ρ, (w - x)⁻¹ • q₁ x‖ := by
      rw [transform, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
    have h3 := norm_add_le (dslope H 0 w) (transform ρ q₁ w)
    linarith [hA w hw]
  have hb : ∀ w ∈ closedBall (0 : ℂ) ρ, w ≠ 0 → ‖E₁ w‖ ≤ 2 * A := fun w hw hw0 => by
    have h : ∀ k : ℕ, ∀ w ∈ closedBall (0 : ℂ) ρ, w ≠ 0 →
        ‖E₁ w‖ ≤ 2 * A + M / 2 ^ k * ‖w‖⁻¹ := fun k => by
      induction k with
      | zero =>
        intro w hw hw0
        have h := hM w hw
        rw [hmul w hw, norm_smul, mul_comm, ← le_div_iff₀ (norm_pos_iff.2 hw0)] at h
        rw [pow_zero, div_one, ← div_eq_mul_inv]
        linarith
      | succ k ih => simpa only [pow_succ, div_div] using hstep _ (by positivity) ih
    have hlim : Tendsto (fun k : ℕ => 2 * A + M / 2 ^ k * ‖w‖⁻¹) atTop (𝓝 (2 * A)) := by
      simpa [div_eq_mul_inv] using (((tendsto_pow_const_div_const_pow_of_one_lt 0
        one_lt_two).const_mul M).mul_const ‖w‖⁻¹).const_add (2 * A)
    exact ge_of_tendsto' hlim fun k => h k w hw hw0
  have hq₁b : ∀ᵐ x ∂volume.restrict (ball 0 ρ),
      ‖q₁ x‖ₑ ≤ ENNReal.ofReal (2 * A) * ENNReal.ofReal (g x) := by
    filter_upwards [hq₁, ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with x hx hxb hx0
    rw [mul_comm]
    refine hx.trans (mul_le_mul_right ?_ _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb x (ball_subset_closedBall hxb) hx0)
  refine ⟨E₁, ⟨hdc.add (continuous_transform hκ' hq₁m hq₁b hδ ?_).continuousOn, dslope H 0, q₁, ?_,
    hq₁m, hq₁, fun w _ => rfl⟩, hmul⟩
  · refine (hi 0).neg.congr (.of_forall fun x => ?_)
    simp [q₁]
  · exact ⟨(differentiableOn_dslope (ball_mem_nhds 0 hρ)).2 hH.differentiableOn,
      by rwa [closure_ball _ hρ.ne']⟩

/-- A solution vanishes or looks like a power at the centre. -/
private theorem IsSolution.eq_zero_or_tendsto (h : IsSolution g ρ E) (hg : Measurable g)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hκ' : ∀ w s, 0 < s → ∫⁻ x in ball 0 ρ ∩ ball w s,
      ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤ ENNReal.ofReal (D * s ^ δ)) :
    (∀ w ∈ ball (0 : ℂ) ρ, E w = 0) ∨
      ∃ (n : ℕ) (E₀ : Fin m → ℂ), E₀ ≠ 0 ∧
        Tendsto (fun x => (x ^ n)⁻¹ • E x) (𝓝[≠] 0) (𝓝 E₀) := by
  by_cases hall : ∀ (k : ℕ) (E' : ℂ → Fin m → ℂ), IsSolution g ρ E' →
      (∀ w ∈ closedBall (0 : ℂ) ρ, E w = w ^ k • E' w) → E' 0 = 0
  · left
    have hk : ∀ k : ℕ, ∃ E' : ℂ → Fin m → ℂ, IsSolution g ρ E' ∧
        ∀ w ∈ closedBall (0 : ℂ) ρ, E w = w ^ k • E' w := fun k => by
      induction k with
      | zero => exact ⟨E, h, fun w _ => by simp⟩
      | succ k ih =>
        obtain ⟨E', h', he⟩ := ih
        obtain ⟨E'', h'', he'⟩ := h'.exists_smul_eq hκ hg hρ hδ hκ' (hall k E' h' he)
        exact ⟨E'', h'', fun w hw => by rw [he w hw, he' w hw, smul_smul, pow_succ]⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn h.1
    intro w hw
    have hw' : ‖w‖ / ρ < 1 := (div_lt_one hρ).2 (by simpa using hw)
    refine norm_le_zero_iff.1 (ge_of_tendsto'
      (f := fun k : ℕ => 2 * M * (‖w‖ / ρ) ^ k) (x := atTop) ?_ fun k => ?_)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hw').const_mul (2 * M)
    · obtain ⟨E', h', he⟩ := hk k
      have h1 := h'.norm_le hρ hκ (B := M / ρ ^ k) (fun z hz => ?_) (ball_subset_closedBall hw)
      · rw [he w (ball_subset_closedBall hw), norm_smul, norm_pow, div_pow]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
      · have h2 := hM z (sphere_subset_closedBall hz)
        rw [he z (sphere_subset_closedBall hz), norm_smul, norm_pow,
          mem_sphere_zero_iff_norm.1 hz] at h2
        rwa [le_div_iff₀' (by positivity)]
  · right
    push Not at hall
    obtain ⟨k, E', h', he, hne⟩ := hall
    refine ⟨k, E' 0, hne, ((h'.1.continuousAt (closedBall_mem_nhds 0 hρ)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) hρ)] with x hx hxb
    rw [he x hxb, inv_smul_smul₀ (pow_ne_zero k hx)]

end Solution

/-- The transpose of the Cauchy transform inverts `∂̄` on test functions. -/
private theorem cauchyTranspose_wirtingerBar {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x : ℂ) : cauchyTranspose (wirtingerBar φ) x = -φ x := by
  have h := integral_wirtingerBar_div (φ := fun z => φ (z + x))
    ((hφ.comp (contDiff_id.add contDiff_const)).of_le (by simp))
    (hc.comp_homeomorph (Homeomorph.addRight x))
  have h1 : ∀ z, wirtingerBar (fun z => φ (z + x)) z = wirtingerBar φ (z + x) := fun z => by
    simp only [wirtingerBar, fderiv_comp_add_right]
  rw [cauchyTranspose, ← integral_add_right_eq_self _ x]
  simp only [add_sub_cancel_right, ← div_eq_mul_inv, ← h1, h, zero_add]
  field_simp

/-- **The similarity principle** for several functions and an unbounded coefficient. -/
theorem exists_tendsto_of_norm_le (hr : 0 < r) (hδ : 0 < δ) (hE : ContinuousOn E (ball 0 r))
    (hg : Measurable g) (hqm : AEStronglyMeasurable q (volume.restrict (ball 0 r)))
    (hq : ∀ᵐ x, x ∈ ball 0 r → ‖q x‖ ≤ g x * ‖E x‖)
    (hgC : ∀ x s, 0 < s → ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (g w) ≤
      ENNReal.ofReal (C * s ^ (1 + δ)))
    (h : ∀ i, ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      ∫ x, E x i * wirtingerBar φ x = -∫ x, q x i * φ x) :
    (∀ᶠ x in 𝓝 0, E x = 0) ∨
      ∃ (n : ℕ) (E₀ : Fin m → ℂ), E₀ ≠ 0 ∧
        Tendsto (fun x => (x ^ n)⁻¹ • E x) (𝓝[≠] 0) (𝓝 E₀) := by
  obtain ⟨D, hD, hκr⟩ := exists_lintegral_mul_inv_le hδ hg hgC
  obtain ⟨ρ, hρ, hρr, hρD⟩ : ∃ ρ, 0 < ρ ∧ ρ < r ∧ D * (2 * ρ) ^ δ ≤ 1 / 4 := by
    have h1 : Tendsto (fun ρ : ℝ => D * (2 * ρ) ^ δ) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ρ : ℝ => (2 * ρ) ^ δ) (𝓝[>] 0) (𝓝 0) := by
        have h3 : ContinuousAt (fun ρ : ℝ => (2 * ρ) ^ δ) 0 :=
          (by fun_prop : ContinuousAt (fun ρ : ℝ => 2 * ρ) 0).rpow_const (Or.inr hδ.le)
        have h4 := h3.tendsto
        rw [mul_zero, Real.zero_rpow hδ.ne'] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      simpa using h2.const_mul D
    obtain ⟨ρ, ⟨h2, h3⟩, h4⟩ := ((h1.eventually (eventually_le_nhds
      (by norm_num : (0 : ℝ) < 1 / 4))).and (nhdsWithin_le_nhds (Iio_mem_nhds hr))).and
      self_mem_nhdsWithin |>.exists
    exact ⟨ρ, h4, h3, h2⟩
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 r := closedBall_subset_ball hρr
  have hκ' : ∀ w s, 0 < s → ∫⁻ x in ball 0 ρ ∩ ball w s, ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤
      ENNReal.ofReal (D * s ^ δ) := fun w s hs =>
    (lintegral_mono_set (inter_subset_inter_left _ (ball_subset_ball hρr.le))).trans (hκr w s hs)
  have hκ : ∀ w ∈ closedBall (0 : ℂ) ρ, ∫⁻ x in ball 0 ρ, ENNReal.ofReal (g x) * ‖w - x‖ₑ⁻¹ ≤
      ENNReal.ofReal (1 / 4) := fun w hw => by
    have h1 : ball 0 ρ ⊆ ball w (2 * ρ) := fun x hx => by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      rw [mem_closedBall_zero_iff] at hw
      rw [sub_zero] at hx
      linarith [norm_sub_le x w]
    have h2 := hκ' w (2 * ρ) (by positivity)
    rw [inter_eq_left.2 h1] at h2
    exact h2.trans (ENNReal.ofReal_le_ofReal hρD)
  suffices hsol : IsSolution g ρ E from (hsol.eq_zero_or_tendsto hκ hg hρ hδ hκ').imp_left
    fun h => (eventually_mem_set.2 (ball_mem_nhds 0 hρ)).mono h
  have hEc := hE.mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hEc
  have hqρ : AEStronglyMeasurable q (volume.restrict (ball 0 ρ)) :=
    hqm.mono_measure (Measure.restrict_mono (ball_subset_ball hρr.le) le_rfl)
  have hqE : ∀ᵐ x ∂volume.restrict (ball 0 ρ), ‖q x‖ₑ ≤ ENNReal.ofReal (g x) * ‖E x‖ₑ := by
    filter_upwards [ae_restrict_of_ae hq, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hx (ball_subset_ball hρr.le hxb))
  have hqb : ∀ᵐ x ∂volume.restrict (ball 0 ρ),
      ‖q x‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (g x) := by
    filter_upwards [hqE, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [mul_comm]
    refine hx.trans (mul_le_mul_right ?_ _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x (ball_subset_closedBall hxb))
  have hqi : IntegrableOn q (ball 0 ρ) := by
    refine ⟨hqρ, (lintegral_mono_ae hqb).trans_lt ?_⟩
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact ((lintegral_mono_set (subset_inter (ball_subset_ball hρr.le) subset_rfl)).trans
      (hgC 0 ρ hρ)).trans_lt ENNReal.ofReal_lt_top
  have hT := continuous_transform hκ' hqρ hqb hδ hqi
  refine ⟨hEc, fun w => E w - transform ρ q w, q, ⟨differentiableOn_pi.2 fun i => ?_, ?_⟩, hqρ, hqE,
    fun w _ => by simp⟩
  · set τ : ℂ → ℂ := (ball 0 ρ).indicator fun x => q x i
    have hqi' : IntegrableOn (fun x => q x i) (ball 0 ρ) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).integrable_comp hqi
    have hτ : Integrable τ := (integrable_indicator_iff measurableSet_ball).2 hqi'
    have hTi : ∀ w, transform ρ q w i = cauchyTransform τ w := fun w => by
      have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).integral_comp_comm
        (integrable_transform hκ' hqρ hqb w)
      rw [cauchyTransform_apply, transform, Pi.smul_apply, smul_eq_mul]
      congr 1
      refine h1.symm.trans ?_
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ ball 0 ρ
      · simp [τ, hx, div_eq_inv_mul]
      · simp [τ, hx]
    have hfc : ContinuousOn (fun w => E w i - transform ρ q w i) (ball 0 ρ) :=
      (continuousOn_pi.1 (hEc.mono ball_subset_closedBall) i).sub
        (continuous_pi_iff.1 hT i).continuousOn
    obtain ⟨k, hk, hke⟩ := exists_differentiableOn_ae_eq isOpen_ball
      (hfc.locallyIntegrableOn measurableSet_ball) fun φ hφ hφc hφs => by
        have hw := (contDiff_wirtinger hφ).2.continuous
        have hwc := (hasCompactSupport_wirtinger hφc).2
        obtain ⟨B, hB⟩ := hw.bounded_above_of_compact_support hwc
        have h0 : ∀ x ∉ ball (0 : ℂ) ρ, φ x = 0 ∧ wirtingerBar φ x = 0 := fun x hx =>
          ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hφs h),
            (wirtinger_of_notMem_tsupport fun h => hx (hφs h)).2⟩
        have h1 := integral_mul_cauchyTransform hτ hw.aestronglyMeasurable hB (r := ρ)
          fun z hz => (h0 z (by simpa using hz.le)).2
        simp only [cauchyTranspose_wirtingerBar hφ hφc, ← hTi, mul_neg, integral_neg] at h1
        have h2 : ∫ x, τ x * φ x = ∫ x, q x i * φ x := integral_congr_ae (.of_forall fun x => by
          by_cases hx : x ∈ ball 0 ρ
          · simp [τ, hx]
          · simp [(h0 x hx).1])
        have h3 := h i φ hφ hφc (hφs.trans (ball_subset_ball hρr.le))
        simp only [sub_mul]
        rw [integral_sub, h3, ← h2, ← h1]
        · simp [mul_comm]
        · exact ((((continuousOn_pi.1 hEc i).mono (hφs.trans ball_subset_closedBall)).mul
            hw.continuousOn).integrableOn_compact hφc).integrable_of_forall_notMem_eq_zero
            fun x hx => by simp [(wirtinger_of_notMem_tsupport hx).2]
        · exact ((continuous_pi_iff.1 hT i).mul hw).integrable_of_hasCompactSupport hwc.mul_left
    exact hk.congr (Measure.eqOn_open_of_ae_eq hke isOpen_ball hfc hk.continuousOn)
  · rw [closure_ball _ hρ.ne']
    exact hEc.sub hT.continuousOn

end EmbeddedContact
