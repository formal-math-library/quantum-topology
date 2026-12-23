/-
Fields that are given by functions on the plane and near each other on a core.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.NearMaps
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Fields given by functions on the plane

A linear map turns a function on the plane into a field: the value of the field at `p` depends on
the value of the function at a point `h p` of the plane. If two such maps are near each other on a
core and the fields are small away from it, then the fields of a function with a derivative in
square mean are near each other. The fields are small away from the core if their products with
functions that are large there are bounded.

## Main results

* `FloerAnalysis.lintegral_enorm_sq_eq`: norms in mean square, as integrals with values in `[0, ∞]`.
* `FloerAnalysis.lintegral_comp_le_of_contDiff`: maps that are bounded on smooth functions are
  bounded on continuous ones.
* `FloerAnalysis.exists_lintegral_comp_sub_le_of_tails`: both fields are near each other.
-/

open DiracSystem Filter MeasureTheory Metric Set Topology
open scoped Convolution ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedAddCommGroup F]

private theorem enorm_sub_sq_le (x y : F) : ‖x - y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  have h : ‖x - y‖₊ ^ 2 ≤ 2 * (‖x‖₊ ^ 2 + ‖y‖₊ ^ 2) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [norm_sub_le x y, norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

/-- The norm in mean square, as an integral with values in `[0, ∞]`. -/
theorem lintegral_enorm_sq_eq {f : X → F} (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] {h : X → ℂ}
  {M : X → E →L[ℝ] F}

/-- Maps that are bounded on smooth functions with compact support are bounded on continuous
ones. -/
theorem lintegral_comp_le_of_contDiff {C : ℝ≥0∞} (H : ∀ b : ℂ → E, ContDiff ℝ ∞ b →
      HasCompactSupport b → AEStronglyMeasurable (fun p => M p (b (h p))) μ ∧
        ∫⁻ p, ‖M p (b (h p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2) {b : ℂ → E} (hb : Continuous b)
    (hbc : HasCompactSupport b) : AEStronglyMeasurable (fun p => M p (b (h p))) μ ∧
      ∫⁻ p, ‖M p (b (h p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2 := by
  let φ (k : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨1 / (2 * (k + 1)), 1 / (k + 1), by positivity, by gcongr; linarith⟩
  let B (k : ℕ) : ℂ → E := (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b
  have h1 (z : ℂ) : Tendsto (fun k => B k z) atTop (𝓝 (b z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous tendsto_one_div_add_atTop_nhds_zero_nat
      hb z
  have h2 (k : ℕ) : ContDiff ℝ ∞ (B k) ∧ HasCompactSupport (B k) :=
    ⟨(φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
      hb.locallyIntegrable, (φ k).hasCompactSupport_normed.convolution _ hbc⟩
  have h3 (k : ℕ) : ∫⁻ z, ‖B k z‖ₑ ^ 2 ≤ ∫⁻ z, ‖b z‖ₑ ^ 2 := by
    have hb2 : MemLp b 2 := hb.memLp_of_hasCompactSupport hbc
    obtain ⟨k1, k2⟩ := integral_norm_sq_le_of_kernel (μ := volume) (h := (φ k).normed volume)
      (φ k).continuous_normed (φ k).hasCompactSupport_normed (φ k).nonneg_normed hb2.norm
      (g := B k) (h2 k).1.continuous.aestronglyMeasurable fun x =>
        (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t => by
          simp [norm_smul, abs_of_nonneg ((φ k).nonneg_normed (μ := volume) t)]))
    rw [lintegral_enorm_sq_eq (k1.integrable_norm_pow two_ne_zero),
      lintegral_enorm_sq_eq (hb2.integrable_norm_pow two_ne_zero)]
    rw [(φ k).integral_normed, one_pow, one_mul] at k2
    exact ENNReal.ofReal_le_ofReal k2
  have h4 (k : ℕ) := H (B k) (h2 k).1 (h2 k).2
  have h5 (p : X) : Tendsto (fun k => M p (B k (h p))) atTop (𝓝 (M p (b (h p)))) :=
    ((M p).continuous.tendsto _).comp (h1 (h p))
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun k => (h4 k).1) (ae_of_all _ h5), ?_⟩
  have h6 (p : X) : liminf (fun k => ‖M p (B k (h p))‖ₑ ^ 2) atTop = ‖M p (b (h p))‖ₑ ^ 2 :=
    Tendsto.liminf_eq ((ENNReal.continuous_pow 2).tendsto _ |>.comp (h5 p).enorm)
  calc ∫⁻ p, ‖M p (b (h p))‖ₑ ^ 2 ∂μ = ∫⁻ p, liminf (fun k => ‖M p (B k (h p))‖ₑ ^ 2) atTop ∂μ :=
        lintegral_congr fun p => (h6 p).symm
    _ ≤ liminf (fun k => ∫⁻ p, ‖M p (B k (h p))‖ₑ ^ 2 ∂μ) atTop :=
        lintegral_liminf_le' fun k => (h4 k).1.enorm.pow_const 2
    _ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2 := liminf_le_of_frequently_le' (.of_forall fun k =>
        (h4 k).2.trans (mul_le_mul_right (h3 k) C))

/-- Values at other points are measurable functions. -/
private theorem aestronglyMeasurable_comp (H : ∀ b : ℂ → E, Continuous b → HasCompactSupport b →
      AEStronglyMeasurable (fun p => M p (b (h p))) μ) {h' : X → ℂ} (hh' : Measurable h')
    {b : ℂ → E} (hb : Continuous b) : AEStronglyMeasurable (fun p => M p (b (h' p))) μ := by
  let ψ (k : ℕ) (z : ℂ) : ℝ := max 0 (min 1 (k + 1 - ‖z‖))
  have hψ (k : ℕ) : Continuous (ψ k) := by fun_prop
  have hψc (k : ℕ) : HasCompactSupport (ψ k) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (k + 1)) fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have h1 (x : E) : AEStronglyMeasurable (fun p => M p x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => H (fun z => ψ k z • x) ((hψ k).smul continuous_const) (hψc k).smul_right)
      (ae_of_all _ fun p => tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈‖h p‖⌉₊] with k hk
    have h2 : ψ k (h p) = 1 := by
      have h3 := Nat.ceil_le.1 hk
      simp only [ψ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [h2, one_smul]
  let e := stdOrthonormalBasis ℝ E
  have h2 (p : X) : M p (b (h' p)) = ∑ k, inner ℝ (e k) (b (h' p)) • M p (e k) := by
    conv_lhs => rw [← e.sum_repr' (b (h' p)), map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  simp only [h2]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
    ((continuous_const.inner hb).measurable.comp hh').aestronglyMeasurable.smul (h1 _)

variable (E) in
/-- The case of fields that are small away from the core `S`. -/
private theorem exists_lintegral_comp_sub_le_of_core (C : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ τ > 0, ∀ {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
      [NormedSpace ℝ F] {h h₁ : X → ℂ} {M M₁ : X → E →L[ℝ] F} {S : Set X}, MeasurableSet S →
      Measurable h₁ →
      (∀ b : ℂ → E, ContDiff ℝ ∞ b → HasCompactSupport b →
        (AEStronglyMeasurable (fun p => M p (b (h p))) μ ∧
          ∫⁻ p, ‖M p (b (h p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2 ∧
          ∫⁻ p in Sᶜ, ‖M p (b (h p))‖ₑ ^ 2 ∂μ ≤ ε * ∫⁻ z, ‖b z‖ₑ ^ 2) ∧
        AEStronglyMeasurable (fun p => M₁ p (b (h₁ p))) μ ∧
          ∫⁻ p, ‖M₁ p (b (h₁ p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2 ∧
          ∫⁻ p in Sᶜ, ‖M₁ p (b (h₁ p))‖ₑ ^ 2 ∂μ ≤ ε * ∫⁻ z, ‖b z‖ₑ ^ 2) →
      (∀ b : ℂ → E, Continuous b → HasCompactSupport b →
        ∫⁻ p in S, ‖(M₁ p - M p) (b (h₁ p))‖ₑ ^ 2 ∂μ ≤ ε * ∫⁻ z, ‖b z‖ₑ ^ 2) →
      (∀ p ∈ S, M p ≠ 0 → ‖h₁ p - h p‖ ≤ τ) → ∀ a : ℂ → E, ContDiff ℝ ∞ a → HasCompactSupport a →
        ∫⁻ p, ‖M p (a (h p)) - M₁ p (a (h₁ p))‖ₑ ^ 2 ∂μ ≤
          ε * (8 * (∫⁻ z, ‖a z‖ₑ ^ 2) + ∫⁻ z, ‖fderiv ℝ a z‖ₑ ^ 2) := by
  obtain ⟨τ, hτ, H⟩ := exists_lintegral_comp_sub_le E C hε
  refine ⟨τ, hτ, fun {X F _ μ _ _ h h₁ M M₁ S} hS hh₁ hM hMM hh a ha hac => ?_⟩
  have hM' : ∀ᵐ p ∂μ.restrict S, S.indicator M p = M p :=
    (ae_restrict_mem hS).mono fun p hp => indicator_of_mem hp M
  have h1 {b : ℂ → E} (hb : Continuous b) (hbc : HasCompactSupport b) :=
    lintegral_comp_le_of_contDiff (h := h) (M := M) (μ := μ)
      (fun b hb hbc => ⟨(hM b hb hbc).1.1, (hM b hb hbc).1.2.1⟩) hb hbc
  have h2 {b : ℂ → E} (hb : Continuous b) (hbc : HasCompactSupport b) :=
    lintegral_comp_le_of_contDiff (h := h₁) (M := M₁) (μ := μ)
      (fun b hb hbc => ⟨(hM b hb hbc).2.1, (hM b hb hbc).2.2.1⟩) hb hbc
  have h3 := H (μ := μ.restrict S) (h := h₁) (h' := h) (M := M₁) (M' := S.indicator M)
    (fun b hb hbc => ⟨(h2 hb hbc).1.restrict,
      (aestronglyMeasurable_comp (fun b hb hbc => (h1 hb hbc).1) hh₁ hb).restrict.congr
        (hM'.mono fun p hp => by simp only [hp]),
      (h1 hb hbc).1.restrict.congr (hM'.mono fun p hp => by simp only [hp]),
      (setLIntegral_le_lintegral _ _).trans (h2 hb hbc).2,
      (lintegral_congr_ae (hM'.mono fun p hp => by simp only [hp])).trans_le
        ((setLIntegral_le_lintegral _ _).trans (h1 hb hbc).2),
      (lintegral_congr_ae (hM'.mono fun p hp => by simp only [hp])).trans_le (hMM b hb hbc)⟩)
    (fun p hp => hh p (mem_of_indicator_ne_zero hp) (indicator_apply_ne_zero.1 hp).2) a
      (ha.of_le (by simp)) hac
  obtain ⟨⟨-, -, h4⟩, h5, -, h6⟩ := hM a ha hac
  have h7 : ∫⁻ p in S, ‖M p (a (h p)) - M₁ p (a (h₁ p))‖ₑ ^ 2 ∂μ ≤
      ε * (4 * (∫⁻ z, ‖a z‖ₑ ^ 2) + ∫⁻ z, ‖fderiv ℝ a z‖ₑ ^ 2) := by
    refine (lintegral_congr_ae (hM'.mono fun p hp => ?_)).trans_le h3
    simp only [hp, enorm_sub_rev (M₁ p _)]
  have h8 : ∫⁻ p in Sᶜ, ‖M p (a (h p)) - M₁ p (a (h₁ p))‖ₑ ^ 2 ∂μ ≤
      ε * (4 * ∫⁻ z, ‖a z‖ₑ ^ 2) := by
    refine (lintegral_mono fun p => enorm_sub_sq_le _ _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_right' _
      (h5.restrict.enorm.pow_const 2)]
    refine (mul_le_mul_right (add_le_add h4 h6) 2).trans_eq ?_
    ring
  rw [← lintegral_add_compl _ hS]
  refine (add_le_add h7 h8).trans_eq ?_
  ring

/-- Where a factor is large. -/
private theorem enorm_sq_le_of_le {V : F} {y : ℝ} {x : ℝ≥0} (hx : 0 < x) (h : (x : ℝ)⁻¹ ≤ y) :
    ‖V‖ₑ ^ 2 ≤ x ^ 2 * ‖y • V‖ₑ ^ 2 := by
  have h1 : ‖V‖₊ ≤ x * ‖y • V‖₊ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, norm_smul, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [← mul_inv_cancel₀ (NNReal.coe_pos.2 hx).ne']
    exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self y)) x.2
  rw [← mul_pow]
  simp only [enorm_eq_nnnorm]
  exact pow_le_pow_left' (by exact_mod_cast h1) 2

variable (E) in
/-- **Fields given by functions on the plane** are near each other if the maps are so on the core
`S` and the products of the fields with functions that are large elsewhere are bounded. -/
theorem exists_lintegral_comp_sub_le_of_tails (C : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ ∀ {X F : Type*} [MeasurableSpace X] {μ : Measure X}
      [NormedAddCommGroup F] [NormedSpace ℝ F] {h h₁ : X → ℂ} {M M₁ : X → E →L[ℝ] F} {s s₁ : X → ℝ}
      {S : Set X}, MeasurableSet S → Measurable h₁ →
      (∀ b : ℂ → E, ContDiff ℝ ∞ b → HasCompactSupport b →
        (AEStronglyMeasurable (fun p => M p (b (h p))) μ ∧
          ∀ x ∈ ({fun _ => 1, s} : Set (X → ℝ)),
            ∫⁻ p, ‖x p • M p (b (h p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2) ∧
        AEStronglyMeasurable (fun p => M₁ p (b (h₁ p))) μ ∧
          ∀ x ∈ ({fun _ => 1, s₁} : Set (X → ℝ)),
            ∫⁻ p, ‖x p • M₁ p (b (h₁ p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2) →
      (∀ p ∉ S, (M p ≠ 0 → r ≤ s p) ∧ (M₁ p ≠ 0 → r ≤ s₁ p)) →
      (∀ p ∈ S, M p ≠ 0 → ‖h₁ p - h p‖ ≤ τ) →
      (∀ b : ℂ → E, Continuous b → HasCompactSupport b →
        ∫⁻ p in S, ‖(M₁ p - M p) (b (h₁ p))‖ₑ ^ 2 ∂μ ≤ ε * ∫⁻ z, ‖b z‖ₑ ^ 2) →
      ∀ a : ℂ → E, ContDiff ℝ ∞ a → HasCompactSupport a →
        ∫⁻ p, ‖M p (a (h p)) - M₁ p (a (h₁ p))‖ₑ ^ 2 ∂μ ≤
          ε * (8 * (∫⁻ z, ‖a z‖ₑ ^ 2) + ∫⁻ z, ‖fderiv ℝ a z‖ₑ ^ 2) := by
  obtain ⟨x, hx, hxε⟩ : ∃ x : ℝ≥0, 0 < x ∧ x ^ 2 * C ≤ ε := by
    refine ⟨NNReal.sqrt (ε / (C + 1)), NNReal.sqrt_pos.2 (by positivity), ?_⟩
    rw [NNReal.sq_sqrt, div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    exact mul_le_mul_right (le_add_of_nonneg_right zero_le_one) ε
  obtain ⟨τ, hτ, H⟩ := exists_lintegral_comp_sub_le_of_core E C hε
  refine ⟨x⁻¹, τ, by positivity, hτ,
    fun {X F _ μ _ _ h h₁ M M₁ s s₁ S} hS hh₁ hM hs hh hMM a ha hac => ?_⟩
  refine H hS hh₁ (fun b hb hbc => ?_) hMM hh a ha hac
  have key {M : X → E →L[ℝ] F} {h : X → ℂ} {s : X → ℝ} (hs : ∀ p ∉ S, M p ≠ 0 → (x : ℝ)⁻¹ ≤ s p)
      (H : ∀ x ∈ ({fun _ => 1, s} : Set (X → ℝ)),
        ∫⁻ p, ‖x p • M p (b (h p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2) :
      ∫⁻ p, ‖M p (b (h p))‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖b z‖ₑ ^ 2 ∧
        ∫⁻ p in Sᶜ, ‖M p (b (h p))‖ₑ ^ 2 ∂μ ≤ ε * ∫⁻ z, ‖b z‖ₑ ^ 2 := by
    have h1 := H _ (.inl rfl)
    simp only [one_smul] at h1
    refine ⟨h1, (setLIntegral_mono' hS.compl (g := fun p => x ^ 2 * ‖s p • M p (b (h p))‖ₑ ^ 2)
      fun p hp => ?_).trans ((setLIntegral_le_lintegral _ _).trans ?_)⟩
    · by_cases h2 : M p = 0
      · simp [h2]
      · exact enorm_sq_le_of_le hx (hs p hp h2)
    · rw [lintegral_const_mul' _ _ (by simp)]
      refine (mul_le_mul_right (H _ (.inr rfl)) _).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (by exact_mod_cast hxε) _
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hM b hb hbc
  exact ⟨⟨k1, key (fun p hp => (hs p hp).1) k2⟩, k3, key (fun p hp => (hs p hp).2) k4⟩

end FloerAnalysis
