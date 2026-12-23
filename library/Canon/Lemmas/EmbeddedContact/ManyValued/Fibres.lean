/-
The fibres of weak limits of thick curves.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Current
import Canon.Lemmas.MeasureTheory.MeanCompactness
import Canon.Lemmas.MeasureTheory.MeasuresInBall
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# The fibres of the limit current

The vertical component of the limit of thick curves over a disc is a positive measure. Almost every
fibre of this measure is a sum of point masses: the integrals over the fibres have bounded
derivatives in the mean, so they converge in the mean and for a subsequence almost everywhere.

## Main definitions

* `EmbeddedContact.verticalMeasure`: the measure.
* `EmbeddedContact.IsFibre`: its fibres.

## Main results

* `EmbeddedContact.IsWeakLimit.fst_verticalMeasure`: the projection of the measure.
* `EmbeddedContact.IsWeakLimit.exists_isFibre`: the existence of the points.
-/

open Complex MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped ContDiff ENNReal

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {ρ : Measure (ℂ × ℂ)}
  {T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- The integral of a function over a fibre. -/
def fibreIntegral (R : ℝ) (t : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (k : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ z in ball 0 R, (t (x, z) ![(0, 1), (0, I)] : ℂ) * k z

/-- The limit of the vertical components as a measure. -/
def verticalMeasure (R : ℝ) (ρ : Measure (ℂ × ℂ)) (T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :
    Measure (ℂ × ℂ) :=
  (ρ.restrict (ball 0 2 ×ˢ ball 0 R)).withDensity fun p => ENNReal.ofReal (T p ![(0, 1), (0, I)])

/-- The fibres of this measure are the sums of the point masses at `y x i`. -/
structure IsFibre (R : ℝ) (ρ : Measure (ℂ × ℂ)) (T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    (κ : Kernel ℂ ℂ) (y : ℂ → Fin N → ℂ) : Prop where
  isMarkovKernel : IsMarkovKernel κ
  fst_eq : (verticalMeasure R ρ T).fst = (N : ℝ≥0∞) • volume.restrict (ball 0 2)
  compProd_eq : (verticalMeasure R ρ T).fst ⊗ₘ κ = verticalMeasure R ρ T
  norm_le_one (x : ℂ) (i : Fin N) : ‖y x i‖ ≤ 1
  ae_eq : ∀ᵐ x, x ∈ ball (0 : ℂ) 2 → (N : ℝ≥0∞) • κ x = ∑ i, Measure.dirac (y x i)

/-- A function that is one near the unit disc and has compact support in a larger disc. -/
theorem exists_cutoff (hR : 1 < R) : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ ball 0 R ∧ ∀ z, ‖z‖ ≤ 1 → χ =ᶠ[𝓝 z] 1 := by
  let χ : ContDiffBump (0 : ℂ) := ⟨(2 + R) / 3, (1 + 2 * R) / 3, by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, ?_, fun z hz => ?_⟩
  · rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change (1 + 2 * R) / 3 < R; linarith)
  · exact χ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 (by
      change ‖z‖ < (2 + R) / 3
      linarith))

namespace IsWeakLimit

/-- Limits of integrals of complex functions. -/
theorem tendsto_mul_complex (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ)
    {f : ℂ × ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 2 ×ˢ ball 0 R) (a b : ℂ × ℂ) :
    (∀ n, Integrable fun p => (τ n p ![a, b] : ℂ) * f p) ∧
      Tendsto (fun n => ∫ p, (τ n p ![a, b] : ℂ) * f p) atTop
        (𝓝 (∫ p, (T p ![a, b] : ℂ) * f p ∂ρ)) := by
  have hi (n) : Integrable fun p => (τ n p ![a, b] : ℂ) * f p := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun p hp => ?_)
      hc.mul_left
    have hp' : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R := hs (tsupport_mul_subset_right hp)
    have h₃ : ContinuousAt (τ n) p :=
      (h.contDiffOn_form n).continuousOn.continuousAt (isOpen_bidisc.mem_nhds hp')
    exact (continuous_ofReal.continuousAt.comp ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
      ![a, b]).continuous.continuousAt.comp h₃)).mul hf.continuousAt
  have key (ν : Measure (ℂ × ℂ)) (u : ℂ × ℂ → ℝ) (hi : Integrable (fun p => (u p : ℂ) * f p) ν) :
      ∫ p, (u p : ℂ) * f p ∂ν =
        ((∫ p, (f p).re * u p ∂ν : ℝ) : ℂ) + ((∫ p, (f p).im * u p ∂ν : ℝ) : ℂ) * I := by
    rw [← integral_re_add_im hi]
    simp [mul_comm]
  have hre : Function.support (fun p => (f p).re) ⊆ Function.support f :=
    fun p hp h0 => hp (by simp [h0])
  have him : Function.support (fun p => (f p).im) ⊆ Function.support f :=
    fun p hp h0 => hp (by simp [h0])
  have h₁ := hw.tendsto_mul (G := fun _ => ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b])
    (continuous_re.comp hf) (hc.mono hre) ((closure_mono hre).trans hs) continuousOn_const
  have h₂ := hw.tendsto_mul (G := fun _ => ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b])
    (continuous_im.comp hf) (hc.mono him) ((closure_mono him).trans hs) continuousOn_const
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  rw [key ρ (fun p => T p ![a, b]) (((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
    ![a, b]).integrable_comp hw.integrable).ofReal.mul_bdd hf.aestronglyMeasurable
      (.of_forall hC))]
  exact ⟨hi, (h₁.ofReal.add (h₂.ofReal.mul_const I)).congr fun n => (key _ _ (hi n)).symm⟩

/-- Limits of integrals over the fibres. -/
theorem tendsto_fibre (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) {g : ℂ → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ ball 0 2) {k : ℂ → ℂ}
    (hk : Continuous k) :
    Tendsto (fun n => ∫ x in ball 0 2, g x • fibreIntegral R (τ n) k x) atTop
      (𝓝 (∫ p in ball 0 2 ×ˢ ball 0 R, (T p ![(0, 1), (0, I)] : ℂ) * (g p.1 * k p.2) ∂ρ)) := by
  obtain ⟨χ, hχ, hχc, hχs, hχ₁⟩ := exists_cutoff h.one_lt
  let f (p : ℂ × ℂ) : ℂ := g p.1 * χ p.2 * k p.2
  have hf : Continuous f := by
    have := hχ.continuous
    fun_prop
  have hfs : tsupport f ⊆ tsupport g ×ˢ tsupport χ := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport g).prod (isClosed_tsupport χ))
    by_contra hp'
    refine hp ?_
    rcases not_and_or.1 hp' with h₁ | h₁ <;> simp [f, image_eq_zero_of_notMem_tsupport h₁]
  have hsU : tsupport g ×ˢ tsupport χ ⊆ ball 0 2 ×ˢ ball 0 R := prod_mono hs hχs
  have hfc : HasCompactSupport f := (hc.isCompact.prod hχc.isCompact).of_isClosed_subset
    (isClosed_tsupport f) hfs
  obtain ⟨hi, hlim⟩ := hw.tendsto_mul_complex h hf hfc (hfs.trans hsU) (0, 1) (0, I)
  have hUm : MeasurableSet (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) :=
    isOpen_bidisc.measurableSet
  have e (ν : Measure (ℂ × ℂ)) (t : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :
      ∫ p, (t p ![(0, 1), (0, I)] : ℂ) * f p ∂ν =
        ∫ p in ball 0 2 ×ˢ ball 0 R, (t p ![(0, 1), (0, I)] : ℂ) * f p ∂ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hp (hsU (hfs h)), mul_zero]).symm
  have hfχ {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ 1) : f p = g p.1 * k p.2 := by
    have := (hχ₁ p.2 hp).eq_of_nhds
    simp [f, this]
  have hτ (n) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) :
      (τ n p ![(0, 1), (0, I)] : ℂ) * f p = (τ n p ![(0, 1), (0, I)] : ℂ) * (g p.1 * k p.2) := by
    rcases le_or_gt ‖p.2‖ 1 with h₁ | h₁
    · rw [hfχ h₁]
    · simp [h.eq_zero n p hp h₁]
  have e₂ : ∫ p, (T p ![(0, 1), (0, I)] : ℂ) * f p ∂ρ =
      ∫ p in ball 0 2 ×ˢ ball 0 R, (T p ![(0, 1), (0, I)] : ℂ) * (g p.1 * k p.2) ∂ρ := by
    refine (e ρ T).trans (integral_congr_ae ((ae_restrict_iff' hUm).2 ?_))
    filter_upwards [hw.ae_eq_zero h] with p hp hpU
    rcases le_or_gt ‖p.2‖ 1 with h₁ | h₁
    · rw [hfχ h₁]
    · simp [hp hpU h₁]
  rw [← e₂]
  refine hlim.congr fun n => (e volume (τ n)).trans ?_
  rw [setIntegral_congr_fun hUm fun p hp => hτ n hp]
  have h₁ : IntegrableOn (fun p : ℂ × ℂ => (τ n p ![(0, 1), (0, I)] : ℂ) * (g p.1 * k p.2))
      (ball 0 2 ×ˢ ball 0 R) :=
    (hi n).integrableOn.congr_fun (fun p hp => hτ n hp) hUm
  refine (setIntegral_prod _ h₁).trans (integral_congr_ae (.of_forall fun x => ?_))
  change _ = g x • fibreIntegral R (τ n) k x
  rw [fibreIntegral, real_smul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change _ * (_ * _) = _ * (_ * _)
  ring

/-- The integrals over the fibres converge in the mean. -/
theorem tendsto_lintegral_fibre (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ)
    {k : ℂ → ℂ} (hk : ContDiff ℝ ∞ k) {r : ℝ} (hr : r < 2) :
    Tendsto (fun q : ℕ × ℕ => ∫⁻ x in ball 0 r,
      ‖fibreIntegral R (τ q.1) k x - fibreIntegral R (τ q.2) k x‖ₑ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hk.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hk.continuous_fderiv (by simp)).continuousOn
  have hM (n : ℕ) : IntegrableOn (fun x => ∫ z in ball 0 R, ‖τ n (x, z)‖) (ball 0 2) ∧
      ∫ x in ball 0 2, ∫ z in ball 0 R, ‖τ n (x, z)‖ ≤ K := by
    have h₁ : IntegrableOn (fun p => ‖τ n p‖) (ball 0 2 ×ˢ ball 0 R) (volume.prod volume) :=
      (h.integrableOn n).norm
    refine ⟨?_, (setIntegral_prod _ h₁).symm.trans_le (h.integral_norm_le n)⟩
    rw [IntegrableOn, ← Measure.prod_restrict] at h₁
    exact h₁.integral_prod_left
  have hc (n : ℕ) {c : ℝ} (hc : 0 ≤ c) {F : Type} [NormedAddCommGroup F] (u : ℂ → F)
      (hu : ∀ x ∈ ball 0 2, ‖u x‖ ≤ c * ∫ z in ball 0 R, ‖τ n (x, z)‖) :
      ∫⁻ x in ball 0 2, ‖u x‖ₑ ≤ ENNReal.ofReal (c * K) := by
    refine (setLIntegral_mono' measurableSet_ball fun x hx => ?_).trans
      ((ofReal_integral_eq_lintegral_ofReal ((hM n).1.const_mul c) (.of_forall fun x =>
        mul_nonneg hc (integral_nonneg fun _ => norm_nonneg _))).symm.trans_le
          (ENNReal.ofReal_le_ofReal ?_))
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hu x hx)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM n).2 hc
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by linarith [h.one_lt])))
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 (mem_closedBall_self (by linarith [h.one_lt])))
  have h₁ (n : ℕ) : ContDiffOn ℝ 1 (fibreIntegral R (τ n) k) (ball 0 2) :=
    (contDiffOn_integral_fibre (h.contDiffOn_form n) h.one_lt (h.eq_zero n) hk).of_le (by simp)
  have h₂ (n : ℕ) : ∫⁻ x in ball 0 2, ‖fibreIntegral R (τ n) k x‖ₑ ≤ ENNReal.ofReal (B * K) := by
    refine hc n hB₀ _ fun x hx => ?_
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_fibre (h.contDiffOn_form n) h.one_lt
      (h.eq_zero n) hx).norm.const_mul B)
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
    have h₃ := abs_apply_le (τ n (x, z)) (0, 1) (0, I)
    rw [norm_mul, norm_real, mul_comm]
    refine mul_le_mul (hB z (ball_subset_closedBall hz)) ?_ (norm_nonneg _) hB₀
    simpa using h₃
  have h₃ (n : ℕ) : ∫⁻ x in ball 0 2, ‖fderiv ℝ (fibreIntegral R (τ n) k) x‖ₑ ≤
      ENNReal.ofReal (2 * D * K) :=
    hc n (by positivity) _ fun x hx => norm_fderiv_integral_fibre_le (h.contDiffOn_form n) h.one_lt
      (h.extDeriv_eq_zero n) (h.eq_zero n) hk (fun z hz => hD z (ball_subset_closedBall hz)) hx
  have h₄ (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball 0 2) :
      ∃ l, Tendsto (fun n => ∫ x in ball 0 2, f x • fibreIntegral R (τ n) k x) atTop (𝓝 l) :=
    ⟨_, hw.tendsto_fibre h hf hc hs hk.continuous⟩
  have hC : ENNReal.ofReal (B * K) + ENNReal.ofReal (2 * D * K) ≠ ⊤ := by finiteness
  have h₅ (n : ℕ) := (h₂ n).trans (le_self_add (b := ENNReal.ofReal (2 * D * K)))
  have h₆ (n : ℕ) := (h₃ n).trans (le_add_self (b := ENNReal.ofReal (B * K)))
  exact tendsto_lintegral_enorm_sub (μ := volume) (g := fun n => fibreIntegral R (τ n) k) hr hC
    h₁ h₅ h₆ h₄

/-- A subsequence of the integrals over the fibres converges almost everywhere. -/
theorem exists_subseq_fibre (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ)
    {k A : ℕ → ℂ → ℂ} (hk : ∀ i, ContDiff ℝ ∞ (k i)) (hA : ∀ i, IntegrableOn (A i) (ball 0 2))
    (hA' : ∀ i (g : ℂ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ ball 0 2 →
      ∫ x in ball 0 2, g x • A i x =
        ∫ p in ball 0 2 ×ˢ ball 0 R, (T p ![(0, 1), (0, I)] : ℂ) * (g p.1 * k i p.2) ∂ρ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, x ∈ ball (0 : ℂ) 2 → ∀ i, Tendsto (fun n =>
      fibreIntegral R (τ (φ n)) (k i) x) atTop (𝓝 (A i x)) := by
  let S (i n : ℕ) : ℂ → ℂ := fibreIntegral R (τ n) (k i)
  obtain ⟨r, -, hr, hr2⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 2 from two_pos)
  have hSc (i n : ℕ) : ContinuousOn (S i n) (ball 0 2) :=
    (contDiffOn_integral_fibre (h.contDiffOn_form n) h.one_lt (h.eq_zero n) (hk i)).continuousOn
  have hSm (i j n : ℕ) : AEStronglyMeasurable (S i n) (volume.restrict (ball 0 (r j))) :=
    ((hSc i n).mono (ball_subset_ball (hr j).2.le)).aestronglyMeasurable measurableSet_ball
  obtain ⟨φ, hφ, hφ'⟩ := exists_subseq_ae_tendsto
    (μ := fun κ : ℕ => volume.restrict (ball (0 : ℂ) (r κ.unpair.2)))
    (f := fun κ n => S κ.unpair.1 n) (fun κ n => hSm _ _ _)
    (fun κ => hw.tendsto_lintegral_fibre h (hk _) (hr _).2)
  refine ⟨φ, hφ, ?_⟩
  have key (i j : ℕ) : ∀ᵐ x, x ∈ ball (0 : ℂ) (r j) →
      Tendsto (fun n => S i (φ n) x) atTop (𝓝 (A i x)) := by
    have h₁ := hφ' (Nat.pair i j)
    simp only [Nat.unpair_pair] at h₁
    set L : ℂ → ℂ := fun x => limUnder atTop fun n => S i (φ n) x
    have h₂ : ∀ᵐ x ∂volume.restrict (ball 0 (r j)),
        Tendsto (fun n => S i (φ n) x) atTop (𝓝 (L x)) := h₁.mono fun x => tendsto_nhds_limUnder
    have hL := aestronglyMeasurable_of_tendsto_ae atTop (fun n => hSm i j (φ n)) h₂
    have h₀ : Tendsto (fun q : ℕ × ℕ => (φ q.1, φ q.2)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact hφ.tendsto_atTop.prodMap hφ.tendsto_atTop
    have h₃ : Tendsto (fun n => ∫⁻ x in ball 0 (r j), ‖S i (φ n) x - L x‖ₑ) atTop (𝓝 0) := by
      have := (hw.tendsto_lintegral_fibre h (hk i) (hr j).2).comp h₀
      exact tendsto_lintegral_enorm_sub_of_ae_tendsto (f := fun n => S i (φ n))
        (fun n => hSm i j (φ n)) this h₂
    have hSi (n : ℕ) : IntegrableOn (S i n) (ball 0 (r j)) :=
      ((hSc i n).mono (closedBall_subset_ball (hr j).2)).integrableOn_compact
        (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
    have hLi : IntegrableOn L (ball 0 (r j)) := by
      obtain ⟨n, hn⟩ := (h₃.eventually_lt_const one_pos).exists
      have := (hSi (φ n)).sub ⟨(hSm i j (φ n)).sub hL, hn.trans ENNReal.one_lt_top⟩
      simpa using this
    have h₄ : ∀ᵐ x, x ∈ ball (0 : ℂ) (r j) → L x - A i x = 0 := by
      refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hLi.sub ((hA i).mono_set (ball_subset_ball (hr j).2.le))).locallyIntegrableOn
        fun g hg hc hs => ?_
      have hs2 : tsupport g ⊆ ball 0 2 := hs.trans (ball_subset_ball (hr j).2.le)
      have e (u : ℂ → ℂ) {s : Set ℂ} (hs : tsupport g ⊆ s) :
          ∫ x in s, g x • u x = ∫ x, g x • u x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_smul]
      obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hc
      have hgi {u : ℂ → ℂ} (hu : IntegrableOn u (ball 0 (r j)) volume) :
          IntegrableOn (fun x => g x • u x) (ball 0 (r j)) :=
        Integrable.bdd_smul (μ := volume.restrict (ball 0 (r j))) hu C
          hg.continuous.aestronglyMeasurable (.of_forall hC)
      have t₁ := (hw.tendsto_fibre h hg.continuous hc hs2 (hk i).continuous).comp hφ.tendsto_atTop
      rw [← hA' i g hg hc hs2] at t₁
      have t₂ : Tendsto (fun n => ∫ x in ball 0 (r j), g x • S i (φ n) x) atTop
          (𝓝 (∫ x in ball 0 (r j), g x • L x)) := by
        refine tendsto_integral_of_L1 _ (hgi hLi).1 (.of_forall fun n => hgi (hSi (φ n))) ?_
        have h₆ := ENNReal.Tendsto.const_mul h₃ (.inr (ENNReal.ofReal_ne_top (r := C)))
        rw [mul_zero] at h₆
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₆
          (fun n => zero_le) fun n => ?_
        dsimp only
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        rw [← smul_sub, enorm_smul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC x)
      have h₅ := tendsto_nhds_unique t₁ (t₂.congr fun n => (e _ hs).trans (e _ hs2).symm)
      rw [← e _ hs]
      simp only [smul_sub]
      rw [integral_sub (hgi hLi) (hgi ((hA i).mono_set (ball_subset_ball (hr j).2.le))), ← h₅,
        e _ hs2, e _ hs, sub_self]
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 h₂, h₄] with x h₅ h₆ hx
    rw [← sub_eq_zero.1 (h₆ hx)]
    exact h₅ hx
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with x hx hx2 i
  obtain ⟨j, hj⟩ := (hr2.eventually_const_lt (mem_ball_zero_iff.1 hx2)).exists
  exact hx i j (mem_ball_zero_iff.2 hj)

/-- The vertical components are integrable. -/
theorem integrable_apply (hw : IsWeakLimit R τ ρ T) (a b : ℂ × ℂ) :
    Integrable (fun p => T p ![a, b]) ρ :=
  (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]).integrable_comp hw.integrable

/-- The measure is finite. -/
theorem isFiniteMeasure_verticalMeasure (hw : IsWeakLimit R τ ρ T) :
    IsFiniteMeasure (verticalMeasure R ρ T) :=
  isFiniteMeasure_withDensity_ofReal (hw.integrable_apply _ _).integrableOn.2

/-- The vertical components are not negative. -/
theorem ae_nonneg_vertical (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) :
    ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R → 0 ≤ T p ![(0, 1), (0, I)] := by
  filter_upwards [hw.ae_nonneg h] with p hp hpU
  simpa [h.apply_vertical p hpU] using hp hpU (0, 1)

/-- Integrals against this measure. -/
theorem integral_verticalMeasure (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ × ℂ → F) :
    ∫ p, f p ∂verticalMeasure R ρ T =
      ∫ p in ball 0 2 ×ˢ ball 0 R, T p ![(0, 1), (0, I)] • f p ∂ρ := by
  have hi : IntegrableOn (fun p => T p ![(0, 1), (0, I)]) (ball 0 2 ×ˢ ball 0 R) ρ :=
    (hw.integrable_apply _ _).integrableOn
  rw [verticalMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hi.1.aemeasurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_restrict_iff' isOpen_bidisc.measurableSet).2 ?_)
  filter_upwards [hw.ae_nonneg_vertical h] with p hp hpU
  rw [ENNReal.toReal_ofReal (hp hpU)]

/-- The projection of this measure to the disc. -/
theorem fst_verticalMeasure (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) :
    (verticalMeasure R ρ T).fst = (N : ℝ≥0∞) • volume.restrict (ball 0 2) := by
  have := hw.isFiniteMeasure_verticalMeasure
  have hfin : IsFiniteMeasure ((N : ℝ≥0∞) • (volume.restrict (ball (0 : ℂ) 2))) :=
    ⟨by simp [ENNReal.mul_lt_top]⟩
  refine eq_of_forall_integral_eq_of_ball (r := 2) ?_ ?_ fun f hf hc hs => ?_
  · rw [Measure.fst_apply measurableSet_ball.compl]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (measurable_fst measurableSet_ball.compl)]
    refine measure_mono_null (fun p hp => hp.1 hp.2.1) measure_empty
  · simp [Measure.restrict_apply measurableSet_ball.compl]
  rw [Measure.fst, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    hw.integral_verticalMeasure h, integral_smul_measure]
  have h₁ := hw.tendsto_fibre h hf hc hs (k := 1) continuous_const
  have h₂ : ∫ p in ball 0 2 ×ˢ ball 0 R, (T p ![(0, 1), (0, I)] : ℂ) *
      (f p.1 * (1 : ℂ → ℂ) p.2) ∂ρ =
        ((∫ p in ball 0 2 ×ˢ ball 0 R, T p ![(0, 1), (0, I)] • f p.1 ∂ρ : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_ofReal
    simp
  have h₃ (n : ℕ) : ∫ x in ball 0 2, f x • fibreIntegral R (τ n) 1 x =
      (((N : ℝ≥0∞).toReal • ∫ x in ball 0 2, f x : ℝ) : ℂ) := by
    rw [← integral_smul]
    refine Eq.trans (setIntegral_congr_fun measurableSet_ball fun x hx => ?_) integral_ofReal
    have h₄ : fibreIntegral R (τ n) 1 x =
        ((∫ z in ball 0 R, τ n (x, z) ![(0, 1), (0, I)] : ℝ) : ℂ) := by
      refine Eq.trans ?_ integral_ofReal
      simp [fibreIntegral]
    rw [h₄, h.integral_fibre n hx]
    simp [mul_comm]
  simp only [h₂, h₃] at h₁
  exact ofReal_injective (tendsto_nhds_unique h₁ tendsto_const_nhds)

/-- The fibres of this measure are sums of point masses. -/
theorem exists_isFibre (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) :
    ∃ (κ : Kernel ℂ ℂ) (y : ℂ → Fin N → ℂ), IsFibre R ρ T κ y := by
  have := hw.isFiniteMeasure_verticalMeasure
  set κ := (verticalMeasure R ρ T).condKernel
  have hκ : (verticalMeasure R ρ T).fst ⊗ₘ κ = verticalMeasure R ρ T :=
    (verticalMeasure R ρ T).disintegrate _
  let t := TopologicalSpace.denseSeq ℂ
  let k (i : ℕ) (z : ℂ) : ℂ := exp (inner ℝ z (t i) * I)
  have hk (i : ℕ) : ContDiff ℝ ∞ (k i) :=
    ((ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).mul contDiff_const).cexp
  have hA (i : ℕ) : IntegrableOn (fun x => N * charFun (κ x) (t i)) (ball 0 2) := by
    have h₁ : StronglyMeasurable fun x => charFun (κ x) (t i) :=
      (hk i).continuous.stronglyMeasurable.integral_kernel
    refine Measure.integrableOn_of_bounded (M := N * 1) measure_ball_lt_top.ne
      (h₁.const_mul _).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_charFun_le_one _) N.cast_nonneg
  have hA' (i : ℕ) (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (hs : tsupport g ⊆ ball 0 2) : ∫ x in ball 0 2, g x • (N * charFun (κ x) (t i)) =
        ∫ p in ball 0 2 ×ˢ ball 0 R, (T p ![(0, 1), (0, I)] : ℂ) * (g p.1 * k i p.2) ∂ρ := by
    have h₁ := hw.integral_verticalMeasure h fun p => (g p.1 : ℂ) * k i p.2
    simp only [real_smul] at h₁
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hc
    have h₂ : Integrable (fun p : ℂ × ℂ => (g p.1 : ℂ) * k i p.2) (verticalMeasure R ρ T) := by
      have h₃ := hg.continuous
      have h₄ := (hk i).continuous
      refine .of_bound (by fun_prop) C (.of_forall fun p => ?_)
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]
      exact hC _
    rw [← h₁, ← hκ, Measure.integral_compProd (by rwa [hκ]), hw.fst_verticalMeasure h,
      integral_smul_measure, ← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul, charFun_apply, real_smul, real_smul, ENNReal.toReal_natCast,
      ofReal_natCast]
    ring
  obtain ⟨φ, hφ, hφA⟩ := hw.exists_subseq_fibre h hk hA hA'
  have key : ∀ᵐ x, x ∈ ball (0 : ℂ) 2 → ∃ y : Fin N → ℂ, (∀ i, ‖y i‖ ≤ 1) ∧
      (N : ℝ≥0∞) • κ x = ∑ i, Measure.dirac (y i) := by
    filter_upwards [hφA, (h.comp hφ).ae_exists_subseq] with x hx hx' hx2
    obtain ⟨ψ, y, hψ, hy, hψy⟩ := hx' hx2
    have : IsFiniteMeasure ((N : ℝ≥0∞) • κ x) := ⟨by simp⟩
    refine ⟨y, hy, Measure.ext_of_charFun (Continuous.ext_on
      (TopologicalSpace.denseRange_denseSeq ℂ) continuous_charFun continuous_charFun ?_)⟩
    rintro _ ⟨i, rfl⟩
    have h₁ : charFun ((N : ℝ≥0∞) • κ x) (t i) = N * charFun (κ x) (t i) := by
      rw [charFun_apply, integral_smul_measure, charFun_apply]
      simp
    have h₂ : charFun (∑ i, Measure.dirac (y i)) (t i) = ∑ j, k i (y j) := by
      rw [charFun_apply, integral_finsetSum_measure fun j _ => integrable_dirac (by simp)]
      simp [k]
    rw [h₁, h₂]
    exact tendsto_nhds_unique ((hx hx2 i).comp hψ.tendsto_atTop) (hψy _ (hk i).continuous)
  have h₀ (x : ℂ) : ∃ y : Fin N → ℂ, (∀ i, ‖y i‖ ≤ 1) ∧ ((∃ y : Fin N → ℂ, (∀ i, ‖y i‖ ≤ 1) ∧
      (N : ℝ≥0∞) • κ x = ∑ i, Measure.dirac (y i)) →
        (N : ℝ≥0∞) • κ x = ∑ i, Measure.dirac (y i)) := by
    by_cases hx : ∃ y : Fin N → ℂ, (∀ i, ‖y i‖ ≤ 1) ∧ (N : ℝ≥0∞) • κ x = ∑ i, Measure.dirac (y i)
    · exact hx.imp fun y hy => ⟨hy.1, fun _ => hy.2⟩
    · exact ⟨0, by simp, fun h => (hx h).elim⟩
  choose y hy hy' using h₀
  exact ⟨κ, y, inferInstance, hw.fst_verticalMeasure h, hκ, hy,
    key.mono fun x hx hx2 => hy' x (hx hx2)⟩

end IsWeakLimit

end EmbeddedContact
