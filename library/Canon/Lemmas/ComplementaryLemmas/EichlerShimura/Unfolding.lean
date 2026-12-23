import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration over the quotient by a properly discontinuous group

Let a countable group `G` act on a measure space `(X, μ)`. The integral over `G \ X` of a function
`∑ P (g x)` is the integral of `P` over `X`. Here `G \ X` is replaced by a measure `ν` on `X`,
given by a density whose sum over each orbit is `1` and that is bounded below on compact sets.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_isQuotientMeasure`
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- The measure `ν` integrates over the quotient of `(X, μ)` by `G`: the integral of
`x ↦ ∑ P (g x)` for `ν` is that of `P` for `μ`. On each compact set `μ` is at most a multiple of
`ν`. -/
structure IsQuotientMeasure [TopologicalSpace X] (μ ν : Measure X) : Prop where
  exists_restrict_le : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0, μ.restrict K ≤ C • ν
  lintegral_tsum : ∀ P : X → ℝ≥0∞, Measurable P → ∫⁻ x, ∑' g : G, P (g • x) ∂ν = ∫⁻ x, P x ∂μ
  integral_tsum : ∀ P : X → ℂ, Integrable P μ → ∫ x, ∑' g : G, P (g • x) ∂ν = ∫ x, P x ∂μ

variable {G} in
/-- A measure that integrates over the quotient is at most the given measure. -/
theorem IsQuotientMeasure.le [TopologicalSpace X] {μ ν : Measure X}
    (hν : IsQuotientMeasure G μ ν) : ν ≤ μ := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    ← hν.lintegral_tsum _ (measurable_one.indicator hs)]
  refine lintegral_mono fun x ↦ ?_
  have h := ENNReal.le_tsum (f := fun g : G ↦ s.indicator (1 : X → ℝ≥0∞) (g • x)) 1
  rwa [one_smul] at h

variable {G} [Countable G] [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
  {χ : X → ℝ≥0∞}

/-- Integration of a sum over the orbits against a density whose sum over each orbit is `1`. -/
theorem lintegral_withDensity_tsum (hχ : Measurable χ) (h1 : ∀ x, ∑' g : G, χ (g • x) = 1)
    {P : X → ℝ≥0∞} (hP : Measurable P) :
    ∫⁻ x, ∑' g : G, P (g • x) ∂(μ.withDensity χ) = ∫⁻ x, P x ∂μ := by
  have hPg (g : G) : Measurable fun x ↦ P (g • x) := hP.comp (measurable_const_smul g)
  have hχg (g : G) : Measurable fun x ↦ χ (g • x) := hχ.comp (measurable_const_smul g)
  rw [lintegral_withDensity_eq_lintegral_mul _ hχ (Measurable.tsum hPg)]
  calc ∫⁻ x, (χ * fun x ↦ ∑' g : G, P (g • x)) x ∂μ
      = ∫⁻ x, ∑' g : G, χ x * P (g • x) ∂μ := by
        simp only [Pi.mul_apply, ENNReal.tsum_mul_left]
    _ = ∑' g : G, ∫⁻ x, χ x * P (g • x) ∂μ :=
        lintegral_tsum fun g ↦ (hχ.mul (hPg g)).aemeasurable
    _ = ∑' g : G, ∫⁻ x, χ (g⁻¹ • x) * P x ∂μ := by
        refine tsum_congr fun g ↦ ?_
        have h := (measurePreserving_smul g μ).lintegral_comp
          (f := fun x ↦ χ (g⁻¹ • x) * P x) ((hχg g⁻¹).mul hP)
        simpa only [inv_smul_smul] using h
    _ = ∫⁻ x, ∑' g : G, χ (g⁻¹ • x) * P x ∂μ :=
        (lintegral_tsum fun g ↦ ((hχg g⁻¹).mul hP).aemeasurable).symm
    _ = ∫⁻ x, P x ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.tsum_mul_right]
        have h := (Equiv.inv G).tsum_eq fun g : G ↦ χ (g • x)
        simp only [Equiv.inv_apply] at h
        rw [h, h1, one_mul]

/-- Integration of a sum over the orbits against a density whose sum over each orbit is `1`, for
integrable functions. -/
theorem integral_withDensity_tsum (hχ : Measurable χ) (h1 : ∀ x, ∑' g : G, χ (g • x) = 1)
    {P : X → ℂ} (hP : Integrable P μ) :
    ∫ x, ∑' g : G, P (g • x) ∂(μ.withDensity χ) = ∫ x, P x ∂μ := by
  have hle (x : X) : χ x ≤ 1 := by
    have h := ENNReal.le_tsum (f := fun g : G ↦ χ (g • x)) 1
    rwa [one_smul, h1] at h
  have htop (x : X) : χ x < ∞ := (hle x).trans_lt ENNReal.one_lt_top
  have hχg (g : G) : Measurable fun x ↦ χ (g • x) := hχ.comp (measurable_const_smul g)
  have h1' (x : X) : ∑' g : G, χ (g⁻¹ • x) = 1 := by
    rw [← h1 x]
    exact (Equiv.inv G).tsum_eq fun g : G ↦ χ (g • x)
  have hsum (x : X) : ∑' g : G, (χ (g⁻¹ • x)).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun g ↦ (htop _).ne, h1', ENNReal.toReal_one]
  have hnorm (g : G) (x : X) : ‖(χ (g⁻¹ • x)).toReal • P x‖ₑ = χ (g⁻¹ • x) * ‖P x‖ₑ := by
    rw [enorm_smul, Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop _).ne]
  have hmeas (g : G) : AEStronglyMeasurable (fun x ↦ (χ (g⁻¹ • x)).toReal • P x) μ :=
    (hχg g⁻¹).ennreal_toReal.aestronglyMeasurable.smul hP.1
  have hfin : ∑' g : G, ∫⁻ x, ‖(χ (g⁻¹ • x)).toReal • P x‖ₑ ∂μ ≠ ∞ := by
    simp only [hnorm]
    have h := lintegral_tsum (μ := μ) (f := fun (g : G) x ↦ χ (g⁻¹ • x) * ‖P x‖ₑ)
      fun g ↦ (hχg g⁻¹).aemeasurable.mul hP.1.enorm
    rw [← h]
    simp only [ENNReal.tsum_mul_right, h1', one_mul]
    exact hP.2.ne
  have hcomp (g : G) : ∫ x, (χ x).toReal • P (g • x) ∂μ = ∫ x, (χ (g⁻¹ • x)).toReal • P x ∂μ := by
    have h := (measurePreserving_smul g μ).integral_comp (measurableEmbedding_const_smul g)
      fun x ↦ (χ (g⁻¹ • x)).toReal • P x
    simpa only [inv_smul_smul] using h
  have hfin' : ∑' g : G, ∫⁻ x, ‖(χ x).toReal • P (g • x)‖ₑ ∂μ ≠ ∞ := by
    refine (tsum_congr fun g ↦ ?_).trans_ne hfin
    have h := (measurePreserving_smul g μ).lintegral_comp_emb (measurableEmbedding_const_smul g)
      fun x ↦ ‖(χ (g⁻¹ • x)).toReal • P x‖ₑ
    simpa only [inv_smul_smul] using h
  have hmeas' (g : G) : AEStronglyMeasurable (fun x ↦ (χ x).toReal • P (g • x)) μ := by
    have h := (hmeas g).comp_measurePreserving (measurePreserving_smul g μ)
    simpa only [Function.comp_def, inv_smul_smul] using h
  rw [integral_withDensity_eq_integral_toReal_smul hχ (ae_of_all _ htop)]
  calc ∫ x, (χ x).toReal • ∑' g : G, P (g • x) ∂μ
      = ∫ x, ∑' g : G, (χ x).toReal • P (g • x) ∂μ := by
        simp only [Complex.real_smul, tsum_mul_left]
    _ = ∑' g : G, ∫ x, (χ x).toReal • P (g • x) ∂μ := integral_tsum hmeas' hfin'
    _ = ∑' g : G, ∫ x, (χ (g⁻¹ • x)).toReal • P x ∂μ := tsum_congr hcomp
    _ = ∫ x, ∑' g : G, (χ (g⁻¹ • x)).toReal • P x ∂μ := (integral_tsum hmeas hfin).symm
    _ = ∫ x, P x ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Complex.real_smul, tsum_mul_right, ← Complex.ofReal_tsum, hsum,
          Complex.ofReal_one, one_mul]

variable [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
  [OpensMeasurableSpace X] [ProperlyDiscontinuousSMul G X]

omit [Countable G] [MeasurableConstSMul G X] [MeasurableSpace X] [T2Space X]
  [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [OpensMeasurableSpace X] in
/-- An orbit meets a compact set in a bounded number of points. -/
theorem exists_tsum_indicator_le {K : Set X} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x, ∑' g : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g • x) ≤ N := by
  have hF : {g : G | ((g • ·) '' K ∩ K).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
  refine ⟨hF.toFinset.card, fun x ↦ ?_⟩
  by_cases hx : ∃ g₀ : G, g₀ • x ∈ K
  · obtain ⟨g₀, h₀⟩ := hx
    rw [← (Equiv.mulRight g₀).tsum_eq, tsum_eq_sum (s := hF.toFinset)]
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun g _ ↦ ?_).trans (by simp)
      exact indicator_le_self' (fun _ _ ↦ zero_le) _
    · intro g hg
      refine indicator_of_notMem (fun h ↦ hg ?_) _
      rw [Equiv.coe_mulRight, mul_smul] at h
      exact hF.mem_toFinset.2 ⟨_, ⟨_, h₀, rfl⟩, h⟩
  · push Not at hx
    simp [hx]

/-- For a properly discontinuous action that preserves the measure there is a measure that
integrates over the quotient. -/
theorem exists_isQuotientMeasure (μ : Measure X) [SMulInvariantMeasure G X μ] :
    ∃ ν, IsQuotientMeasure G μ ν := by
  let κ := CompactExhaustion.choice X
  choose N hN using fun n ↦ exists_tsum_indicator_le (G := G) (κ.isCompact n)
  set c : ℕ → ℝ≥0∞ := fun n ↦ 2⁻¹ ^ (n + 1) * ((N n : ℝ≥0∞) + 1)⁻¹ with hc
  have hc0 (n : ℕ) : c n ≠ 0 := by simp [hc]
  have hctop (n : ℕ) : c n ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  set ω : X → ℝ≥0∞ := fun x ↦ ∑' n, c n * (κ n).indicator (fun _ ↦ 1) x with hω
  have hωm : Measurable ω := Measurable.tsum fun n ↦
    (measurable_const.indicator (κ.isCompact n).measurableSet).const_mul _
  have hωc (n : ℕ) (x : X) (hx : x ∈ κ n) : c n ≤ ω x := by
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [indicator_of_mem hx, mul_one]
  set σ : X → ℝ≥0∞ := fun x ↦ ∑' g : G, ω (g • x) with hσ
  have hσm : Measurable σ := Measurable.tsum fun g ↦ hωm.comp (measurable_const_smul g)
  have hσ1 (x : X) : σ x ≤ 1 := by
    calc σ x = ∑' n, c n * ∑' g : G, (κ n).indicator (fun _ ↦ 1) (g • x) := by
          simp only [hσ, hω]
          rw [ENNReal.tsum_comm]
          simp only [ENNReal.tsum_mul_left]
      _ ≤ ∑' n : ℕ, 2⁻¹ ^ (n + 1) := by
          refine ENNReal.tsum_le_tsum fun n ↦ ?_
          rw [hc, mul_assoc]
          refine mul_le_of_le_one_right zero_le ?_
          rw [mul_comm, ← div_eq_mul_inv]
          exact ENNReal.div_le_of_le_mul (by simpa using (hN n x).trans le_self_add)
      _ = 1 := by
          rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
          exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hωσ (x : X) : ω x ≤ σ x := by
    have h := ENNReal.le_tsum (f := fun g : G ↦ ω (g • x)) 1
    rwa [one_smul] at h
  have hσ0 (x : X) : σ x ≠ 0 := by
    obtain ⟨n, hn⟩ := κ.exists_mem x
    exact ((pos_iff_ne_zero.2 (hc0 n)).trans_le ((hωc n x hn).trans (hωσ x))).ne'
  have hσg (g : G) (x : X) : σ (g • x) = σ x := by
    rw [hσ]
    refine Eq.trans ?_ ((Equiv.mulRight g).tsum_eq fun h : G ↦ ω (h • x))
    simp only [Equiv.coe_mulRight, mul_smul]
  have h1 (x : X) : ∑' g : G, ω (g • x) / σ (g • x) = 1 := by
    simp only [hσg, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel (hσ0 x) ((hσ1 x).trans_lt ENNReal.one_lt_top).ne
  have hm : Measurable fun x ↦ ω x / σ x := hωm.div hσm
  refine ⟨μ.withDensity fun x ↦ ω x / σ x, fun K hK ↦ ?_, fun P hP ↦
    lintegral_withDensity_tsum hm h1 hP, fun P hP ↦ integral_withDensity_tsum hm h1 hP⟩
  obtain ⟨n, hn⟩ := κ.exists_superset_of_isCompact hK
  refine ⟨(c n)⁻¹.toNNReal, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [Measure.restrict_apply hs, Measure.smul_apply, withDensity_apply _ hs, ENNReal.smul_def,
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (hc0 n)), smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (hc0 n)) (Or.inl (hctop n))]
  calc μ (s ∩ K) * c n = ∫⁻ _ in s ∩ K, c n ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in s ∩ K, ω x / σ x ∂μ := by
        refine setLIntegral_mono' (hs.inter hK.measurableSet) fun x hx ↦ ?_
        refine (hωc n x (hn hx.2)).trans ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl (hσ0 x))
          (Or.inl ((hσ1 x).trans_lt ENNReal.one_lt_top).ne)]
        exact mul_le_of_le_one_right zero_le (hσ1 x)
    _ ≤ ∫⁻ x in s, ω x / σ x ∂μ := lintegral_mono_set inter_subset_left

end ComplementaryLemmas.EichlerShimura
