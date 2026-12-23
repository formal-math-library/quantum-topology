/-
A solution of a quasilinear Cauchy-Riemann system gains one weak derivative in the interior.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.QuotientBounds
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Bootstrap

/-!
# The gain of one derivative

Near a point where the coefficient is multiplication by `i`, the cut off difference quotients in
`t` of a `W^{1,p}` solution converge uniformly and in `W^{1,p}`.  The limit is the continuous
representative of the derivative in `t`, and it solves the linearised system.
-/

open MeasureTheory Filter Set Metric
open Complex (I)
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.GLUA

attribute [local instance] isAddHaarMeasure_plane

/-- A Cauchy sequence of `L^p` maps has a limit in `L^p`. -/
theorem exists_tendsto_eLpNorm_of_cauchy {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℕ → α → E}
    (hf : ∀ n, MemLp (f n) p μ)
    (h : ∀ e > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, (eLpNorm (f n - f m) p μ).toReal ≤ e) :
    ∃ g, MemLp g p μ ∧ Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have hc : CauchySeq fun n => (hf n).toLp (f n) := Metric.cauchySeq_iff.2 fun e he => by
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    linarith [hN n hn m hm]
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ξ, Lp.memLp ξ, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ ξ).1 hξ).congr fun n =>
    eLpNorm_congr_ae ?_⟩
  filter_upwards [(hf n).coeFn_toLp] with x hx
  simp [hx]

/-- A sequence converging in `L^p` converges almost everywhere along a subsequence. -/
theorem exists_seq_ae_of_tendsto_eLpNorm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (ns n) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm hp (fun n => (hf n).1) hg.1 h).exists_seq_tendsto_ae

/-- The limit of the difference quotient of `x ↦ F x` along increments `h • ξ` with `ξ` converging
is the derivative in the limit direction. -/
theorem tendsto_quotient_fderiv {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V} {x : E} (hF : DifferentiableAt ℝ F x)
    {l : Filter ι} {h : ι → ℝ} {ξ : ι → E} {η : E} (hh : Tendsto h l (𝓝[≠] 0))
    (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun n => (h n)⁻¹ • (F (x + h n • ξ n) - F x)) l (𝓝 (fderiv ℝ F x η)) := by
  refine (hasFDerivWithinAt_univ.2 hF.hasFDerivAt).lim
    (by simpa using (hh.mono_right nhdsWithin_le_nhds).smul hξ)
    (Eventually.of_forall fun _ => mem_univ _) (hξ.congr' ?_)
  filter_upwards [hh.eventually self_mem_nhdsWithin] with n hn
  rw [inv_smul_smul₀ hn]

variable {d : ℕ} {p : ℝ≥0∞}
  {A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ}
  {z₀ : ℝ × ℝ} {u₀ : Fin d → ℂ} {ρ ε δ L : ℝ} {f fs ft : ℝ × ℝ → Fin d → ℂ}

namespace IsLocalSolution

variable (H : IsLocalSolution p A B z₀ u₀ ρ ε δ L f fs ft)
include H

/-- A cut off difference quotient is weakly differentiable on the plane, in `L^p`. -/
theorem cutQuotient_sobolev {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (h : ℝ) :
    MemLp (cutQuotientDeriv χ (1, 0) f fs h) p volume ∧
      MemLp (cutQuotientDeriv χ (0, 1) f ft h) p volume ∧
      HasWeakPartial univ (1, 0) (fun z => χ z • diffQuotient timeVec h f z)
        (cutQuotientDeriv χ (1, 0) f fs h) ∧
      HasWeakPartial univ (0, 1) (fun z => χ z • diffQuotient timeVec h f z)
        (cutQuotientDeriv χ (0, 1) f ft h) := by
  obtain ⟨hw, hwp, hws, hwt, hwws, hwwt⟩ := H.diffQuotient_sobolev h
  have hd : ∀ v, Continuous fun z => fderiv ℝ χ z v := fun v =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmem : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → Fin d → ℂ}, MemLp (diffQuotient timeVec h g) p volume →
      MemLp (cutQuotientDeriv χ v f g h) p volume := fun {v g} hg =>
    (memLp_smul_of_restrict hχ.continuous hχc (hg.restrict _)).add
      (memLp_smul_of_restrict (hd v) (hχc.fderiv_apply (𝕜 := ℝ) v) (hwp.restrict _))
  have hweak : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → Fin d → ℂ},
      HasWeakPartial univ v (diffQuotient timeVec h f) (diffQuotient timeVec h g) →
      HasWeakPartial univ v (fun z => χ z • diffQuotient timeVec h f z)
        (cutQuotientDeriv χ v f g h) := fun hg =>
    LP.hasWeakPartial_smul (K := tsupport χ) MeasurableSet.univ subset_rfl (isClosed_tsupport χ)
      inter_subset_right hχ (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      (by simpa using hw.locallyIntegrable) hg
  exact ⟨hmem hws, hmem hwt, hweak hwws, hweak hwwt⟩

/-- A pointwise Cauchy family of cut off quotients has a continuous limit in `W^{1,p}`. -/
theorem exists_limit_quotient [Fact (1 ≤ p)] {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ}
    (hχs : tsupport χ ⊆ closedBall z₀ R) {h : ℕ → ℝ}
    (hC : ∀ e > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (∀ z, ‖χ z • diffQuotient timeVec (h n) f z - χ z • diffQuotient timeVec (h m) f z‖ ≤ e) ∧
      (eLpNorm (cutQuotientDeriv χ (1, 0) f fs (h n) - cutQuotientDeriv χ (1, 0) f fs (h m)) p
        volume).toReal ≤ e ∧
      (eLpNorm (cutQuotientDeriv χ (0, 1) f ft (h n) - cutQuotientDeriv χ (0, 1) f ft (h m)) p
        volume).toReal ≤ e) :
    ∃ v a b : ℝ × ℝ → Fin d → ℂ, Continuous v ∧ MemLp a p volume ∧ MemLp b p volume ∧
      HasWeakPartial univ (1, 0) v a ∧ HasWeakPartial univ (0, 1) v b ∧
      (∀ z, Tendsto (fun n => χ z • diffQuotient timeVec (h n) f z) atTop (𝓝 (v z))) ∧
      Tendsto (fun n => eLpNorm (cutQuotientDeriv χ (1, 0) f fs (h n) - a) p volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (cutQuotientDeriv χ (0, 1) f ft (h n) - b) p volume) atTop
        (𝓝 0) := by
  have hK : IsCompact (closedBall z₀ R) := isCompact_closedBall z₀ R
  have hχc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hχs
  set F : ℕ → ℝ × ℝ → Fin d → ℂ := fun n z => χ z • diffQuotient timeVec (h n) f z
  have hFc : ∀ n, Continuous (F n) := fun n =>
    hχ.continuous.smul (H.diffQuotient_sobolev (h n)).1
  have hcau : ∀ z, CauchySeq fun n => F n z := fun z => Metric.cauchySeq_iff.2 fun e he => by
    obtain ⟨N, hN⟩ := hC (e / 2) (half_pos he)
    exact ⟨N, fun n hn m hm => by rw [dist_eq_norm]; linarith [(hN n hn m hm).1 z]⟩
  choose v hv using fun z => cauchySeq_tendsto_of_complete (hcau z)
  have hunif : ∀ e > 0, ∀ᶠ n in atTop, ∀ z, ‖F n z - v z‖ ≤ e := fun e he => by
    obtain ⟨N, hN⟩ := hC e he
    filter_upwards [eventually_ge_atTop N] with n hn z
    exact le_of_tendsto (tendsto_const_nhds.sub (hv z)).norm
      ((eventually_ge_atTop N).mono fun m hm => (hN n hn m hm).1 z)
  have hvc : Continuous v := by
    refine TendstoUniformly.continuous (F := F) (p := atTop) ?_ (Frequently.of_forall hFc)
    refine Metric.tendstoUniformly_iff.2 fun e he => ?_
    filter_upwards [hunif (e / 2) (half_pos he)] with n hn z
    rw [dist_eq_norm, norm_sub_rev]
    linarith [hn z]
  have hout : ∀ z ∉ closedBall z₀ R, ∀ n, F n z = 0 := fun z hz n => by
    simp [F, image_eq_zero_of_notMem_tsupport fun hm => hz (hχs hm)]
  have hvout : ∀ z ∉ closedBall z₀ R, v z = 0 := fun z hz =>
    tendsto_nhds_unique (hv z) (by simp [hout z hz])
  have hFlim : Tendsto (fun n => eLpNorm (F n - v) p volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_uniform hK (Eventually.of_forall fun n z hz => by
      simp [hout z hz n, hvout z hz]) hunif
  obtain ⟨a, ha, hla⟩ := exists_tendsto_eLpNorm_of_cauchy (μ := (volume : Measure (ℝ × ℝ)))
    (fun n => (H.cutQuotient_sobolev hχ hχc (h n)).1)
    fun e he => (hC e he).imp fun N hN n hn m hm => (hN n hn m hm).2.1
  obtain ⟨b, hb, hlb⟩ := exists_tendsto_eLpNorm_of_cauchy (μ := (volume : Measure (ℝ × ℝ)))
    (fun n => (H.cutQuotient_sobolev hχ hχc (h n)).2.1)
    fun e he => (hC e he).imp fun N hN n hn m hm => (hN n hn m hm).2.2
  have hvp : MemLp v p volume :=
    hvc.memLp_of_hasCompactSupport (HasCompactSupport.intro hK hvout)
  have hFp : ∀ n, MemLp (F n) p volume := fun n =>
    (hFc n).memLp_of_hasCompactSupport hχc.smul_right
  refine ⟨v, a, b, hvc, ha, hb, ?_, ?_, hv, hla, hlb⟩
  · refine HasWeakPartial.of_tendsto (p := p) (l := atTop)
      (fun n => (H.cutQuotient_sobolev hχ hχc (h n)).2.2.1) (fun n => (hFp n).restrict _)
      (fun n => (H.cutQuotient_sobolev hχ hχc (h n)).1.restrict _) (hvp.restrict _)
      (ha.restrict _) ?_ ?_ <;> simpa [Measure.restrict_univ]
  · refine HasWeakPartial.of_tendsto (p := p) (l := atTop)
      (fun n => (H.cutQuotient_sobolev hχ hχc (h n)).2.2.2) (fun n => (hFp n).restrict _)
      (fun n => (H.cutQuotient_sobolev hχ hχc (h n)).2.1.restrict _) (hvp.restrict _)
      (hb.restrict _) ?_ ?_ <;> simpa [Measure.restrict_univ]

/-- At a point where the quotients and their derivatives converge, the linearised system holds. -/
theorem limit_equation {r : ℝ} {z : ℝ × ℝ} (hz : z ∈ closedBall z₀ r) (hr : r < ρ) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝[≠] 0)) {v a b : Fin d → ℂ}
    (heq : ∀ n, diffQuotient timeVec (h n) fs z +
      A (z, f z) (diffQuotient timeVec (h n) ft z) = quotientSide A B f ft (h n) z)
    (hv : Tendsto (fun n => diffQuotient timeVec (h n) f z) atTop (𝓝 v))
    (ha : Tendsto (fun n => diffQuotient timeVec (h n) fs z) atTop (𝓝 a))
    (hb : Tendsto (fun n => diffQuotient timeVec (h n) ft z) atTop (𝓝 b))
    (hg : Tendsto (fun n => ft (z + h n • timeVec)) atTop (𝓝 v)) :
    a + A (z, f z) b + fderiv ℝ A (z, f z) (timeVec, v) v = fderiv ℝ B (z, f z) (timeVec, v) := by
  obtain ⟨hX, -, -, -⟩ := H.mem_domain hz (h := 0) (by simpa using hr)
  obtain ⟨hdA, hdB⟩ := H.differentiable _ hX
  have hξ : Tendsto (fun n => quotientDir f (h n) z) atTop (𝓝 (timeVec, v)) :=
    tendsto_const_nhds.prodMk_nhds hv
  have hxy : ∀ᶠ n in atTop, (z, f z) + h n • quotientDir f (h n) z =
      (z + h n • timeVec, f (z + h n • timeVec)) := by
    filter_upwards [hh.eventually self_mem_nhdsWithin] with n hn
    exact Prod.ext (by simp [quotientDir])
      (by simp [quotientDir, diffQuotient, smul_inv_smul₀ hn])
  have l₁ := tendsto_quotient_fderiv hdB hh hξ
  have l₂ := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin d → ℂ)
    (F := Fin d → ℂ)).continuous.continuousAt.tendsto.comp
      ((tendsto_quotient_fderiv hdA hh hξ).prodMk_nhds hg)
  have lside : Tendsto (fun n => quotientSide A B f ft (h n) z) atTop
      (𝓝 (fderiv ℝ B (z, f z) (timeVec, v) - fderiv ℝ A (z, f z) (timeVec, v) v)) := by
    refine (l₁.sub l₂).congr' ?_
    filter_upwards [hxy] with n hn
    simp only [Function.comp_apply, quotientSide, hn, smul_sub, smul_apply, sub_apply]
  have hlhs : Tendsto (fun n => quotientSide A B f ft (h n) z) atTop (𝓝 (a + A (z, f z) b)) :=
    (ha.add (((A (z, f z)).continuous.tendsto _).comp hb)).congr heq
  rw [tendsto_nhds_unique hlhs lside, sub_add_cancel]

/-- The derivative in `t` of a local solution is, near the centre, continuous and of class
`W^{1,p}`, and solves the linearised system. -/
theorem exists_gain {C : ℝ} (hC : IsAbsorptionConstant p d C)
    (hC0 : 0 ≤ C) (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : C * δ ≤ 1 / 4) :
    ∃ r > 0, r ≤ ρ ∧ ∃ v a b : ℝ × ℝ → Fin d → ℂ, Continuous v ∧ MemLp a p volume ∧
      MemLp b p volume ∧ HasWeakPartial univ (1, 0) v a ∧ HasWeakPartial univ (0, 1) v b ∧
      ∀ᵐ z, z ∈ ball z₀ r → ft z = v z ∧
        a z + A (z, f z) (b z) + fderiv ℝ A (z, f z) (timeVec, v z) (v z) =
          fderiv ℝ B (z, f z) (timeVec, v z) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hexp : 0 < 1 - 2 / p.toReal := by
    have h2 : 2 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
    rw [sub_pos, div_lt_one (by linarith)]
    exact h2
  obtain ⟨r, hr, hrρ, hsmall⟩ : ∃ r > 0, 2 * r < ρ ∧
      C * r ^ (1 - 2 / p.toReal) * (L * weightBound p z₀ ρ ft) ≤ 1 / 4 := by
    have t : Tendsto (fun r : ℝ => C * r ^ (1 - 2 / p.toReal) * (L * weightBound p z₀ ρ ft))
        (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 - 2 / p.toReal) (Or.inr hexp.le)).tendsto
      rw [Real.zero_rpow hexp.ne'] at this
      simpa using ((this.mono_left nhdsWithin_le_nhds).const_mul C).mul_const
        (L * weightBound p z₀ ρ ft)
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((t.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos H.pos)))).and
        self_mem_nhdsWithin).exists
    exact ⟨r, h3, by linarith, h1⟩
  obtain ⟨M, hM0, hM⟩ := H.exists_quotient_bound hC hC0 hp1 hp' hδ hr hrρ hsmall
  set χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set h : ℕ → ℝ := fun n => r / (n + 1)
  have hpos : ∀ n, 0 < h n := fun n => by positivity
  have hle : ∀ n, h n ≤ r := fun n => div_le_self hr.le (by simp)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    simpa [h, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r)
  have hh : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun n => (hpos n).ne'⟩
  have hcau : ∀ e > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      (∀ z, ‖χ z • diffQuotient timeVec (h n) f z - χ z • diffQuotient timeVec (h m) f z‖ ≤ e) ∧
      (eLpNorm (cutQuotientDeriv χ (1, 0) f fs (h n) - cutQuotientDeriv χ (1, 0) f fs (h m)) p
        volume).toReal ≤ e ∧
      (eLpNorm (cutQuotientDeriv χ (0, 1) f ft (h n) - cutQuotientDeriv χ (0, 1) f ft (h m)) p
        volume).toReal ≤ e := fun e he => by
    obtain ⟨τ, hτ, -, hτc⟩ := H.cutQuotient_cauchy hC hC0 hp1 hp' hexp.le hδ hr hrρ hsmall hM0 hM
      χ.contDiff χ.tsupport_eq.le (fun x => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hh0.eventually_le_const hτ)
    exact ⟨N, fun n hn m hm => hτc _ _ (hpos n).ne' (hpos m).ne'
      (by rw [abs_of_pos (hpos n)]; exact hN n hn) (by rw [abs_of_pos (hpos m)]; exact hN m hm)⟩
  obtain ⟨v, a, b, hv, ha, hb, hwa, hwb, hlv, hla, hlb⟩ :=
    H.exists_limit_quotient χ.contDiff (R := r / 2) χ.tsupport_eq.le hcau
  refine ⟨r / 4, by positivity, by linarith, v, a, b, hv, ha, hb, hwa, hwb, ?_⟩
  have hS := fun n => H.cutQuotient_sobolev χ.contDiff χ.hasCompactSupport (h n)
  obtain ⟨n₁, hn₁, e₁⟩ := exists_seq_ae_of_tendsto_eLpNorm hp0 (fun n => (hS n).1) ha hla
  obtain ⟨n₂, hn₂, e₂⟩ := exists_seq_ae_of_tendsto_eLpNorm hp0 (fun n => (hS (n₁ n)).2.1) hb
    (hlb.comp hn₁.tendsto_atTop)
  have hs₂ : Tendsto (fun n => h (n₁ (n₂ n))) atTop (𝓝[≠] 0) :=
    hh.comp (hn₁.comp hn₂).tendsto_atTop
  have hgp : ∀ x : ℝ, MemLp (fun z => ft (z + x • timeVec)) p volume := fun x =>
    H.memLp_t.comp_measurePreserving (measurePreserving_add_right volume _)
  have hlg : Tendsto (fun n => eLpNorm ((fun z => ft (z + h (n₁ (n₂ n)) • timeVec)) - ft) p volume)
      atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_comp_add_sub hp1 hp' H.memLp_t).comp ?_
    simpa using (hs₂.mono_right nhdsWithin_le_nhds).smul_const timeVec
  obtain ⟨n₃, hn₃, e₃⟩ := exists_seq_ae_of_tendsto_eLpNorm hp0 (fun n => hgp _) H.memLp_t hlg
  have hlw : Tendsto (fun n => eLpNorm (diffQuotient timeVec (h (n₁ (n₂ (n₃ n)))) f - ft) p volume)
      atTop (𝓝 0) :=
    (tendsto_eLpNorm_diffQuotient_sub hp1 hp' H.continuous H.compactSupport H.memLp_t
      H.weak_t).comp (hs₂.comp hn₃.tendsto_atTop)
  obtain ⟨n₄, hn₄, e₄⟩ := exists_seq_ae_of_tendsto_eLpNorm hp0
    (fun n => (H.diffQuotient_sobolev _).2.1) H.memLp_t hlw
  have heq : ∀ᵐ z, ∀ n, z ∈ closedBall z₀ (r / 4) → diffQuotient timeVec (h n) fs z +
      A (z, f z) (diffQuotient timeVec (h n) ft z) = quotientSide A B f ft (h n) z :=
    ae_all_iff.2 fun n => H.quotient_equation (by rw [abs_of_pos (hpos n)]; linarith [hle n])
  filter_upwards [e₁, e₂, e₃, e₄, heq] with z t₁ t₂ t₃ t₄ hz hzb
  have hone : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hzb)
  have hd0 : fderiv ℝ (χ : ℝ × ℝ → ℝ) z = 0 := by
    rw [(χ.eventuallyEq_one_of_mem_ball hzb).fderiv_eq]
    exact fderiv_const_apply 1
  simp only [cutQuotientDeriv, hone, hd0, one_smul, zero_apply, zero_smul, add_zero] at t₁ t₂
  have hσ : Tendsto (fun n => n₁ (n₂ (n₃ (n₄ n)))) atTop atTop :=
    ((hn₁.comp hn₂).comp (hn₃.comp hn₄)).tendsto_atTop
  have t₀ : Tendsto (fun n => diffQuotient timeVec (h (n₁ (n₂ (n₃ (n₄ n))))) f z) atTop
      (𝓝 (v z)) := by
    refine ((hlv z).comp hσ).congr fun n => ?_
    simp [hone]
  have hftv : ft z = v z := tendsto_nhds_unique t₄ t₀
  refine ⟨hftv, H.limit_equation (r := r / 4) (h := fun n => h (n₁ (n₂ (n₃ (n₄ n)))))
    (ball_subset_closedBall hzb) (by linarith) (hh.comp hσ)
    (fun n => hz _ (ball_subset_closedBall hzb)) t₀
    (t₁.comp ((hn₂.comp (hn₃.comp hn₄)).tendsto_atTop))
    (t₂.comp ((hn₃.comp hn₄).tendsto_atTop)) ?_⟩
  rw [← hftv]
  exact t₃.comp hn₄.tendsto_atTop

end IsLocalSolution

/-- Near a point where the coefficient is multiplication by `i` a solution of class `W^{1,p}`
gains one derivative. -/
theorem localGain {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) : LocalGain p := by
  intro d U hU O hO A B hA hB u gs gt hu hmem hgs hgt hws hwt heq z₀ hz₀ hI
  obtain ⟨C, hC0, hC⟩ := exists_absorbed_bound hp hp' d
  obtain ⟨ρ, ε, L, f, fs, ft, H, hρU, hfu, hftgt⟩ := exists_isLocalSolution (δ := 1 / (4 * C)) hU hO
    hA hB hu hmem (fun K hK hKU => hgs K hKU hK) (fun K hK hKU => hgt K hKU hK) hws hwt heq hz₀ hI
    (by positivity)
  obtain ⟨r, hr, hrρ, v, a, b, hv, ha, hb, hwa, hwb, hae⟩ :=
    H.exists_gain hC hC0.le hp hp' (le_of_eq (by field_simp))
  refine ⟨r, hr, (ball_subset_closedBall.trans (closedBall_subset_closedBall hrρ)).trans hρU,
    v, a, b, hv.continuousOn, ?_, ha.restrict _, hb.restrict _, hwa.mono (subset_univ _),
    hwb.mono (subset_univ _), ?_⟩
  · refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hae, hftgt] with z hz hz' hzr
    rw [← hz' (ball_subset_ball hrρ hzr), (hz hzr).1]
  · refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hae] with z hz hzr
    rw [← hfu z (closedBall_subset_closedBall hrρ (ball_subset_closedBall hzr))]
    exact (hz hzr).2

end FloerAnalysis.GLUA
