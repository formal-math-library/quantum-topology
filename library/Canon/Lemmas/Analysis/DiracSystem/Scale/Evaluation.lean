/-
Smooth sections are exactly the points of every order of the scale, and high orders control
derivatives.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Bounded
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity

/-!
# Smooth sections on the scale

The order `m` controls the derivatives of the readings up to `m` less the dimension on compact
sets.  So a sequence of smooth sections that is Cauchy in every order converges in every order to
a smooth section, and a point of the scale that lies in every order is a smooth section.

## Main results

* `DiracSystem.Readings.IsDirac.exists_norm_iteratedFDeriv_read_le`: the bound on derivatives.
* `DiracSystem.Readings.IsDirac.exists_tendsto_embed_of_cauchySeq`: completeness in all orders.
* `DiracSystem.Readings.IsDirac.exists_embed_eq_of_mem_range`: all orders give smoothness.
-/

open MeasureTheory Module Set Filter UniformSpace
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem.Readings.IsDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b)

include h

/-- The order `m` bounds the derivatives of order `j` of the readings on compact sets if
`j + dim ≤ m`. -/
theorem exists_norm_iteratedFDeriv_read_le {j m : ℕ} (hjm : j + Fintype.card ι ≤ m) (c : κ)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ X.domain c) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (X.read c p) x‖ ≤
      C * ‖(h.solvableOperator.shiftEquiv ^ m) p‖ := by
  set A := h.solvableOperator.shiftEquiv
  obtain ⟨C, hC⟩ := (h.isBddSobolev_unitBall m c).exists_norm_iteratedFDeriv_le_of_le
    (X.isOpen_domain c) hjm hK hKU
  refine ⟨max C 0, le_max_right _ _, fun p x hx => ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hn : 0 < ‖(A ^ m) p‖ :=
    norm_pos_iff.mpr ((LinearEquiv.map_eq_zero_iff _).not.mpr hp)
  have h1 := hC ⟨‖(A ^ m) p‖⁻¹ • p, by
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩ x hx
  rw [map_smul, iteratedFDeriv_const_smul_apply (((X.contDiffOn_read c p).contDiffAt
      ((X.isOpen_domain c).mem_nhds (hKU hx))).of_le (by exact_mod_cast le_top)),
    norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, div_le_iff₀ hn] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- A sequence of smooth sections that is Cauchy in every order converges in every order to a
smooth section. -/
theorem exists_tendsto_embed_of_cauchySeq {u : ℕ → S}
    (hu : ∀ k, CauchySeq fun i => h.solvableOperator.embed k (u i)) :
    ∃ p : S, ∀ k, Tendsto (fun i => h.solvableOperator.embed k (u i)) atTop
      (𝓝 (h.solvableOperator.embed k p)) := by
  set hT := h.solvableOperator
  set n := Fintype.card ι with hn
  have hbd : ∀ k c, IsBddSobolev μ bas (X.domain c) k fun i => X.read c (u i) := fun k c =>
    h.isBddSobolev_read (by
      obtain ⟨C, hC⟩ := (hu k).norm_bddAbove
      exact ⟨C, fun i => by rw [← hT.norm_embed]; exact hC ⟨i, rfl⟩⟩) c
  have hunif : ∀ (c : κ), ∀ K ⊆ X.domain c, IsCompact K → ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ i' ≥ N,
      ∀ x ∈ K, ‖X.read c (u i) x - X.read c (u i') x‖ < ε := by
    intro c K hKU hK ε hε
    obtain ⟨C, hC0, hC⟩ :=
      h.exists_norm_iteratedFDeriv_read_le (j := 0) (m := n) (by omega) c hK hKU
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hu n) (ε / (C + 1)) (by positivity)
    refine ⟨N, fun i hi i' hi' x hx => ?_⟩
    have h1 := hC (u i - u i') x hx
    rw [norm_iteratedFDeriv_zero, map_sub, Pi.sub_apply, ← hT.norm_embed, map_sub,
      ← dist_eq_norm (hT.embed n (u i))] at h1
    refine h1.trans_lt ?_
    have h2 := hN i hi i' hi'
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [dist_nonneg (x := hT.embed n (u i)) (y := hT.embed n (u i'))]
  have hpt : ∀ c, ∀ x ∈ X.domain c, ∃ z, Tendsto (fun i => X.read c (u i) x) atTop (𝓝 z) :=
    fun c x hx => by
      have := FiniteDimensional.complete ℝ F
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
      obtain ⟨N, hN⟩ := hunif c {x} (singleton_subset_iff.mpr hx) isCompact_singleton ε hε
      exact ⟨N, fun i hi i' hi' => by rw [dist_eq_norm]; exact hN i hi i' hi' x rfl⟩
  choose! g hg using hpt
  have hgs : ∀ c, ContDiffOn ℝ ∞ (g c) (X.domain c) := fun c x hx => by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp (X.isOpen_domain c) x hx
    obtain ⟨φ, w, hφ, hw, hlim, -⟩ := exists_subseq_tendsto_of_isBddSobolev (X.isOpen_domain c)
      (fun k => hbd k c) Metric.isOpen_ball (convex_ball x r) hrU
    have he : EqOn (g c) w (Metric.ball x r) := fun y hy =>
      tendsto_nhds_unique ((hg c y (hrU hy)).comp hφ.tendsto_atTop) (hlim.tendsto_at hy)
    exact ((hw.congr he).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt
  obtain ⟨p, hp⟩ : ∃ p, Tendsto u atTop (𝓝 p) := by
    have hC : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hu 0) ε hε
      exact ⟨N, fun i hi i' hi' => by
        simpa only [hT.embed_zero, Completion.dist_eq] using hN i hi i' hi'⟩
    refine X.exists_tendsto_of_local u hC fun c => ?_
    obtain ⟨χ, -, hχs, hχU, -, V, hV, hcV, hV1⟩ :=
      exists_cutoff (X.isCompact_core c) (X.isOpen_domain c) (X.core_subset c)
    have hVK : V ⊆ tsupport χ := fun x hx => subset_tsupport χ (by simp [hV1 x hx])
    have hK : IsCompact (tsupport χ) := hχs
    refine ⟨V, g c, hV, hcV, hVK.trans hχU, (hgs c).mono (hVK.trans hχU), fun i => ?_, ?_⟩
    · exact ((((X.contDiffOn_read c (u i)).continuousOn.sub (hgs c).continuousOn).norm.pow
        2).mono hχU).integrableOn_compact hK |>.mono_set hVK
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M := μ.real (tsupport χ) with hM
    set δ := √(ε / (2 * (M + 1))) with hδ
    have hM0 : 0 ≤ M := measureReal_nonneg
    obtain ⟨N, hN⟩ := hunif c (tsupport χ) hχU hK δ (by positivity)
    refine ⟨N, fun i hi => ?_⟩
    have hle : ∀ x ∈ tsupport χ, ‖X.read c (u i) x - g c x‖ ≤ δ := fun x hx =>
      le_of_tendsto ((tendsto_const_nhds.sub (hg c x (hχU hx))).norm)
        (eventually_atTop.mpr ⟨N, fun i' hi' => (hN i hi i' hi' x hx).le⟩)
    have hint := ((((X.contDiffOn_read c (u i)).continuousOn.sub (hgs c).continuousOn).norm.pow
        2).mono hχU).integrableOn_compact hK (μ := μ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    calc ∫ x in V, ‖X.read c (u i) x - g c x‖ ^ 2 ∂μ
        ≤ ∫ x in tsupport χ, ‖X.read c (u i) x - g c x‖ ^ 2 ∂μ :=
          setIntegral_mono_set hint (ae_of_all _ fun x => sq_nonneg _) hVK.eventuallyLE
      _ ≤ ∫ x in tsupport χ, δ ^ 2 ∂μ :=
          setIntegral_mono_on hint (integrableOn_const (hs := hK.measure_lt_top.ne))
            hK.measurableSet fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hle x hx) 2
      _ = M * δ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ < ε := by
        rw [hδ, Real.sq_sqrt (by positivity), mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  refine ⟨p, fun k => ?_⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hu k)
  have hzp : z = hT.embed k p := by
    refine Completion.denseRange_coe.eq_of_inner_left ℝ fun v => ?_
    refine tendsto_nhds_unique (hz.inner (𝕜 := ℝ) tendsto_const_nhds) ?_
    have he : ∀ w, ⟪hT.embed k w, (v : Completion S)⟫ = ⟪w, (hT.shiftEquiv ^ k) v⟫ := fun w => by
      rw [SpectralFlow.SolvableOperator.embed_apply, Completion.inner_coe,
        SpectralFlow.SolvableOperator.inner_shiftEquiv_pow]
    simp only [he]
    exact hp.inner tendsto_const_nhds
  exact hzp ▸ hz

/-- **A point that lies in every order is a smooth section.** -/
theorem exists_embed_eq_of_mem_range (m : ℕ) {x : Completion S}
    (hx : ∀ n, x ∈ (h.solvableOperator.inclusion ^ n).range) :
    ∃ p : S, h.solvableOperator.embed m p = x := by
  obtain ⟨u, hu, hux⟩ := h.solvableOperator.exists_seq_cauchy_of_mem_range (m := m) hx
  obtain ⟨p, hp⟩ := h.exists_tendsto_embed_of_cauchySeq hu
  exact ⟨p, tendsto_nhds_unique (hp m) hux⟩

end DiracSystem.Readings.IsDirac
