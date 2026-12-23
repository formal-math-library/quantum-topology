/-
Exponential decay of planar curves at an end with two transverse edges.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.ChartCoefficients
import Canon.Lemmas.BorderedFloer.CurveBootstrap.PlanarBounds
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.REG.DecayTransfer
import Canon.Lemmas.FloerAnalysis.REG.EndBounds
import Canon.Lemmas.FloerAnalysis.REG.EndDecay
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Decay of a planar curve at a crossing

Every complex structure of the plane is tamed by the area form or by its negative, with one sign
along a connected family.  So a solution on a half strip that tends to the crossing of the two
axes, its edges on the two axes, decays exponentially with all derivatives, whichever way the
structure turns.

## Main results

* `BorderedFloer.CurveBootstrap.contDiffOn_chartPath`: the coefficients of a path in a chart.
* `BorderedFloer.CurveBootstrap.exists_area_taming`: the taming.
* `BorderedFloer.CurveBootstrap.exists_exp_decay_axes`: the decay.
-/

open Set Metric FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveBootstrap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The coefficients of an almost complex path are smooth on `[0, 1]` times any chart. -/
theorem contDiffOn_chartPath {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {J : EndomorphismPath 𝓘(ℝ, ℂ) S}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => chartCoeff φ (fun _ => J q.1) (0, q.2))
      (Icc (0 : ℝ) 1 ×ˢ φ.target) := by
  refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
  set x₀ := φ.symm q.2
  set ψ := chartAt ℂ x₀
  have hψa := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x₀
  refine ⟨univ ×ˢ chartOverlap φ ψ, isOpen_univ.prod (isOpen_chartOverlap φ ψ),
    ⟨mem_univ _, hq.2, mem_chart_source ℂ x₀⟩, ?_⟩
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => chartConjugation φ ψ q.2)
      (Icc (0 : ℝ) 1 ×ˢ φ.target ∩ univ ×ˢ chartOverlap φ ψ) :=
    (contDiffOn_chartConjugation hφ hψa).comp contDiff_snd.contDiffOn fun p hp => hp.2.2
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => pathInChart 𝓘(ℝ, ℂ) J x₀ (q.1, ψ (φ.symm q.2)))
      (Icc (0 : ℝ) 1 ×ˢ φ.target ∩ univ ×ˢ chartOverlap φ ψ) :=
    (contDiffOn_pathInChart hJ x₀).comp (contDiff_fst.contDiffOn.prodMk
      ((contDiffOn_chartChange hφ hψa).comp contDiff_snd.contDiffOn fun p hp => hp.2.2))
      fun p hp => ⟨hp.1.1, ψ.map_source hp.2.2.2⟩
  refine (h1.clm_apply h2).congr fun p hp => ?_
  have h3 := chartCoeff_chartAt (fun _ : Unit => J) () x₀ (p.1, (0 : ℝ)) (ψ (φ.symm p.2))
  rw [chartCoeff_change hφ hψa _ _ hp.2.2]
  exact congrArg (chartConjugation φ ψ p.2) h3

/-- A complex structure of the plane keeps no line, so it has non-zero area with every vector. -/
theorem area_apply_ne_zero {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) {v : ℂ} (hv : v ≠ 0) :
    area v (L v) ≠ 0 := by
  intro h
  obtain ⟨l, hl⟩ : ∃ l : ℝ, L v = l • v := by
    simp only [area] at h
    refine ⟨((L v).re * v.re + (L v).im * v.im) / (v.re ^ 2 + v.im ^ 2), ?_⟩
    have hpos : v.re ^ 2 + v.im ^ 2 ≠ 0 := fun h0 => hv (Complex.ext
      (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg v.im])
        (sq_nonneg v.re)))
      (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg v.re])
        (sq_nonneg v.im))))
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]
      field_simp
      linear_combination (-v.im) * h
    · simp only [Complex.smul_im, smul_eq_mul]
      field_simp
      linear_combination v.re * h
  have h2 := hL v
  rw [hl, map_smul, hl, smul_smul] at h2
  have h3 : (l * l + 1) • v = 0 := by rw [add_smul, h2, one_smul, neg_add_cancel]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · nlinarith [mul_self_nonneg l]
  · exact hv h4

/-- **Taming.**  A continuous family of complex structures of the plane is tamed near the origin
by one of the two area forms. -/
theorem exists_area_taming {A : ℝ × ℂ → ℂ →L[ℝ] ℂ} {O : Set ℂ} (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O)
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ O))
    (hsq : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ O, ∀ v, A q (A q v) = -v) :
    ∃ σ : ℝ, ∃ r > 0, closedBall (0 : ℂ) r ⊆ O ∧ ∃ c > 0,
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r, ∀ v, c * ‖v‖ ^ 2 ≤ σ * area v (A q v) := by
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds h0)
  set T := (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r) ×ˢ sphere (0 : ℂ) 1 with hT
  have hTc : IsCompact T :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
  have hTp : IsPreconnected T :=
    (isPreconnected_Icc.prod (convex_closedBall _ _).isPreconnected).prod
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _)
  set h : (ℝ × ℂ) × ℂ → ℝ := fun z => area z.2 (A z.1 z.2) with hh
  have hc : ContinuousOn h T := by
    have h1 : ContinuousOn (fun z : (ℝ × ℂ) × ℂ => A z.1 z.2) T :=
      ((hA.mono (prod_mono Subset.rfl hrO)).comp continuous_fst.continuousOn fun z hz => hz.1
        ).clm_apply continuous_snd.continuousOn
    simp only [hh, area]
    exact (((Complex.continuous_re.comp continuous_snd).continuousOn).mul
      (Complex.continuous_im.comp_continuousOn h1)).sub
      (((Complex.continuous_im.comp continuous_snd).continuousOn).mul
        (Complex.continuous_re.comp_continuousOn h1))
  have hne : ∀ z ∈ T, h z ≠ 0 := fun z hz =>
    area_apply_ne_zero (hsq z.1 ⟨hz.1.1, hrO hz.1.2⟩) fun e => by
      have := hz.2
      rw [e] at this
      simp at this
  have hTn : T.Nonempty :=
    ⟨((0, 0), 1), ⟨⟨le_rfl, zero_le_one⟩, mem_closedBall_self hr.le⟩, by simp⟩
  obtain ⟨z₀, hz₀⟩ := hTn
  set σ := if 0 < h z₀ then (1 : ℝ) else -1 with hσ
  have hpos : ∀ z ∈ T, 0 < σ * h z := fun z hz => by
    by_contra hle
    have hσ0 : σ * h z₀ > 0 := by
      rcases lt_or_gt_of_ne (hne z₀ hz₀) with hlt | hgt
      · simp [hσ, hlt.not_gt, hlt]
      · simp [hσ, hgt]
    obtain ⟨w, hw, hw0⟩ := hTp.intermediate_value hz hz₀ (continuousOn_const.mul hc)
      (⟨not_lt.1 hle, hσ0.le⟩ : (0 : ℝ) ∈ Icc _ _)
    rcases mul_eq_zero.1 hw0 with h1 | h1
    · replace h1 : σ = 0 := h1
      rw [h1, zero_mul] at hσ0
      exact lt_irrefl 0 hσ0
    · exact hne w hw h1
  obtain ⟨z₁, hz₁, hmin⟩ := hTc.exists_isMinOn ⟨z₀, hz₀⟩ (continuousOn_const.mul hc)
  refine ⟨σ, r, hr, hrO, σ * h z₁, hpos z₁ hz₁, fun q hq v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [area]
  · set e := ‖v‖⁻¹ • v with he
    have hes : e ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)
    have hve : v = ‖v‖ • e := by rw [he, smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]
    have key : area v (A q v) = ‖v‖ ^ 2 * area e (A q e) := by
      conv_lhs => rw [hve, map_smul]
      simp only [area, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [key, mul_left_comm, mul_comm _ (‖v‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hmin (a := (q, e)) ⟨hq, hes⟩) (sq_nonneg _)

/-- **Decay at a crossing.**  A solution on a half strip that tends to the origin, the left edge
on the imaginary and the right edge on the real axis, decays exponentially with all derivatives. -/
theorem exists_exp_decay_axes {A : ℝ × ℂ → ℂ →L[ℝ] ℂ} {O : Set ℂ} {R : ℝ} {g : ℝ × ℝ → ℂ}
    (h : IsEndSolution Complex.reCLM O A R g) (hedge : ∀ t, R ≤ t → (g (1, t)).im = 0) :
    ∃ R' ≥ R, ContDiffOn ℝ ∞ g (halfStrip R') ∧ ∃ δ > 0, ∀ n : ℕ, ∃ D : ℝ,
      ∀ p ∈ halfStrip R', ‖iteratedFDerivWithin ℝ n g (halfStrip R') p‖ ≤
        D * Real.exp (-δ * p.2) := by
  have hz : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, (0 : ℂ)) ∈ Icc (0 : ℝ) 1 ×ˢ O := fun hs =>
    ⟨hs, h.zero_mem⟩
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, Complex.imCLM v = 0 →
      Complex.imCLM (A (s, 0) v) = 0 → v = 0 := fun s hs v hv hAv => by
    by_contra hne
    simp only [Complex.imCLM_apply] at hv hAv
    exact area_apply_ne_zero (h.sq_apply _ (hz hs)) hne (by simp [area, hv, hAv])
  obtain ⟨R₁, hR₁, hb⟩ := h.exists_hasBoundedDerivs hinj hedge
  obtain ⟨σ, r, hr, hrO, c, hc, htame⟩ :=
    exists_area_taming h.isOpen_range h.zero_mem h.contDiffOn_coeff.continuousOn h.sq_apply
  obtain ⟨R₂, hR₂⟩ := h.tendsto r hr
  set R' := max R₁ R₂
  have hsub : halfStrip R' ⊆ halfStrip R₁ :=
    prod_mono Subset.rfl (Ici_subset_Ici.2 (le_max_left _ _))
  have hb' : HasBoundedDerivs g R' := by
    refine ⟨hb.1.mono hsub, fun n => ?_⟩
    obtain ⟨C, hC⟩ := hb.2 n
    refine ⟨C, fun p hp => ?_⟩
    rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_halfStrip R') (uniqueDiffOn_halfStrip R₁)
      (hb.1.of_le (by exact_mod_cast le_top)) hp]
    exact hC p (hsub hp)
  set L₀ : Submodule ℝ ℂ := Complex.reLm.ker
  set L₁ : Submodule ℝ ℂ := Complex.imLm.ker
  set Ω : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (2 * σ) • areaPrimitive with hΩ
  have hΩa : ∀ v w, Ω v w = σ * area v w := fun v w => by
    simp [hΩ, areaPrimitive_apply]
    ring
  have hRR : R ≤ R' := hR₁.trans (le_max_left _ _)
  have hmem : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R',
      (p.1, g p) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1, mem_closedBall_zero_iff.2
      (hR₂ p ⟨Ioo_subset_Icc_self hp.1, mem_Ici.2 ((le_max_right R₁ R₂).trans (le_of_lt hp.2))⟩)⟩
  obtain ⟨M, hM⟩ := isTamedEnd_of_equation (L₀ := L₀) (L₁ := L₁) (Ω := Ω) (c := c) hb'
    (fun t ht => LinearMap.mem_ker.2 (h.boundary t (hRR.trans ht)))
    (fun t ht => LinearMap.mem_ker.2 (hedge t (hRR.trans ht)))
    (fun p hp => h.equation p ⟨hp.1, hRR.trans_lt hp.2⟩)
    (fun p hp => h.sq_apply _ ⟨(hmem p hp).1, hrO (hmem p hp).2⟩)
    fun p hp v => by
      rw [hΩa]
      exact htame _ (hmem p hp) v
  have hd : Disjoint L₀ L₁ := Submodule.disjoint_def.2 fun v hv hw =>
    Complex.ext (LinearMap.mem_ker.1 hv) (LinearMap.mem_ker.1 hw)
  obtain ⟨δ, hδ, C, hC⟩ := exists_norm_le_exp_at_end L₀ L₁ hd Ω
    (fun v w => by rw [hΩa, hΩa]; simp only [area]; ring)
    (fun v hv w hw => by
      have h1 : v.re = 0 := LinearMap.mem_ker.1 hv
      have h2 : w.re = 0 := LinearMap.mem_ker.1 hw
      rw [hΩa]; simp [area, h1, h2])
    (fun v hv w hw => by
      have h1 : v.im = 0 := LinearMap.mem_ker.1 hv
      have h2 : w.im = 0 := LinearMap.mem_ker.1 hw
      rw [hΩa]; simp [area, h1, h2]) hc M
  obtain ⟨δ', hδ', hD⟩ := exists_rate_forall_iteratedFDerivWithin_le hb' hδ (hC g R' hM)
  exact ⟨R', hRR, hb'.1, δ', hδ', hD⟩

end BorderedFloer.CurveBootstrap
