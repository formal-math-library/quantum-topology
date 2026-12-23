/-
Zeros of the equation in a chart are holomorphic discs.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.GLUB.ChartBounds
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep

/-!
# Zeros of the equation in a chart are discs

In a chart family along the strip of a disc, a section of class `W^{1,p}`, `2 < p < ∞`, whose
values stay in a smaller ball and which is a zero of the equation of the strip, is the section of
a holomorphic Whitney disc: it is smooth inside by the interior regularity of quasilinear
Cauchy-Riemann systems, has the edge conditions by its boundary values and tends to the
generators at the two ends.

## Main results

* `FloerAnalysis.TR.memLp_jetExpr_chart`: the expression of the equation is in `L^p`.
* `FloerAnalysis.TR.exists_disc_of_stripMap_eq_zero`: a zero is the section of a disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {P : Type*}
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Along a section with values in a smaller ball the expression of the equation in a chart
family is in `L^p`. -/
theorem memLp_jetExpr_chart (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {c : P}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J c)) {ξ : StripSections d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    MemLp (fun q => jetExpr (chartLead Φ J) (chartZero Φ J) q (c, CR.jet ξ q)) p
      (volume.restrict strip) := by
  obtain ⟨r, hrρ, hr⟩ := hξ
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hR1 : 0 ≤ R + 1 := by linarith [h.time_nonneg]
  have hsub : (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : Fin d → ℂ) r ⊆ V := fun q hq =>
    h.subset_source ⟨hq.1, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.2).trans_lt hrρ)⟩
  have hsm := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
  have hS : V ∩ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (Fin d → ℂ)) ⊆
      V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} := fun q hq => ⟨hq.1, hq.2.1.1⟩
  have hend := fun (q : ℝ × ℝ) (hq : q.1 ∈ Icc (0 : ℝ) 1) (v : Fin d → ℂ)
      (hv : v ∈ closedBall (0 : Fin d → ℂ) r) =>
    GLUB.chart_coefficients_eq_clamp_of_ends (J := J c) h.time_nonneg h.isOpen_source h.contMDiffOn
      h.static_pos h.static_neg (hsub ⟨⟨hq, mem_univ _⟩, hv⟩)
  obtain ⟨_, CA, -, -, hA⟩ := GLUB.exists_fibre_bounds h.isOpen_source (hsm.1.mono hS) hR1 hsub
    fun q hq v hv => (hend q hq v hv).1
  obtain ⟨DB, CB, hCB0, -, hB⟩ := GLUB.exists_fibre_bounds h.isOpen_source (hsm.2.mono hS) hR1
    hsub fun q hq v hv => (hend q hq v hv).2
  set u := CR.rep ξ with hu
  have hmem : MapsTo (fun q => (q, u q)) strip (V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1}) := fun q hq =>
    ⟨hsub ⟨hq, mem_closedBall_zero_iff.2 (hr q)⟩, hq.1⟩
  have huc : ContinuousOn u strip := CR.continuousOn_rep ξ
  have hAc : ContinuousOn (fun q => GLUB.chartA Φ (J c) (q, u q)) strip :=
    hsm.1.continuousOn.comp (continuousOn_id.prodMk huc) hmem
  have hBc : ContinuousOn (fun q => GLUB.chartB Φ (J c) (q, u q)) strip :=
    hsm.2.continuousOn.comp (continuousOn_id.prodMk huc) hmem
  have hms : MeasurableSet strip := CR.measurableSet_strip
  have hj := Lp.memLp (CR.jet ξ)
  have hu' : MemLp u p (volume.restrict strip) :=
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp_memLp' hj).ae_eq
      (CR.rep_ae_eq ξ)
  have hs : MemLp (fun q => (CR.jet ξ q).2.1) p (volume.restrict strip) :=
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hj
  have ht : MemLp (fun q => (CR.jet ξ q).2.2) p (volume.restrict strip) :=
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hj
  have hAt : MemLp (fun q => GLUB.chartA Φ (J c) (q, u q) (CR.jet ξ q).2.2) p
      (volume.restrict strip) := by
    refine ht.of_le_mul (c := CA) ?_ ?_
    · exact (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
        ((hAc.aestronglyMeasurable hms).prodMk ht.1)
    filter_upwards [ae_restrict_mem hms] with q hq
    exact ((GLUB.chartA Φ (J c) (q, u q)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hA q hq.1 (u q) (mem_closedBall_zero_iff.2 (hr q))).2.1 (norm_nonneg _))
  -- at the zero section the term of order zero has compact support
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hzero : ∀ q ∈ strip, q ∉ K → GLUB.chartB Φ (J c) (q, 0) = 0 := by
    intro q hq hqK
    have hV0 : (q, (0 : Fin d → ℂ)) ∈ V := hsub ⟨hq, mem_closedBall_self hr0⟩
    have hnear : ∀ᶠ q' in 𝓝 q, (q', (0 : Fin d → ℂ)) ∈ V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (h.isOpen_source.mem_nhds hV0)
    have hmd := (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV0)).mdifferentiableAt
      (by simp)
    rcases lt_or_ge R q.2 with hlt | hge
    · refine GLUB.chartB_eq_zero (y := y) hmd ?_
      filter_upwards [hnear, (isOpen_lt continuous_const continuous_snd).mem_nhds hlt]
        with q' h₁ h₂ using h.zero_pos q' h₁ h₂
    · refine GLUB.chartB_eq_zero (y := x) hmd ?_
      have hlt : q.2 < -R := by
        by_contra hn
        exact hqK ⟨hq.1, by linarith [not_lt.1 hn], by linarith⟩
      filter_upwards [hnear, (isOpen_lt continuous_snd continuous_const).mem_nhds hlt]
        with q' h₁ h₂ using h.zero_neg q' h₁ h₂
  have hind : MemLp (K.indicator fun _ : ℝ × ℝ => CB) p (volume.restrict strip) :=
    memLp_indicator_const p hKc.measurableSet CB
      (Or.inr ((Measure.restrict_apply_le _ _).trans_lt hKc.measure_lt_top).ne)
  have hBt : MemLp (fun q => GLUB.chartB Φ (J c) (q, u q)) p (volume.restrict strip) := by
    refine ((hu'.norm.const_mul CB).add hind).mono (hBc.aestronglyMeasurable hms) ?_
    filter_upwards [ae_restrict_mem hms] with q hq
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply]
    have hqb : u q ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2 (hr q)
    have hd : ‖GLUB.chartB Φ (J c) (q, u q) - GLUB.chartB Φ (J c) (q, 0)‖ ≤ CB * ‖u q‖ := by
      simpa using (convex_closedBall (0 : Fin d → ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun v hv => (hB q hq.1 v hv).1) (fun v hv => (hB q hq.1 v hv).2.2.1)
        (mem_closedBall_self hr0) hqb
    have h0 : ‖GLUB.chartB Φ (J c) (q, 0)‖ ≤ K.indicator (fun _ : ℝ × ℝ => CB) q := by
      by_cases hqK : q ∈ K
      · rw [indicator_of_mem hqK]
        exact (hB q hq.1 0 (mem_closedBall_self hr0)).2.1
      · rw [indicator_of_notMem hqK, hzero q hq hqK, norm_zero]
    have htri := norm_add_le (GLUB.chartB Φ (J c) (q, u q) - GLUB.chartB Φ (J c) (q, 0))
      (GLUB.chartB Φ (J c) (q, 0))
    rw [sub_add_cancel] at htri
    linarith
  refine ((hs.add hAt).add hBt).ae_eq ?_
  filter_upwards [CR.rep_ae_eq ξ] with q hq
  simp only [Pi.add_apply, jetExpr, chartLead, chartZero, hu, hq]

/-- A zero of the equation of the strip in a chart family is the section of a holomorphic Whitney
disc. -/
theorem exists_disc_of_stripMap_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {c : P}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J c)) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    {ξ : StripSections d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (h0 : stripMap (chartLead Φ J) (chartZero Φ J) (c, ξ) = 0) :
    ∃ v : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y v ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J c) v ∧ IsSectionOf Φ ρ ξ v := by
  have hmemLp := memLp_jetExpr_chart h hJ hξ
  obtain ⟨r, hrρ, hr⟩ := hξ
  set u := CR.rep ξ with hu
  have hball : ∀ q, u q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hr q).trans_lt hrρ)
  have hmemV : ∀ q ∈ strip, (q, u q) ∈ V := fun q hq => h.subset_source ⟨hq, hball q⟩
  have hae : ∀ᵐ q ∂volume.restrict strip, (CR.jet ξ q).2.1 +
      GLUB.chartA Φ (J c) (q, u q) (CR.jet ξ q).2.2 = -GLUB.chartB Φ (J c) (q, u q) := by
    rw [stripMap, dif_pos hmemLp] at h0
    filter_upwards [(MemLp.toLp_eq_toLp_iff hmemLp MemLp.zero).1
      (h0.trans (MemLp.toLp_zero _).symm), CR.rep_ae_eq ξ] with q hq hq'
    simp only [jetExpr, chartLead, chartZero, hq', Pi.zero_apply] at hq
    exact eq_neg_of_add_eq_zero_left hq
  -- regularity inside
  have hU : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hUs : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen (V ∩ {q | q.1.1 ∈ Ioo (0 : ℝ) 1}) :=
    h.isOpen_source.inter (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst))
  have hsm := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
  have hOS : V ∩ {q | q.1.1 ∈ Ioo (0 : ℝ) 1} ⊆ V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} :=
    fun q hq => ⟨hq.1, Ioo_subset_Icc_self hq.2⟩
  have hA2 : ∀ q ∈ V ∩ {q | q.1.1 ∈ Ioo (0 : ℝ) 1}, ∀ v,
      GLUB.chartA Φ (J c) q (GLUB.chartA Φ (J c) q v) = -v := fun q hq v => by
    have hinv := h.isInvertible q hq.1
    simp only [GLUB.chartA, ContinuousLinearMap.comp_apply, hinv.self_apply_inverse]
    rw [show GLUB.flatPath (J c) q.1.1 (Φ q) (GLUB.flatPath (J c) q.1.1 (Φ q)
        (GLUB.fibreDeriv Φ q v)) = -GLUB.fibreDeriv Φ q v from
      hJ.1 q.1.1 (Ioo_subset_Icc_self hq.2) _ _, map_neg, hinv.inverse_apply_self]
  have hloc : ∀ K ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), IsCompact K →
      MemLp (fun q => (CR.jet ξ q).2.1) p (volume.restrict K) ∧
        MemLp (fun q => (CR.jet ξ q).2.2) p (volume.restrict K) := fun K hK _ => by
    have hj := (Lp.memLp (CR.jet ξ)).mono_measure (Measure.restrict_mono (hK.trans hUs) le_rfl)
    exact ⟨((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hj,
      ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hj⟩
  obtain ⟨husm, hueq⟩ := contDiffOn_of_weak_quasilinear hp hp' hU hO (hsm.1.mono hOS)
      (hsm.2.neg.mono hOS)
    hA2 ((CR.continuousOn_rep ξ).mono hUs) (fun z hz => ⟨hmemV z (hUs hz), hz.1⟩)
    (fun K hK hKc => (hloc K hK hKc).1) (fun K hK hKc => (hloc K hK hKc).2)
    ((ξ.2.1.1.congr (CR.rep_ae_eq ξ) EventuallyEq.rfl).mono hUs)
    ((ξ.2.1.2.congr (CR.rep_ae_eq ξ) EventuallyEq.rfl).mono hUs)
    (ae_mono (Measure.restrict_mono hUs le_rfl) hae)
  -- the ends
  have hend : ∀ (z : X) (t₀ : ℝ) (l : Filter (ℝ × ℝ)), l ≤ 𝓟 strip →
      Tendsto (fun q : ℝ × ℝ => |q.2|) l atTop → (∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, t₀), 0) = z) →
      (∀ᶠ q in l, Φ (q, u q) = Φ ((q.1, t₀), u q)) →
      Tendsto (fun q => Φ (q, u q)) l (𝓝 z) := by
    intro z t₀ l hl hlarge hz hstat
    refine Tendsto.congr' (hstat.mono fun q hq => hq.symm) (tendsto_def.2 fun N hN => ?_)
    have hev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ a : ℝ × (Fin d → ℂ) in 𝓝 (s, 0),
        Φ ((a.1, t₀), a.2) ∈ N := fun s hs => by
      have hc : ContinuousAt (fun a : ℝ × (Fin d → ℂ) => Φ ((a.1, t₀), a.2)) (s, 0) :=
        (h.contMDiffOn.continuousOn.continuousAt (h.isOpen_source.mem_nhds
          (h.subset_source ⟨⟨hs, trivial⟩, mem_ball_self h.radius_pos⟩))).comp_of_eq
          (by fun_prop) rfl
      exact hc.preimage_mem_nhds (by simpa [hz s hs] using hN)
    obtain ⟨δ, hδ, hδN⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : Fin d → ℂ, ‖w‖ ≤ δ →
        Φ ((s, t₀), w) ∈ N := by
      obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff.1
        (isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : Fin d → ℂ))
          (P := fun w s => Φ ((s, t₀), w) ∈ N) fun s hs =>
            (continuous_swap.tendsto ((0 : Fin d → ℂ), s)).eventually (hev s hs))
      exact ⟨δ / 2, half_pos hδ, fun s hs w hw =>
        hδN (by rw [dist_zero_right]; linarith) s hs⟩
    obtain ⟨T, hT⟩ := exists_norm_rep_le_of_large hp hp' ξ hδ
    filter_upwards [hlarge.eventually (eventually_ge_atTop T), hl (mem_principal_self strip)]
      with q hq hqs using hδN q.1 hqs.1 _ (hT q hqs hq)
  have hmem0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (((s, t), 0) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ V :=
    fun s hs t => h.subset_source ⟨⟨hs, trivial⟩, mem_ball_self h.radius_pos⟩
  have htop : Tendsto (fun q => Φ (q, u q)) GLUB.stripTop (𝓝 y) := by
    refine hend y (R + 1) _ inf_le_right
      (tendsto_abs_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left))
      (fun s hs => h.zero_pos _ (hmem0 s hs _) (lt_add_one R)) ?_
    filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually (eventually_gt_atTop R),
      mem_inf_of_right (mem_principal_self _)] with q hq hqs
    exact (h.static_pos (q, u q) (R + 1) (hmemV q hqs) hq (lt_add_one R)).2
  have hbot : Tendsto (fun q => Φ (q, u q)) GLUB.stripBot (𝓝 x) := by
    refine hend x (-(R + 1)) _ inf_le_right
      (tendsto_abs_atBot_atTop.comp (tendsto_comap.mono_left inf_le_left))
      (fun s hs => h.zero_neg _ (hmem0 s hs _) (by simp)) ?_
    filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually (eventually_lt_atBot (-R)),
      mem_inf_of_right (mem_principal_self _)] with q hq hqs
    exact (h.static_neg (q, u q) (-(R + 1)) (hmemV q hqs) hq (by simp)).2
  obtain ⟨v, hv, hhol, hform⟩ := GLUB.exists_disc_of_section (J := J c) (Tα := Tα) (Tβ := Tβ)
    hJ.1 h.isOpen_source h.contMDiffOn h.isInvertible (CR.continuousOn_rep ξ) hmemV husm
    (fun q hq => by rw [hueq q ⟨hq, trivial⟩, neg_add_cancel]) hbot htop
    (fun t => (h.edge_zero t _ (hball _)).2 (CR.rep_mem_left ξ t))
    (fun t => (h.edge_one t _ (hball _)).2 (CR.rep_mem_right ξ t)) hx hy
  exact ⟨v, hv, hhol, ⟨r, hrρ, hr⟩, hform⟩

end FloerAnalysis.TR
