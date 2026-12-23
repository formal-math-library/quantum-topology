/-
Strips in a glued chart represent the juxtaposition of classes.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.GLUB.GluedChart
import Canon.Lemmas.FloerAnalysis.GLUB.StripJuxtapose

/-!
# The class of a glued disc

In a chart family along a strip any two continuous sections that are real on the edges and tend to
zero at the ends give discs of one class.  So a disc that is such a section of the glued chart has
the class of the juxtaposition: cut off the two sections near the common end and concatenate.

## Main statements

* `FloerAnalysis.GLUB.mk_eq_mk_of_isDiscChart`: two discs that are sections of one chart family.
* `FloerAnalysis.GLUB.IsJoinedChart.mk_eq_juxtapose`: the class of a disc in the glued chart.
-/

open scoped Manifold Topology unitInterval
open Set Filter Metric
open HeegaardFloer (strip realVectors WhitneyClass IsWhitneyDisk)

noncomputable section

namespace FloerAnalysis.GLUB

variable {d : ℕ}

/-- A continuous section over the strip with values in the ball of radius `ρ`, real on both edges
and tending to zero at both ends. -/
structure IsBallSection (ρ : ℝ) (ξ : ℝ × ℝ → Fin d → ℂ) : Prop where
  /-- The section is continuous up to the edges. -/
  continuousOn : ContinuousOn ξ strip
  /-- The values lie in the ball. -/
  mem_ball : ∀ p ∈ strip, ξ p ∈ ball (0 : Fin d → ℂ) ρ
  /-- The values at `s = 0` are real. -/
  edge_zero : ∀ t : ℝ, ξ (0, t) ∈ realVectors d
  /-- The values at `s = 1` are real. -/
  edge_one : ∀ t : ℝ, ξ (1, t) ∈ realVectors d
  /-- The section tends to zero at `-∞`. -/
  tendsto_bot : Tendsto ξ stripBot (𝓝 0)
  /-- The section tends to zero at `+∞`. -/
  tendsto_top : Tendsto ξ stripTop (𝓝 0)

namespace IsBallSection

variable {ρ : ℝ} {ξ η : ℝ × ℝ → Fin d → ℂ}

/-- Multiplying by a function of the time with values in `[-1, 1]` keeps a ball section. -/
theorem smul_time (h : IsBallSection ρ ξ) {c : ℝ → ℝ} (hc : Continuous c)
    (hc1 : ∀ t, |c t| ≤ 1) : IsBallSection ρ fun p => c p.2 • ξ p := by
  have hle : ∀ p, ‖c p.2 • ξ p‖ ≤ ‖ξ p‖ := fun p => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1 _)
  refine ⟨(hc.comp continuous_snd).continuousOn.smul h.continuousOn, fun p hp => ?_,
    fun t => (CR.realSubspace d).smul_mem _ (h.edge_zero t),
    fun t => (CR.realSubspace d).smul_mem _ (h.edge_one t),
    squeeze_zero_norm hle (tendsto_zero_iff_norm_tendsto_zero.1 h.tendsto_bot),
    squeeze_zero_norm hle (tendsto_zero_iff_norm_tendsto_zero.1 h.tendsto_top)⟩
  rw [mem_ball_zero_iff]
  exact (hle p).trans_lt (mem_ball_zero_iff.1 (h.mem_ball p hp))

/-- Two ball sections that vanish at the times where they are joined concatenate to one. -/
theorem concat (hξ : IsBallSection ρ ξ) (hη : IsBallSection ρ η) {T₁ T₂ : ℝ}
    (hξ0 : ∀ s, ξ (s, T₁) = 0) (hη0 : ∀ s, η (s, -T₂) = 0) :
    IsBallSection ρ (stripConcat T₁ T₂ ξ η) := by
  refine ⟨ContinuousOn.if ?_ ?_ ?_, fun p hp => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨-, hp⟩
    have ht : t = 0 := frontier_le_subset_eq continuous_snd continuous_const hp
    subst ht
    simp [hξ0, hη0]
  · exact hξ.continuousOn.comp (by fun_prop) fun p hp => ⟨hp.1.1, mem_univ _⟩
  · exact hη.continuousOn.comp (by fun_prop) fun p hp => ⟨hp.1.1, mem_univ _⟩
  · unfold stripConcat
    split_ifs
    exacts [hξ.mem_ball _ ⟨hp.1, mem_univ _⟩, hη.mem_ball _ ⟨hp.1, mem_univ _⟩]
  · unfold stripConcat
    split_ifs
    exacts [hξ.edge_zero _, hη.edge_zero _]
  · unfold stripConcat
    split_ifs
    exacts [hξ.edge_one _, hη.edge_one _]
  · have h : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 + T₁)) stripBot stripBot := by
      rw [stripBot, tendsto_inf, tendsto_comap_iff, tendsto_principal]
      refine ⟨tendsto_atBot_add_const_right _ T₁ (tendsto_comap.mono_left inf_le_left), ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp using ⟨hp.1, mem_univ _⟩
    refine (hξ.tendsto_bot.comp h).congr' ?_
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (0 : ℝ)))] with p hp
    rw [Function.comp_apply, stripConcat, if_pos (mem_Iic.1 hp)]
  · have h : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 - T₂)) stripTop stripTop := by
      rw [stripTop, tendsto_inf, tendsto_comap_iff, tendsto_principal]
      refine ⟨tendsto_atTop_add_const_right _ (-T₂) (tendsto_comap.mono_left inf_le_left), ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp using ⟨hp.1, mem_univ _⟩
    refine (hη.tendsto_top.comp h).congr' ?_
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ)))] with p hp
    rw [Function.comp_apply, stripConcat, if_neg (not_le.2 (mem_Ioi.1 hp))]

end IsBallSection

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y z : X}

section Chart

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- Where the time is fixed, a chart family tends to its value at zero, uniformly across. -/
theorem tendsto_chart_slice (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {t : ℝ} {a : X}
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, t), 0) = a) :
    Tendsto (fun q : ℝ × (Fin d → ℂ) => Φ ((q.1, t), q.2))
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ 𝓝[ball 0 ρ] 0) (𝓝 a) := by
  intro O hO
  obtain ⟨O', hO', hopen, hmem⟩ := mem_nhds_iff.1 hO
  have hcont : ∀ s ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun q : (Fin d → ℂ) × ℝ => Φ ((q.2, t), q.1)) (0, s) := fun s hs => by
    have hV : ((s, t), (0 : Fin d → ℂ)) ∈ V :=
      hD.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hD.radius_pos⟩
    exact (hD.contMDiffOn.continuousOn.continuousAt (hD.isOpen_source.mem_nhds hV)).comp
      (f := fun q : (Fin d → ℂ) × ℝ => ((q.2, t), q.1)) (by fun_prop)
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually
    (x₀ := (0 : Fin d → ℂ)) (P := fun v s => Φ ((s, t), v) ∈ O') fun s hs =>
      (hcont s hs).preimage_mem_nhds (hopen.mem_nhds (by simp only [ha s hs]; exact hmem))
  rw [mem_map]
  filter_upwards [prod_mem_prod (mem_principal_self (Icc (0 : ℝ) 1))
    (mem_nhdsWithin_of_mem_nhds hev)] with q hq
  exact hO' (hq.2 q.1 hq.1)

/-- A chart family tends to the generators at the ends, uniformly in the fibre near zero. -/
theorem tendsto_chart_ends (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    Tendsto Φ (stripBot ×ˢ 𝓝[ball (0 : Fin d → ℂ) ρ] 0) (𝓝 x) ∧
      Tendsto Φ (stripTop ×ˢ 𝓝[ball (0 : Fin d → ℂ) ρ] 0) (𝓝 y) := by
  have hV : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {v : Fin d → ℂ}, v ∈ ball (0 : Fin d → ℂ) ρ →
      ((s, t), v) ∈ V := fun hs _ hv => hD.subset_source ⟨⟨hs, mem_univ _⟩, hv⟩
  have hfst : ∀ {L : Filter ℝ}, Tendsto (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1.1, q.2))
      ((comap Prod.snd L ⊓ 𝓟 strip) ×ˢ 𝓝[ball (0 : Fin d → ℂ) ρ] 0)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ 𝓝[ball (0 : Fin d → ℂ) ρ] 0) := fun {L} =>
    Tendsto.prodMk (tendsto_principal.2 (mem_of_superset
      (prod_mem_prod (mem_inf_of_right (mem_principal_self strip)) univ_mem)
        fun q hq => hq.1.1)) tendsto_snd
  constructor
  · refine ((tendsto_chart_slice hD fun s hs => hD.zero_neg (s, -R - 1)
      (hV hs (mem_ball_self hD.radius_pos)) (by simp)).comp hfst).congr' ?_
    filter_upwards [prod_mem_prod (inter_mem_inf (preimage_mem_comap (Iio_mem_atBot (-R)))
      (mem_principal_self strip)) self_mem_nhdsWithin] with q hq
    exact ((hD.static_neg q (-R - 1) (hV hq.1.2.1 hq.2) hq.1.1 (by linarith)).2).symm
  · refine ((tendsto_chart_slice hD fun s hs => hD.zero_pos (s, R + 1)
      (hV hs (mem_ball_self hD.radius_pos)) (by simp)).comp hfst).congr' ?_
    filter_upwards [prod_mem_prod (inter_mem_inf (preimage_mem_comap (Ioi_mem_atTop R))
      (mem_principal_self strip)) self_mem_nhdsWithin] with q hq
    exact ((hD.static_pos q (R + 1) (hV hq.1.2.1 hq.2) hq.1.1 (by linarith)).2).symm

/-- A ball section of a chart family is the strip form of a Whitney disk. -/
theorem exists_whitneyDisk_of_isBallSection (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : IsBallSection ρ ξ) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u ∧
      ∀ p ∈ strip, stripForm u p = Φ (p, ξ p) := by
  have hlim : ∀ {L : Filter ℝ}, Tendsto ξ (comap Prod.snd L ⊓ 𝓟 strip) (𝓝 0) →
      Tendsto ξ (comap Prod.snd L ⊓ 𝓟 strip) (𝓝[ball 0 ρ] 0) := fun h =>
    tendsto_nhdsWithin_iff.2 ⟨h, mem_inf_of_right hξ.mem_ball⟩
  obtain ⟨hb, ht⟩ := tendsto_chart_ends hD
  exact exists_whitneyDisk_of_strip
    (hD.contMDiffOn.continuousOn.comp (continuousOn_id.prodMk hξ.continuousOn)
      fun p hp => hD.subset_source ⟨hp, hξ.mem_ball p hp⟩)
    (hb.comp (tendsto_id.prodMk (hlim hξ.tendsto_bot)))
    (ht.comp (tendsto_id.prodMk (hlim hξ.tendsto_top)))
    (fun t => (hD.edge_zero t _ (hξ.mem_ball _ ⟨by norm_num, mem_univ _⟩)).2 (hξ.edge_zero t))
    (fun t => (hD.edge_one t _ (hξ.mem_ball _ ⟨by norm_num, mem_univ _⟩)).2 (hξ.edge_one t)) hx hy

/-- **Two discs that are ball sections of one chart family have one class.** -/
theorem mk_eq_mk_of_isDiscChart (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {ξ η : ℝ × ℝ → Fin d → ℂ} (hξ : IsBallSection ρ ξ) (hη : IsBallSection ρ η)
    {u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    (hu : ∀ p ∈ strip, stripForm u.1 p = Φ (p, ξ p))
    (hv : ∀ p ∈ strip, stripForm v.1 p = Φ (p, η p)) :
    (Quot.mk _ u : WhitneyClass Tα Tβ x y) = Quot.mk _ v :=
  mk_eq_mk_of_chart (L₀ := CR.realSubspace d) (L₁ := CR.realSubspace d) (convex_ball 0 ρ)
    (hD.contMDiffOn.continuousOn.mono hD.subset_source) (tendsto_chart_ends hD).1
    (tendsto_chart_ends hD).2 (fun t v hv hr => (hD.edge_zero t v hv).2 hr)
    (fun t v hv hr => (hD.edge_one t v hv).2 hr) hξ.continuousOn hη.continuousOn hξ.mem_ball
    hη.mem_ball (fun t => ⟨hξ.edge_zero t, hη.edge_zero t⟩)
    (fun t => ⟨hξ.edge_one t, hη.edge_one t⟩) hξ.tendsto_bot hη.tendsto_bot hξ.tendsto_top
    hη.tendsto_top hu hv

end Chart

variable {ρ R T : ℝ} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- **The class of a glued disc.**  For two joined chart families, a disc that is a ball section
of the glued family has the class of the juxtaposition of any two discs that are ball sections of
the two families. -/
theorem IsJoinedChart.mk_eq_juxtapose
    (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hT : R < T)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    {ξ₁ ξ₂ ζ : ℝ × ℝ → Fin d → ℂ} (hξ₁ : IsBallSection ρ ξ₁) (hξ₂ : IsBallSection ρ ξ₂)
    (hζ : IsBallSection ρ ζ)
    {u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    {v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}}
    {w : {w : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x z w}}
    (hu : ∀ p ∈ strip, stripForm u.1 p = Φ₁ (p, ξ₁ p))
    (hv : ∀ p ∈ strip, stripForm v.1 p = Φ₂ (p, ξ₂ p))
    (hw : ∀ p ∈ strip, stripForm w.1 p = glueTime T Φ₁ Φ₂ (p, ζ p)) :
    (Quot.mk _ w : WhitneyClass Tα Tβ x z) = juxtapose (Quot.mk _ u) (Quot.mk _ v) := by
  -- cut the two sections off before the common end
  set c : ℝ → ℝ := fun t => max 0 (min 1 (T - t))
  have hc : Continuous c := by fun_prop
  have hc1 : ∀ t, |c t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hc0 : ∀ t, T ≤ t → c t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 ht))
  set η₁ : ℝ × ℝ → Fin d → ℂ := fun p => c p.2 • ξ₁ p
  set η₂ : ℝ × ℝ → Fin d → ℂ := fun p => c (-p.2) • ξ₂ p
  have hη₁ : IsBallSection ρ η₁ := hξ₁.smul_time hc hc1
  have hη₂ : IsBallSection ρ η₂ :=
    hξ₂.smul_time (c := fun t => c (-t)) (hc.comp continuous_neg) fun t => hc1 _
  obtain ⟨u', hu'W, hu'⟩ := exists_whitneyDisk_of_isBallSection h.fst hx hy hη₁
  obtain ⟨v', hv'W, hv'⟩ := exists_whitneyDisk_of_isBallSection h.snd hy hz hη₂
  have hu'y : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T ≤ t → stripForm u' (s, t) = y := fun s hs t ht => by
    rw [hu' _ ⟨hs, mem_univ _⟩, show η₁ (s, t) = 0 by simp [η₁, hc0 t ht]]
    exact h.fst.zero_pos _
      (h.fst.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.fst.radius_pos⟩)
      (show R < t by linarith)
  have hv'y : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -T → stripForm v' (s, t) = y := fun s hs t ht => by
    rw [hv' _ ⟨hs, mem_univ _⟩, show η₂ (s, t) = 0 by simp [η₂, hc0 (-t) (by linarith)]]
    exact h.snd.zero_neg _
      (h.snd.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.snd.radius_pos⟩)
      (show t < -R by linarith)
  obtain ⟨w', hw'W, hw'⟩ := exists_whitneyDisk_concat hu'W hv'W hx hz hu'y hv'y
  have hζ' : IsBallSection ρ (stripConcat T T η₁ η₂) := hη₁.concat hη₂
    (fun s => by simp [η₁, hc0 T le_rfl]) (fun s => by simp [η₂, hc0 T le_rfl])
  have hform : ∀ p ∈ strip,
      stripForm w' p = glueTime T Φ₁ Φ₂ (p, stripConcat T T η₁ η₂ p) := fun p hp => by
    rw [hw' p hp]
    by_cases h0 : p.2 ≤ 0
    · simp only [stripConcat, glueTime, if_pos h0, hu' (p.1, p.2 + T) ⟨hp.1, mem_univ _⟩]
      rw [show p + ((0 : ℝ), T) = (p.1, p.2 + T) from Prod.ext (add_zero _) rfl]
    · simp only [stripConcat, glueTime, if_neg h0, hv' (p.1, p.2 - T) ⟨hp.1, mem_univ _⟩]
      rw [show p + ((0 : ℝ), -T) = (p.1, p.2 - T) from
        Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm]
  exact ((mk_eq_mk_of_isDiscChart (v := ⟨w', hw'W⟩) (h.isDiscChart_glue hT) hζ hζ' hw hform).trans
    (mk_eq_juxtapose_of_concat (u := ⟨u', hu'W⟩) (v := ⟨v', hv'W⟩) hx hy hz hu'y hv'y hw')).trans
    (congrArg₂ juxtapose (mk_eq_mk_of_isDiscChart (u := ⟨u', hu'W⟩) h.fst hη₁ hξ₁ hu' hu)
      (mk_eq_mk_of_isDiscChart (u := ⟨v', hv'W⟩) h.snd hη₂ hξ₂ hv' hv))

end FloerAnalysis.GLUB
