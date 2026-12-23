/-
The sign of a disc with a crossing added in a chart family with the crossing last.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockOrientation
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining

/-!
# The sign of a disc with a crossing added

When the coefficients of a chart family in dimension `d + 1` are blockwise those of one in
dimension `d` and a constant crossing, and its fibres at the edges and ends match the framed tori
blockwise, a rigid disc that is the section `f` of the small chart and the disc that is the
section `(f, 0)` of the large one have the same sign, the large system of signs restricted.

## Main results

* `FarFloer.Signs.hasDiskSign_inl`: the sign of the large disc is that of the small one.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Continuation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The first block keeps the norm. -/
theorem norm_inl_lastSplitting (v : Fin d → ℂ) : ‖(lastSplitting d).inl v‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) k <;>
      simp [lastSplitting, FibreSplitting.inl, norm_le_pi_norm]
  · simpa [lastSplitting, FibreSplitting.inl] using
      norm_le_pi_norm ((lastSplitting d).inl v) i.castSucc

/-- The first component does not increase the norm. -/
theorem norm_fst_lastSplitting_le (z : Fin (d + 1) → ℂ) : ‖(lastSplitting d).fst z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simpa [lastSplitting, FibreSplitting.fst, Fin.init] using norm_le_pi_norm z i.castSucc

/-- A decaying section stays one with a zero component added. -/
theorem isDecayingSection_inl {ρ : ℝ} {f : ℝ × ℝ → Fin d → ℂ} (hf : IsDecayingSection ρ f) :
    IsDecayingSection ρ fun q => (lastSplitting d).inl (f q) := by
  obtain ⟨⟨hb₀, hb⟩, ⟨r, hr, hle⟩, hedge, δ, hδ, C, hC⟩ := hf
  set L := (lastSplitting d).inl
  refine ⟨⟨fun i => L.contDiff.comp_contDiffOn (hb₀ i), fun k hk => ?_⟩,
    ⟨r, hr, fun q hq => (norm_inl_lastSplitting _).trans_le (hle q hq)⟩,
    fun q hq he => (lastSplitting d).inl_mem_realVectors (hedge q hq he),
    δ, hδ, C, fun q hq => (norm_inl_lastSplitting _).trans_le (hC q hq)⟩
  obtain ⟨C', hC'⟩ := hb k hk
  refine ⟨‖L‖ * C', fun i q hq => ?_⟩
  refine (L.norm_iteratedFDerivWithin_comp_left (hb₀ i q hq) uniqueDiffOn_strip hq
    (WithTop.coe_le_coe.2 hk)).trans ?_
  exact mul_le_mul_of_nonneg_left (hC' i q hq) (norm_nonneg L)

section Chart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}

/-- **The limit frame of a representative** at an end where the chart family is static with zero
section `z` is the fibre derivative there. -/
theorem eq_fibreDeriv_of_endLimit (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hf : IsDecayingSection ρ f) {z : X} {σ : ℤˣ}
    (hzero : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z)
    (hstat : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < ((σ : ℤ) : ℝ) * q.1.2 →
      R < ((σ : ℤ) : ℝ) * t → ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2))
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : EndLimit ((Transverse.chartRep Φ J f).frameInChart z) l σ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    l s = GLUB.fibreDeriv Φ ((s, ((σ : ℤ) : ℝ) * (R + 1)), 0) := by
  set c : ℝ := ((σ : ℤ) : ℝ)
  have hcc : ∀ t : ℝ, c * (c * t) = t := fun t => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [c]
  set p₀ : ℝ × ℝ := (s, c * (R + 1))
  have hR₀ : R < c * p₀.2 := by show R < c * (c * (R + 1)); rw [hcc]; exact lt_add_one R
  have hV₀ : (p₀, (0 : Fin d → ℂ)) ∈ V :=
    hc.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hc.radius_pos⟩
  obtain ⟨hUo, hg⟩ := Transverse.contDiffOn_chart_comp hc z
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hgdef
  set O : Set (Fin d → ℂ) :=
    ball 0 ρ ∩ (fun v : Fin d → ℂ => (p₀, v)) ⁻¹' (V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source)
    with hO
  have hOo : IsOpen O := isOpen_ball.inter (hUo.preimage (by fun_prop))
  have h0O : (0 : Fin d → ℂ) ∈ O := ⟨mem_ball_self hc.radius_pos, hV₀, by
    show Φ (p₀, 0) ∈ (chartAt (Fin d → ℂ) z).source
    rw [hzero p₀ hV₀ hR₀]
    exact mem_chart_source _ z⟩
  -- the frame in the chart is the derivative of one slice
  have hslice : ∀ (q : ℝ × ℝ) (v : Fin d → ℂ), (q, v) ∈ V → Φ (q, v) ∈ (chartAt _ z).source →
      fderiv ℝ (fun w => g (q, w)) v = (fderiv ℝ g (q, v)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := fun q v hqV hqz =>
    (HasFDerivAt.comp v ((hg.contDiffAt (hUo.mem_nhds ⟨hqV, hqz⟩)).differentiableAt
      (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right q v)).fderiv
  set G : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun v => fderiv ℝ (fun w => g (p₀, w)) v
  have hG : ContinuousOn G O :=
    (((hg.comp (f := fun v : Fin d → ℂ => (p₀, v)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun v (hv : v ∈ O) => hv.2).fderiv_of_isOpen (m := 0) hOo (by simp))).continuousOn
  have hG₀ : G 0 = GLUB.fibreDeriv Φ (p₀, 0) := by
    have h1 := Transverse.frameInChart_chartRep (J := J) (ξ := fun _ => 0) hc hV₀ h0O.2.2
    rw [show G 0 = _ from hslice p₀ 0 hV₀ h0O.2.2, ← h1]
    show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ (p₀, 0)) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.fibreDeriv Φ (p₀, 0)) = _
    rw [hzero p₀ hV₀ hR₀, mfderiv_extChartAt_self]
    exact ContinuousLinearMap.id_comp _
  have hpath : Tendsto (fun n : ℝ => f (s, c * n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨T, hT⟩ := hf.exists_norm_le (half_pos hε)
    filter_upwards [eventually_ge_atTop (max T 0)] with n hn
    rw [dist_zero_right]
    have habs : T ≤ |c * n| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp [c, abs_of_nonneg ((le_max_right _ _).trans hn), (le_max_left _ _).trans hn]
    linarith [(hT (s, c * n) ⟨hs, mem_univ _⟩ habs).1]
  refine tendsto_nhds_unique (f := fun n : ℝ =>
    (Transverse.chartRep Φ J f).frameInChart z (s, c * n)) (l := atTop) ?_ ?_
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨T, hT⟩ := hl.exists_norm_sub_le (half_pos hε)
    filter_upwards [eventually_ge_atTop T] with n hn
    rw [dist_eq_norm]
    linarith [hT (s, c * n) ⟨hs, mem_univ _⟩ (by rw [hcc]; exact hn)]
  · have hlim : Tendsto (fun n : ℝ => G (f (s, c * n))) atTop (𝓝 (G 0)) :=
      ((hG.continuousAt (hOo.mem_nhds h0O)).tendsto).comp hpath
    rw [← hG₀]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop R, hpath.eventually (hOo.mem_nhds h0O)] with n hn hfO
    obtain ⟨hball, hV', hz'⟩ := hfO
    have hRn : R < c * (c * n) := by rwa [hcc]
    obtain ⟨hVn, hΦn⟩ := hstat (p₀, f (s, c * n)) (c * n) hV' hR₀ hRn
    have hzn : Φ ((s, c * n), f (s, c * n)) ∈ (chartAt (Fin d → ℂ) z).source := hΦn ▸ hz'
    rw [Transverse.frameInChart_chartRep hc hVn hzn, ← hslice _ _ hVn hzn]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hOo.mem_nhds ⟨hball, hV', hz'⟩] with v hv
    exact congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hstat (p₀, v) (c * n) hv.2.1 hR₀ hRn).2

/-- A representative over a class of discs stays late near its ends. -/
theorem exists_late_mem {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ)
    {N : Set X} (hN : IsOpen N) (hx : x ∈ N) (hy : y ∈ N) :
    ∃ T : ℝ, ∀ p ∈ HeegaardFloer.strip, T < |p.2| → r.map p ∈ N := by
  have key : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → z ∈ N → ∃ T : ℝ, ∀ p ∈ HeegaardFloer.strip,
      T ≤ ((σ : ℤ) : ℝ) * p.2 → r.map p ∈ N := fun {z σ} he hz => by
    obtain ⟨R₀, l, hsrc, -, hm, -, -⟩ := exists_rep_end hr he
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
    have hc : e.symm ⁻¹' N ∈ 𝓝 (e z) :=
      (continuousAt_extChartAt_symm z).preimage_mem_nhds
        ((hN.mem_nhds (by rwa [e.left_inv (mem_extChartAt_source z)])))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hc
    obtain ⟨T, hT⟩ := hm.exists_norm_sub_le (half_pos hε)
    refine ⟨max R₀ T, fun p hp hpT => ?_⟩
    have hps := hsrc p hp ((le_max_left _ _).trans hpT)
    rw [← e.left_inv hps]
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    linarith [hT p hp ((le_max_right _ _).trans hpT)]
  obtain ⟨T₁, h₁⟩ := key hr.2.2.2.2.2.1 hx
  obtain ⟨T₂, h₂⟩ := key hr.2.2.2.2.2.2 hy
  refine ⟨max T₁ T₂, fun p hp hpT => ?_⟩
  rcases le_total 0 p.2 with h | h
  · refine h₂ p hp ?_
    simpa [abs_of_nonneg h] using ((le_max_right _ _).trans hpT.le)
  · refine h₁ p hp ?_
    simpa [abs_of_nonpos h] using ((le_max_left _ _).trans hpT.le)

/-- The derivative in time of the map of a chart representative, read in a chart at its point. -/
theorem fderiv_map_chartRep (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hf : IsDecayingSection ρ f) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (w : ℝ × ℝ) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) ((Transverse.chartRep Φ J f).map p)
        ((Transverse.chartRep Φ J f).map q)) p w =
      GLUB.flatDeriv Φ (p, f p) (w, fderiv ℝ f p w) := by
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hmd := Transverse.mdifferentiableAt_chart hc
    (Transverse.mk_mem_source hc hps (hf.norm_lt hps))
  have hz := mem_chart_source (Fin d → ℂ) (Φ (p, f p))
  have hfd : DifferentiableAt ℝ f p := (hf.contDiffOn.contDiffAt
    (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl))).differentiableAt (by simp)
  have hg := (mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hz).comp _ hmd)).hasFDerivAt
  have h : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (p, f p)) (Φ (q, f q))) p =
      (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (p, f p)) ∘ Φ) (p, f p)).comp
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ f p)) :=
    (HasFDerivAt.comp (g := extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (p, f p)) ∘ Φ) p hg
      ((hasFDerivAt_id p).prodMk hfd.hasFDerivAt)).fderiv
  show fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (p, f p)) (Φ (q, f q))) p w = _
  rw [h]
  show fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (p, f p)) ∘ Φ) (p, f p) (w, fderiv ℝ f p w) = _
  rw [GLUB.fderiv_extChartAt_comp hmd hz, mfderiv_extChartAt_self]
  rfl

end Chart

section Sign

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The sign of an orbit read on any linearised representative at one of its discs. -/
theorem exists_framing_of_hasDiskSign {O : Set C(closedBall (0 : ℂ) 1, X)} {ε : ℤ}
    (h : o.HasDiskSign J φ O ε) {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ O)
    {r : StripRep d X} (hr : r.IsSmoothlyOver φ)
    (hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p))
    (hlin : r.IsLinearization J) :
    ∃ (f : StripBorder d), f.m = 0 ∧ f.n = 1 ∧
      f.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
      (∃ v ∈ stripSections d, r.IsTranslationVelocity J v ∧
        CoherentOrientation.IsPositiveOn f v) ∧
      o.sign φ J r f = ε := by
  obtain ⟨hJ, hO, u₁, hu₁, r₁, b₁, hr₁, hmap₁, hlin₁, hm, hn, hb, ⟨v, hv, hvel, hpos⟩, rfl⟩ := h
  obtain ⟨u₀, hu₀, rfl⟩ := hO
  have hJc := hu₀.1
  obtain ⟨c, hc⟩ := exists_time_of_isTranslate_pair hu₁ hu
  have hmv : ∀ p ∈ HeegaardFloer.strip, r.map p = r₁.map (p.1, p.2 - c) := fun p hp => by
    rw [hmap p hp, hc p hp, hmap₁ _ (shift_mem_strip hp c)]
  refine ⟨b₁.transport (r₁.reframe r c) (r.reframe r₁ (-c)), hm, hn,
    isFraming_transport hr₁ hr hmv hJc hlin₁ hlin hb,
    ⟨r₁.reframe r c v, reframe_mem_stripSections hr₁ hr hmv hv, ⟨fun p hp => ?_, ?_⟩, fun i => ?_⟩,
    o.sign_reframe φ J r₁ (r, c) b₁ hJ hr₁.1 hr.1 hmv
      (fun ξ hξ => operator_reframe hr₁ hr hmv hJc hlin₁ hlin hξ) hb⟩
  · have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
    have hev : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) =ᶠ[𝓝 p]
        fun q => (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r₁.map q₀)) (q.1, q.2 - c) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
      show extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q) = _
      rw [hmv q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]
    rw [hev.fderiv_eq,
      fderiv_moved (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r₁.map q₀)) c p, hmv p hps,
      ← hvel.1 (p.1, p.2 - c) ⟨hp.1, mem_univ _⟩]
    exact DFunLike.congr_fun (hr.1.2.1 p hps).1 _
  · funext p
    by_cases hp : p ∈ HeegaardFloer.strip
    · rw [operator_reframe hr₁ hr hmv hJc hlin₁ hlin hv p hp, hvel.2]
      simp [StripRep.reframe]
    · simp [StripRep.operator, hp]
  · obtain ⟨m, n, ψ, Q, M⟩ := b₁
    show 0 < Q (r.reframe r₁ (-c) (r₁.reframe r c v)) i
    rw [reframe_reframe hr₁.1 hr.1 hv.1.1]
    exact hpos i

end Sign

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {Tα' Tβ' : Set Y}
  {F : FramedTori (d := d) Tα Tβ} {F' : FramedTori (d := d + 1) Tα' Tβ'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
    (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {P : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y} {θ : ℝ → ℝ} {S S' : ℝ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}
  {a' b' : ↥(Tα' ∩ Tβ')} {φ' : WhitneyClass Tα' Tβ' (a' : Y) b'}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {Φ' : (ℝ × ℝ) × (Fin (d + 1) → ℂ) → Y} {Ψ' : (ℝ × ℝ) × Y → Fin (d + 1) → ℂ}
  {V' : Set ((ℝ × ℝ) × (Fin (d + 1) → ℂ))} {W' : Set ((ℝ × ℝ) × Y)}
  {f : ℝ × ℝ → Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, X)} {w : C(closedBall (0 : ℂ) 1, Y)}

/-- **A disc with a crossing added has the sign of the disc**, the system of signs restricted. -/
theorem hasDiskSign_inl (hd : 0 < d) (hsys : IsSignSystem sgn)
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S)
    (hL' : IsStraightJoining Tα' Tβ' (fun _ => J') S') (hJm' : J' ∈ 𝒥')
    (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (ho : ∀ r g, o.sign φ J r g = orientationSign (restrictSigns sgn) F (a : X) b J r g)
    (ho' : ∀ r g, o'.sign φ' J' r g = orientationSign sgn F' (a' : Y) b' J' r g)
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα' Tβ' (P τ)) (hPc : ContinuousOn P (Icc 0 1))
    (hP1 : P 1 = Scaling.scaledPath (fun _ _ => 1) J')
    (hP0 : ∀ᶠ y in 𝓝ˢ (Tα' ∪ Tβ'), ∀ (s : ℝ) (v : Fin (d + 1) → ℂ), P 0 s y v = Complex.I • v)
    (hθ : ContDiff ℝ ∞ θ) (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 1)
    (hc : TR.IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R)
    (hc' : TR.IsDiscChart Tα' Tβ' (a' : Y) b' Φ' Ψ' V' W' ρ R) (hf : IsDecayingSection ρ f)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (huf : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, f q))
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin (d + 1) → ℂ) J' Tα' Tβ' (a' : Y) b' φ')
    (hwf : ∀ q ∈ HeegaardFloer.strip, stripForm w q = Φ' (q, (lastSplitting d).inl (f q)))
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ f p (1, 0) +
      GLUB.chartA Φ J (p, f p) (fderiv ℝ f p (0, 1)) + GLUB.chartB Φ J (p, f p) = 0)
    (hA : ∀ p ∈ HeegaardFloer.strip, ∀ v ∈ ball (0 : Fin (d + 1) → ℂ) ρ,
      GLUB.chartA Φ' J' (p, v) = blockMap (lastSplitting d)
        (GLUB.chartA Φ J (p, (lastSplitting d).fst v)) (Gauge.mulI 1))
    (hB : ∀ p ∈ HeegaardFloer.strip, ∀ v ∈ ball (0 : Fin (d + 1) → ℂ) ρ,
      GLUB.chartB Φ' J' (p, v) = (lastSplitting d).inl
        (GLUB.chartB Φ J (p, (lastSplitting d).fst v)) +
        (lastSplitting d).inr (diagI crossAngle ((lastSplitting d).snd v)))
    (hPA : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      GLUB.chartA Φ' (P τ) (p, (lastSplitting d).inl (f p)) = blockMap (lastSplitting d)
        (GLUB.chartA Φ (Scaling.scaledPath (fun _ _ => θ τ) J) (p, f p)) (Gauge.mulI 1))
    (htime : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ k l : Fin d → ℂ,
      GLUB.flatDeriv Φ (p, f p) (((0 : ℝ), (1 : ℝ)), k) = GLUB.fibreDeriv Φ (p, f p) l →
        GLUB.flatDeriv Φ' (p, (lastSplitting d).inl (f p))
          (((0 : ℝ), (1 : ℝ)), (lastSplitting d).inl k) =
          GLUB.fibreDeriv Φ' (p, (lastSplitting d).inl (f p)) ((lastSplitting d).inl l))
    (ha : F'.angle (a' : Y) = withCrossing (F.angle (a : X)))
    (hb : F'.angle (b' : Y) = withCrossing (F.angle (b : X)))
    (hedge0 : ∀ (t : ℝ) (k : Fin (d + 1) → ℂ) (z : Fin d → ℂ),
      GLUB.fibreDeriv Φ ((0, t), f (0, t)) ((lastSplitting d).fst k) = F.frameβ
        (Φ ((0, t), f (0, t))) z →
        GLUB.fibreDeriv Φ' ((0, t), (lastSplitting d).inl (f (0, t))) k =
          F'.frameβ (Φ' ((0, t), (lastSplitting d).inl (f (0, t))))
            ((lastSplitting d).inl z + (lastSplitting d).inr ((lastSplitting d).snd k)))
    (hedge1 : ∀ (t : ℝ) (k : Fin (d + 1) → ℂ) (z : Fin d → ℂ),
      GLUB.fibreDeriv Φ ((1, t), f (1, t)) ((lastSplitting d).fst k) = F.frameα
        (Φ ((1, t), f (1, t))) z →
        GLUB.fibreDeriv Φ' ((1, t), (lastSplitting d).inl (f (1, t))) k =
          F'.frameα (Φ' ((1, t), (lastSplitting d).inl (f (1, t))))
            ((lastSplitting d).inl z + (lastSplitting d).inr ((lastSplitting d).snd k)))
    (hleft : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : Fin (d + 1) → ℂ) (z : Fin d → ℂ),
      GLUB.fibreDeriv Φ ((s, -(R + 1)), 0) ((lastSplitting d).fst k) = F.frameβ (a : X) z →
        GLUB.fibreDeriv Φ' ((s, -(R + 1)), 0) k = F'.frameβ (a' : Y)
          ((lastSplitting d).inl z + (lastSplitting d).inr
            (TR.endRotation crossAngle s ((lastSplitting d).snd k))))
    (hright : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : Fin (d + 1) → ℂ) (z : Fin d → ℂ),
      GLUB.fibreDeriv Φ ((s, R + 1), 0) ((lastSplitting d).fst k) = F.frameβ (b : X) z →
        GLUB.fibreDeriv Φ' ((s, R + 1), 0) k = F'.frameβ (b' : Y)
          ((lastSplitting d).inl z + (lastSplitting d).inr
            (TR.endRotation crossAngle s ((lastSplitting d).snd k))))
    {O : Set C(closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) (huO : u ∈ O)
    {O' : Set C(closedBall (0 : ℂ) 1, Y)}
    (hO' : O' ∈ unparametrizedModuli 𝓘(ℝ, Fin (d + 1) → ℂ) J' Tα' Tβ' (a' : Y) b' φ')
    (hwO' : w ∈ O') :
    o'.HasDiskSign J' φ' O' ε := by
  set e := lastSplitting d with he
  set f' : ℝ × ℝ → Fin (d + 1) → ℂ := fun q => e.inl (f q) with hf'def
  have hf' : IsDecayingSection ρ f' := isDecayingSection_inl hf
  obtain ⟨hJc, huW, huφ, -⟩ := id hu
  obtain ⟨hJc', hwW, hwφ, -⟩ := id hw
  -- the representatives
  set r := Transverse.chartRep Φ J f with hrdef
  set r' := Transverse.chartRep Φ' J' f' with hr'def
  have hr : r.IsOver φ := huφ ▸ hL.isOver hc hf huW huf
  have hr' : r'.IsOver φ' := hwφ ▸ hL'.isOver hc' hf' hwW hwf
  have hlin : r.IsLinearization J := Transverse.isLinearization_chartRep hc hJc hf.contDiffOn
    (fun q hq => hf.norm_lt hq) heq
  have hzero : ∀ q ∈ HeegaardFloer.strip, e.fst (f' q) = f q ∧ f' q ∈ ball (0 : Fin (d+1) → ℂ) ρ :=
    fun q hq => ⟨e.fst_inl _, mem_ball_zero_iff.2 ((norm_inl_lastSplitting _).trans_lt
      (hf.norm_lt hq))⟩
  have hfd : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → ∀ k,
      fderiv ℝ f' p k = e.inl (fderiv ℝ f p k) := fun {p} hp k =>
    DFunLike.congr_fun (e.inl.hasFDerivAt.comp p ((hf.contDiffOn.contDiffAt
      (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
        (prod_mono Ioo_subset_Icc_self Subset.rfl))).differentiableAt
          (by simp)).hasFDerivAt).fderiv k
  have hlin' : r'.IsLinearization J' := Transverse.isLinearization_chartRep hc' hJc' hf'.contDiffOn
    (fun q hq => hf'.norm_lt hq) fun p hp => by
      have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
      obtain ⟨h0, hball⟩ := hzero p hps
      rw [hfd hp, hfd hp, hA p hps _ hball, hB p hps _ hball, h0, blockMap_inl,
        show e.snd (f' p) = 0 from e.snd_inl _, map_zero, map_zero, add_zero, ← map_add,
        ← map_add, heq p hp, map_zero]
  -- the potential is blockwise
  have hpot : ∀ p ∈ HeegaardFloer.strip,
      r'.potential p = blockMap e (r.potential p) (diagI crossAngle) := fun p hp => by
    obtain ⟨h0, hball⟩ := hzero p hp
    obtain ⟨hAc, hBc⟩ := contDiffOn_coefficients (K := fun _ => J) (hL.isStripCoeff hc)
    have hslice : ContDiffAt ℝ ∞ (fun v : Fin d → ℂ => GLUB.chartA Φ J (p, v)) (f p) ∧
        ContDiffAt ℝ ∞ (fun v : Fin d → ℂ => GLUB.chartB Φ J (p, v)) (f p) := by
      have hmem : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (f p) :=
        isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hf.norm_lt hp))
      exact ⟨(hAc.comp (f := fun v : Fin d → ℂ => (p, v))
          (contDiff_const.prodMk contDiff_id).contDiffOn fun v hv => ⟨hp, hv⟩).contDiffAt hmem,
        (hBc.comp (f := fun v : Fin d → ℂ => (p, v))
          (contDiff_const.prodMk contDiff_id).contDiffOn fun v hv => ⟨hp, hv⟩).contDiffAt hmem⟩
    have hdA := HasFDerivAt.comp (f := e.fst) (f' p)
      (h0.symm ▸ (hslice.1.differentiableAt (by simp)).hasFDerivAt) e.fst.hasFDerivAt
    have hdB := HasFDerivAt.comp (f := e.fst) (f' p)
      (h0.symm ▸ (hslice.2.differentiableAt (by simp)).hasFDerivAt) e.fst.hasFDerivAt
    have hA' : HasFDerivAt (fun v => GLUB.chartA Φ' J' (p, v)) _ (f' p) :=
      (((hasFDerivAt_const e.inl (f' p)).clm_comp
        (hdA.clm_comp (hasFDerivAt_const e.fst (f' p)))).add_const
          (e.inr.comp ((Gauge.mulI 1).comp e.snd))).congr_of_eventuallyEq
        (mem_of_superset (isOpen_ball.mem_nhds hball) fun v hv => hA p hp v hv)
    have hB' : HasFDerivAt (fun v => GLUB.chartB Φ' J' (p, v)) _ (f' p) :=
      ((e.inl.hasFDerivAt.comp (f' p) hdB).add
        ((e.inr.comp ((diagI crossAngle).comp e.snd)).hasFDerivAt)).congr_of_eventuallyEq
        (mem_of_superset (isOpen_ball.mem_nhds hball) fun v hv => hB p hp v hv)
    have hft : fderivWithin ℝ f' HeegaardFloer.strip p (0, 1) =
        e.inl (fderivWithin ℝ f HeegaardFloer.strip p (0, 1)) :=
      DFunLike.congr_fun ((e.inl.hasFDerivAt.comp_hasFDerivWithinAt p
        ((hf.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_strip p hp)) _
    show Transverse.chartPotential Φ' J' f' p =
      blockMap e (Transverse.chartPotential Φ J f p) _
    rw [Transverse.chartPotential, Transverse.chartPotential, hA'.fderiv, hB'.fderiv, hft]
    ext k : 1
    simp [blockMap, add_assoc, h0]
  have hlead : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, lead r' (P τ) p =
      blockMap e (lead r (Scaling.scaledPath (fun _ _ => θ τ) J) p) (Gauge.mulI 1) := hPA
  -- near the tori the first path is i
  obtain ⟨N, hN, hNT, hNI⟩ := mem_nhdsSet_iff_exists.1 hP0
  obtain ⟨T, hT⟩ := exists_late_mem hr' hN (hNT (Or.inl a'.2.1)) (hNT (Or.inl b'.2.1))
  have hlate : ∃ T : ℝ, ∀ p ∈ HeegaardFloer.strip, (p.1 = 0 ∨ p.1 = 1 ∨ T < |p.2|) →
      GLUB.flatPath (P 0) p.1 (r'.map p) = Gauge.mulI (d + 1) := by
    refine ⟨T, fun p hp hpe => ContinuousLinearMap.ext fun v => hNI ?_ p.1 v⟩
    rcases hpe with h0 | h1 | hlt
    · have h2 := (map_edge_mem hr' p.2).2
      rw [show ((0 : ℝ), p.2) = p from Prod.ext h0.symm rfl] at h2
      exact hNT (Or.inr h2)
    · have h2 := (map_edge_mem hr' p.2).1
      rw [show ((1 : ℝ), p.2) = p from Prod.ext h1.symm rfl] at h2
      exact hNT (Or.inl h2)
    · exact hT p hp hlt
  -- the sign on the small representative and its lift
  obtain ⟨g, hgm, hgn, hg, ⟨v, hv, hvel, hpos⟩, hsign⟩ :=
    exists_framing_of_hasDiskSign h huO (isSmoothlyOver_of_isOver hr)
      (fun p hp => by rw [Transverse.diskExtension_stripPoint, huf p hp]; rfl) hlin
  have hlead1 : ∀ p ∈ HeegaardFloer.strip,
      lead r' J' p = blockMap e (lead r J p) (Gauge.mulI 1) := fun p hp => by
    have h1 := hA p hp _ (hzero p hp).2
    rw [(hzero p hp).1] at h1
    exact h1
  have hg' : (liftBorder e g).IsFraming (r'.operator J') (stripSections (d + 1))
      (stripTargets (d + 1)) (stripForms (d + 1)) := by
    rw [operator_eq_fieldOperator r' J']
    exact isFraming_liftBorder e isGeneric_crossAngle hlead1 hpot
      (by rwa [← operator_eq_fieldOperator r J])
  have hv' : (fun p => e.inl (v p)) ∈ stripSections (d + 1) :=
    comp_mem_stripSections e.inl (fun _ hz => e.inl_mem_realVectors hz) hv
  have hvel' : r'.IsTranslationVelocity J' fun p => e.inl (v p) := by
    refine ⟨fun p hp => ?_, ?_⟩
    · have h1 := hvel.1 p hp
      rw [fderiv_map_chartRep hc hf hp] at h1
      rw [fderiv_map_chartRep hc' hf' hp, hfd hp, htime p hp _ (v p) h1.symm]
      rfl
    · rw [operator_eq_fieldOperator r' J',
        fieldOperator_comp e.inl (fun p hp z => by rw [hlead1 p hp, blockMap_inl])
          (fun p hp z => by rw [hpot p hp, blockMap_inl]) hv.1.2.1,
        ← operator_eq_fieldOperator r J, hvel.2]
      funext p
      simp
  refine ⟨hJm', hO', w, hwO', r', liftBorder e g, isSmoothlyOver_of_isOver hr',
    fun p hp => by rw [Transverse.diskExtension_stripPoint, hwf p hp]; rfl, hlin', hgm, hgn, hg',
    ⟨_, hv', hvel', fun i => ?_⟩, ?_⟩
  · show 0 < g.Q (projSection e fun p => e.inl (v p)) i
    rw [show (projSection e fun p => e.inl (v p)) = v from funext fun p => e.fst_inl _]
    exact hpos i
  rw [ho', ← hsign, ho]
  refine orientationSign_liftBorder hd hsys.isModelSign (hL.tamed 0) hF hr (hL'.tamed 0) hF' hr'
    hP hPc hP1 hθ hθm hθ0 hθ1 hlead hpot hlate ha hb (fun t L hLv z => ?_) (fun t L hLv z => ?_)
    (fun l l' hl hl' s hs L M hlM => ?_) (fun l l' hl hl' s hs L M hlM => ?_) hg
  · refine (hedge0 t (blockMap e L 1 z) (e.fst z) ?_).trans ?_
    · rw [fst_blockMap]
      exact hLv _
    · rw [snd_blockMap]
      exact congrArg (F'.frameβ _) (e.inl_add_inr z)
  · refine (hedge1 t (blockMap e L 1 z) (e.fst z) ?_).trans ?_
    · rw [fst_blockMap]
      exact hLv _
    · rw [snd_blockMap]
      exact congrArg (F'.frameα _) (e.inl_add_inr z)
  · have h1 := eq_fibreDeriv_of_endLimit hc hf
      (fun q hq hR => hc.zero_neg q hq (by simpa [lt_neg] using hR)) (fun q t hq hR ht =>
        hc.static_neg q t hq (by simpa [lt_neg] using hR) (by simpa [lt_neg] using ht)) hl hs
    have h2 := eq_fibreDeriv_of_endLimit hc' hf'
      (fun q hq hR => hc'.zero_neg q hq (by simpa [lt_neg] using hR))
      (fun q t hq hR ht =>
        hc'.static_neg q t hq (by simpa [lt_neg] using hR) (by simpa [lt_neg] using ht)) hl' hs
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1 h2
    refine ContinuousLinearMap.ext fun z => ?_
    show l' s (blockMap e L 1 z) = F'.frameβ (a' : Y) (blockMap e M _ z)
    rw [h2, hleft s hs (blockMap e L 1 z) (M (e.fst z))
      (by rw [fst_blockMap, ← h1]; exact DFunLike.congr_fun hlM (e.fst z))]
    simp [blockMap]
  · have h1 := eq_fibreDeriv_of_endLimit hc hf
      (fun q hq hR => hc.zero_pos q hq (by simpa using hR))
      (fun q t hq hR ht => hc.static_pos q t hq (by simpa using hR) (by simpa using ht)) hl hs
    have h2 := eq_fibreDeriv_of_endLimit hc' hf'
      (fun q hq hR => hc'.zero_pos q hq (by simpa using hR))
      (fun q t hq hR ht => hc'.static_pos q t hq (by simpa using hR) (by simpa using ht)) hl' hs
    simp only [Units.val_one, Int.cast_one, one_mul] at h1 h2
    refine ContinuousLinearMap.ext fun z => ?_
    show l' s (blockMap e L 1 z) = F'.frameβ (b' : Y) (blockMap e M _ z)
    rw [h2, hright s hs (blockMap e L 1 z) (M (e.fst z))
      (by rw [fst_blockMap, ← h1]; exact DFunLike.congr_fun hlM (e.fst z))]
    simp [blockMap]

end FarFloer.Signs

end
