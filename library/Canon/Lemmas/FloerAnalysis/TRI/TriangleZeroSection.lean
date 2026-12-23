/-
The homotopy from a triangle to the zero section of its chart family.
-/
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Maslov
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.PolygonClass
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# The zero section of a chart family along a triangle

All values of a chart family along a triangle are taken over one compact set, so where the zero
section is a given vertex small vectors go near this vertex and points near it have small vectors.
Hence multiplying the section of a triangle by `s ∈ [0, 1]` is a homotopy through Whitney
triangles, and the zero section is a triangle of the same class.

## Main results

* `FloerAnalysis.IsTriangleChart.eventually_forall_chart_mem`,
  `FloerAnalysis.IsTriangleChart.eventually_forall_inverse_lt`: the uniform continuity at a value
  of the zero section.
* `FloerAnalysis.eventually_deep`: near the vertices the strip coordinates are deep in the ends.
* `FloerAnalysis.IsTriangleChart.exists_zero_triangle`: the triangle of the zero section.
-/

open Set Metric Filter
open HeegaardFloer hiding stripPoint
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open IndexBridge (stripPoint eventually_top eventually_bot)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

/-- A point of the disc other than the vertices has its strip coordinates in the punctured strip,
and there the map of the strip is the map of the disc. -/
theorem stripPoint_mem_triangleStrip {z : ℂ} (hz : z ∈ puncturedTriangle) :
    stripPoint z ∈ triangleStrip ∧
      ∀ u : C(closedBall (0 : ℂ) 1, X), stripForm u (stripPoint z) = diskExtension u z := by
  simp only [puncturedTriangle, Set.mem_sdiff, mem_closedBall_zero_iff, mem_insert_iff,
    mem_singleton_iff, not_or] at hz
  obtain ⟨hb, hn, hm, hp⟩ := hz
  have e := stripMap_stripInv_of_ne hb hn hp
  refine ⟨⟨⟨re_stripInv_mem hb hn hp, trivial⟩, fun h => hm ?_⟩, fun u => ?_⟩
  · simp only [stripPoint, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
    rw [← e, show stripInv z = 0 from Complex.ext h.1 h.2, stripMap_zero_eq]
  · rw [stripForm, stripPoint, Complex.re_add_im, e]

/-- Near the three vertices of the disc the strip coordinates are deep in the three ends. -/
theorem eventually_deep (T : ℝ) :
    (∀ᶠ z in 𝓝[puncturedTriangle] Complex.I,
        stripPoint z ∈ triangleStrip ∧ T ≤ (stripPoint z).2) ∧
      (∀ᶠ z in 𝓝[puncturedTriangle] (-Complex.I),
        stripPoint z ∈ triangleStrip ∧ (stripPoint z).2 ≤ -T) ∧
      ∀ᶠ z in 𝓝[puncturedTriangle] (-1 : ℂ),
        stripPoint z ∈ triangleStrip ∧ (cornerCoord (stripPoint z)).2 ≤ -T := by
  have hsub : puncturedTriangle ⊆ closedBall (0 : ℂ) 1 := sdiff_subset
  have hmem : ∀ z ∈ puncturedTriangle, stripPoint z ∈ triangleStrip := fun z hz =>
    (stripPoint_mem_triangleStrip (X := ℂ) hz).1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [nhdsWithin_mono _ hsub (eventually_top T), self_mem_nhdsWithin] with z hz hzp
    exact ⟨hmem z hzp, (hz.resolve_left fun e => hzp.2 (by simp [e])).2⟩
  · filter_upwards [nhdsWithin_mono _ hsub (eventually_bot (-T)), self_mem_nhdsWithin] with z hz hzp
    exact ⟨hmem z hzp, (hz.resolve_left fun e => hzp.2 (by simp [e])).2⟩
  · obtain ⟨δ, hδ, hdeep⟩ := exists_corner_deep T
    have hsub' : puncturedTriangle ⊆ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} := fun z hz =>
      ⟨hz.1, fun h' => hz.2 (by rcases h' with h' | h' <;> simp [h'])⟩
    have hc : ContinuousWithinAt stripPoint puncturedTriangle (-1) :=
      (Complex.continuous_re.prodMk Complex.continuous_im).continuousAt.comp_continuousWithinAt
        ((continuousOn_stripInv (-1) ⟨by simp, by simp [Complex.ext_iff]⟩).mono hsub')
    have h0 : stripPoint (-1) = 0 := by
      simp only [stripPoint, show stripInv (-1) = 0 by
        rw [← stripMap_zero_eq, stripInv_stripMap (by simp)]]
      rfl
    rw [ContinuousWithinAt, h0] at hc
    filter_upwards [hc (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with z hz hzp
    exact ⟨hmem z hzp, (hdeep _ (hmem z hzp) (mem_ball_zero_iff.1 hz)).le⟩

namespace IsTriangleChart

/-- Near the three vertices of the disc the zero section is the vertex. -/
theorem eventually_zero_vertex (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) :
    (∀ᶠ z in 𝓝[puncturedTriangle] Complex.I, Φ (stripPoint z, 0) = v) ∧
      (∀ᶠ z in 𝓝[puncturedTriangle] (-Complex.I), Φ (stripPoint z, 0) = x) ∧
      ∀ᶠ z in 𝓝[puncturedTriangle] (-1 : ℂ), Φ (stripPoint z, 0) = y := by
  obtain ⟨hv, hx, hy⟩ := eventually_deep (R + 1)
  exact ⟨hv.mono fun z hz => h.zero_pos _ (h.zero_mem hz.1) (by linarith [hz.2]),
    hx.mono fun z hz => h.zero_neg _ (h.zero_mem hz.1) (by linarith [hz.2]),
    hy.mono fun z hz => h.zero_corner _ hz.1 (by linarith [hz.2])⟩

variable [T2Space X]

/-- Over all points at which the zero section has one value, small vectors go near this value. -/
theorem eventually_forall_chart_mem (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {z : X}
    {O : Set X} (hO : O ∈ 𝓝 z) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ p ∈ triangleStrip, Φ (p, 0) = z → Φ (p, w) ∈ O := by
  obtain ⟨K, hK, hKs, hrep⟩ := h.exists_representatives
  have hcz : ContinuousOn (fun p : ℝ × ℝ => Φ (p, 0)) K :=
    h.contMDiffOn.continuousOn.comp (Continuous.prodMk_left (0 : Fin d → ℂ)).continuousOn
      fun p hp => h.zero_mem (hKs hp)
  have hK' : IsCompact (K ∩ (fun p : ℝ × ℝ => Φ (p, 0)) ⁻¹' {z}) :=
    hK.of_isClosed_subset (hcz.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  have hev := hK'.eventually_forall_of_forall_eventually (x₀ := (0 : Fin d → ℂ))
    (P := fun w p => (p, w) ∈ V ∧ Φ (p, w) ∈ O) fun p hp => by
      have hV : (p, (0 : Fin d → ℂ)) ∈ V := h.zero_mem (hKs hp.1)
      have hsw : Tendsto (fun q : (Fin d → ℂ) × (ℝ × ℝ) => (q.2, q.1)) (𝓝 (0, p)) (𝓝 (p, 0)) :=
        continuous_swap.tendsto _
      refine (hsw.eventually (h.isOpen_source.mem_nhds hV)).and ?_
      exact hsw.eventually ((h.contMDiffOn.continuousOn.continuousAt
        (h.isOpen_source.mem_nhds hV)).preimage_mem_nhds (by rwa [show Φ (p, 0) = z from hp.2]))
  filter_upwards [hev] with w hw p hp hpz
  obtain ⟨p', hp', hΦ, -⟩ := hrep p hp
  have h' := hw p' ⟨hp', (hΦ 0 (h.zero_mem (hKs hp'))).symm.trans hpz⟩
  rw [hΦ w h'.1]
  exact h'.2

/-- Over all points at which the zero section has one value, points near this value have small
vectors. -/
theorem eventually_forall_inverse_lt (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {z : X}
    {m : ℝ} (hm : 0 < m) :
    ∀ᶠ z' in 𝓝 z, ∀ p ∈ triangleStrip, Φ (p, 0) = z → (p, z') ∈ W ∧ ‖Ψ (p, z')‖ < m := by
  obtain ⟨K, hK, hKs, hrep⟩ := h.exists_representatives
  have hcz : ContinuousOn (fun p : ℝ × ℝ => Φ (p, 0)) K :=
    h.contMDiffOn.continuousOn.comp (Continuous.prodMk_left (0 : Fin d → ℂ)).continuousOn
      fun p hp => h.zero_mem (hKs hp)
  have hK' : IsCompact (K ∩ (fun p : ℝ × ℝ => Φ (p, 0)) ⁻¹' {z}) :=
    hK.of_isClosed_subset (hcz.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  have hev := hK'.eventually_forall_of_forall_eventually (x₀ := z)
    (P := fun z' p => (p, z') ∈ W ∧ ‖Ψ (p, z')‖ < m) fun p hp => by
      obtain ⟨hW, h0⟩ := h.left_inv _ (h.zero_mem (hKs hp.1))
      rw [show Φ (p, 0) = z from hp.2] at hW h0
      have hsw : Tendsto (fun q : X × (ℝ × ℝ) => (q.2, q.1)) (𝓝 (z, p)) (𝓝 (p, z)) :=
        continuous_swap.tendsto _
      refine (hsw.eventually (h.isOpen_target.mem_nhds hW)).and ?_
      exact hsw.eventually ((h.contMDiffOn_inverse.continuousOn.continuousAt
        (h.isOpen_target.mem_nhds hW)).norm.preimage_mem_nhds
          (Iio_mem_nhds (by rwa [show Ψ (p, z) = 0 from h0, norm_zero])))
  filter_upwards [hev] with z' hz p hp hpz
  obtain ⟨p', hp', hΦ, hΨ⟩ := hrep p hp
  have h' := hz p' ⟨hp', (hΦ 0 (h.zero_mem (hKs hp'))).symm.trans hpz⟩
  obtain ⟨hW, he⟩ := hΨ z' h'.1
  exact ⟨hW, by rw [he]; exact h'.2⟩

/-- **The zero section is a triangle of the class of every section.** -/
theorem exists_zero_triangle (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : IsTriangleSection Φ ρ ξ u) :
    ∃ u₀ : C(closedBall (0 : ℂ) 1, X), IsWhitneyTriangle Tα Tβ Tγ x y v u₀ ∧
      (∀ p ∈ triangleStrip, stripForm u₀ p = Φ (p, 0)) ∧
      ContinuousMap.HomotopicWith u₀ u (IsWhitneyTriangle Tα Tβ Tγ x y v) := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℂ → Fin d → ℂ, ∀ z, g z = Ψ (stripPoint z, diskExtension u z) :=
    ⟨_, fun _ => rfl⟩
  have hP : IsOpen {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ puncturedTriangle} := by
    have : {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ puncturedTriangle} =
        (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ⁻¹' ({-Complex.I, -1, Complex.I} : Set ℂ)ᶜ :=
      ext fun z => ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
    rw [this]
    exact (Set.toFinite _).isClosed.isOpen_compl.preimage continuous_subtype_val
  have hval : ∀ z ∈ puncturedTriangle, stripPoint z ∈ triangleStrip ∧
      g z = ξ (stripPoint z) ∧ ‖g z‖ < ρ ∧ (stripPoint z, diskExtension u z) ∈ W ∧
      Φ (stripPoint z, g z) = diskExtension u z := fun z hz => by
    obtain ⟨hp, hf⟩ := stripPoint_mem_triangleStrip (X := X) hz
    obtain ⟨hW, he⟩ := h.inverse_stripForm hξ hp
    rw [hf u] at hW he
    obtain ⟨r, hr, hle⟩ := hξ.1
    have hg : g z = ξ (stripPoint z) := (hgd z).trans he
    exact ⟨hp, hg, hg ▸ (hle _ hp).trans_lt hr, hW, by rw [hg, ← hξ.2 _ hp, hf u]⟩
  have hball : ∀ z ∈ puncturedTriangle, ∀ s ∈ Icc (0 : ℝ) 1, ‖s • g z‖ ≤ ‖g z‖ ∧
      (stripPoint z, s • g z) ∈ V := fun z hz s hs => by
    have hle : ‖s • g z‖ ≤ ‖g z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    exact ⟨hle, h.subset_source (mk_mem_prod (hval z hz).1
      (mem_ball_zero_iff.2 (hle.trans_lt (hval z hz).2.2.1)))⟩
  have hgc : ContinuousOn g puncturedTriangle := by
    have hsp : ContinuousOn stripPoint puncturedTriangle :=
      (Complex.continuous_re.prodMk Complex.continuous_im).comp_continuousOn
        (continuousOn_stripInv.mono fun z hz =>
          ⟨hz.1, fun h' => hz.2 (by rcases h' with h' | h' <;> simp [h'])⟩)
    refine ContinuousOn.congr ?_ fun z _ => hgd z
    exact h.contMDiffOn_inverse.continuousOn.comp (hsp.prodMk
      ((MultiplicityUnique.continuousOn_diskExtension u).mono fun z hz => hz.1))
      fun z hz => (hval z hz).2.2.2.1
  obtain ⟨F, hFd⟩ : ∃ F : unitInterval × closedBall (0 : ℂ) 1 → X, ∀ q,
      F q = if (q.2 : ℂ) ∈ puncturedTriangle then Φ (stripPoint q.2, (q.1 : ℝ) • g q.2)
        else u q.2 := ⟨_, fun _ => rfl⟩
  have hin : ∀ q : unitInterval × closedBall (0 : ℂ) 1, (q.2 : ℂ) ∈ puncturedTriangle →
      F q = Φ (stripPoint q.2, (q.1 : ℝ) • g q.2) := fun q hq => (hFd q).trans (if_pos hq)
  have hout : ∀ q : unitInterval × closedBall (0 : ℂ) 1, (q.2 : ℂ) ∉ puncturedTriangle →
      F q = u q.2 := fun q hq => (hFd q).trans (if_neg hq)
  -- at a vertex
  have hvertex : ∀ (q₀ : unitInterval × closedBall (0 : ℂ) 1) {w : X},
      (q₀.2 : ℂ) ∉ puncturedTriangle → u q₀.2 = w →
      (∀ᶠ z in 𝓝[puncturedTriangle] (q₀.2 : ℂ), Φ (stripPoint z, 0) = w) →
      ContinuousAt F q₀ := fun q₀ w hq₀ hw hev => by
    intro O hO
    rw [hout q₀ hq₀, hw] at hO
    obtain ⟨m, hm, hmO⟩ := Metric.eventually_nhds_iff.1 (h.eventually_forall_chart_mem hO)
    have hu' : Tendsto (fun q : unitInterval × closedBall (0 : ℂ) 1 => u q.2) (𝓝 q₀) (𝓝 w) :=
      hw ▸ (u.continuous.comp continuous_snd).tendsto q₀
    have hev' := ((continuous_subtype_val.comp continuous_snd).tendsto q₀).eventually
      (eventually_nhdsWithin_iff.1 hev)
    rw [mem_map]
    filter_upwards [hev', hu' hO, hu'.eventually (h.eventually_forall_inverse_lt hm)]
      with q hq hqO hqm
    by_cases hp : (q.2 : ℂ) ∈ puncturedTriangle
    · have hp' := (hval _ hp).1
      have hu2 : diskExtension u (q.2 : ℂ) = u q.2 := by rw [diskExtension, dif_pos q.2.2]
      rw [mem_preimage, hin q hp]
      refine hmO ?_ _ hp' (hq hp)
      rw [dist_zero_right]
      refine (hball _ hp _ q.1.2).1.trans_lt ?_
      rw [hgd, hu2]
      exact (hqm _ hp' (hq hp)).2
    · rw [mem_preimage, hout q hp]
      exact hqO
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun q₀ => by
    by_cases hq₀ : (q₀.2 : ℂ) ∈ puncturedTriangle
    · have ho : IsOpen {q : unitInterval × closedBall (0 : ℂ) 1 |
          (q.2 : ℂ) ∈ puncturedTriangle} := hP.preimage continuous_snd
      refine ContinuousOn.continuousAt (ContinuousOn.congr ?_ fun q hq => hin q hq)
        (ho.mem_nhds hq₀)
      have hc2 : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => (q.2 : ℂ) :=
        continuous_subtype_val.comp continuous_snd
      have hsp : ContinuousOn stripPoint puncturedTriangle :=
        (Complex.continuous_re.prodMk Complex.continuous_im).comp_continuousOn
          (continuousOn_stripInv.mono fun z hz =>
            ⟨hz.1, fun h' => hz.2 (by rcases h' with h' | h' <;> simp [h'])⟩)
      exact h.contMDiffOn.continuousOn.comp ((hsp.comp hc2.continuousOn fun q hq => hq).prodMk
        (((continuous_subtype_val.comp continuous_fst).continuousOn).smul
          (hgc.comp hc2.continuousOn fun q hq => hq))) fun q hq => (hball _ hq _ q.1.2).2
    · have hv' : (q₀.2 : ℂ) = -Complex.I ∨ (q₀.2 : ℂ) = -1 ∨ (q₀.2 : ℂ) = Complex.I := by
        simpa [puncturedTriangle, q₀.2.2, or_iff_not_imp_left] using hq₀
      obtain ⟨e1, e2, e3⟩ := h.eventually_zero_vertex
      rcases hv' with e | e | e
      · exact hvertex q₀ hq₀ (hu.1 _ e) (e ▸ e2)
      · exact hvertex q₀ hq₀ (hu.2.1 _ e) (e ▸ e3)
      · exact hvertex q₀ hq₀ (hu.2.2.1 _ e) (e ▸ e1)
  -- the edges
  have hedge : ∀ s : unitInterval,
      IsWhitneyTriangle Tα Tβ Tγ x y v
        ⟨fun z => F (s, z), hFc.comp (Continuous.prodMk_right s)⟩ := by
    intro s
    have hnot : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
        F (s, z) = u z := fun z hz => hout (s, z) fun h' => h'.2 hz
    have hkey : ∀ (z : closedBall (0 : ℂ) 1) (T : Set X), u z ∈ T →
        ((z : ℂ) ∈ puncturedTriangle → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
          Φ (stripPoint z, w) ∈ T ↔ w ∈ realVectors d) → F (s, z) ∈ T := by
      intro z T huz hiff
      by_cases hp : (z : ℂ) ∈ puncturedTriangle
      · obtain ⟨-, -, hlt, -, he⟩ := hval _ hp
        have hg : g z ∈ realVectors d := (hiff hp _ (mem_ball_zero_iff.2 hlt)).1 (by
          rw [he, diskExtension, dif_pos z.2]; exact huz)
        rw [hin (s, z) hp]
        refine (hiff hp _ (mem_ball_zero_iff.2 ((hball _ hp _ s.2).1.trans_lt hlt))).2 fun k => ?_
        simp [hg k]
      · rw [hout (s, z) hp]
        exact huz
    refine ⟨fun z hz => (hnot z (by simp [hz])).trans (hu.1 z hz),
      fun z hz => (hnot z (by simp [hz])).trans (hu.2.1 z hz),
      fun z hz => (hnot z (by simp [hz])).trans (hu.2.2.1 z hz),
      fun z hn hre => hkey z _ (hu.2.2.2.1 z hn hre) fun hp w hw => ?_,
      fun z hn hre him => hkey z _ (hu.2.2.2.2.1 z hn hre him) fun hp w hw => ?_,
      fun z hn hre him => hkey z _ (hu.2.2.2.2.2 z hn hre him) fun hp w hw => ?_⟩
    all_goals
      simp only [puncturedTriangle, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hp
      have hre0 : (z : ℂ).re ≠ 0 := fun h0 => by
        rcases eq_neg_I_or_eq_I hn h0 with ⟨e, -⟩ | ⟨e, -⟩
        exacts [hp.2.1 e, hp.2.2.2 e]
    · have e : stripPoint (z : ℂ) = (1, (stripInv z).im) :=
        Prod.ext (re_stripInv_eq_one hn (lt_of_le_of_ne hre hre0.symm)) rfl
      rw [e]
      exact h.edge_one _ w hw
    all_goals
      have him0 : (z : ℂ).im ≠ 0 := fun h0 => hp.2.2.1 (eq_neg_one_of_im_eq_zero hn h0 hre)
      have e : stripPoint (z : ℂ) = (0, (stripInv z).im) :=
        Prod.ext (re_stripInv_eq_zero hn (lt_of_le_of_ne hre hre0)) rfl
      have hm := re_stripInv_mem hn.le hp.2.1 hp.2.2.2
      have hback := stripMap_stripInv_of_ne hn.le hp.2.1 hp.2.2.2
      rw [e]
    · refine h.edge_lower _ ?_ w hw
      rw [← im_stripMap_neg_iff hm, hback]
      exact lt_of_le_of_ne him him0
    · refine h.edge_upper _ ?_ w hw
      rw [← im_stripMap_pos_iff hm, hback]
      exact lt_of_le_of_ne him him0.symm
  refine ⟨⟨fun z => F (0, z), hFc.comp (Continuous.prodMk_right 0)⟩, hedge 0, fun p hp => ?_, ?_⟩
  · have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.1.1
    have hz : stripMap (p.1 + p.2 * Complex.I) ∈ puncturedTriangle := trianglePoint_mem hp
    have hsp : stripPoint (stripMap (p.1 + p.2 * Complex.I)) = p := by
      simp [stripPoint, stripInv_stripMap hre]
    rw [stripForm, diskExtension, dif_pos hz.1]
    refine (hin (0, ⟨_, hz.1⟩) hz).trans ?_
    simp [hsp]
  · refine ⟨⟨⟨⟨F, hFc⟩, fun z => rfl, fun z => ?_⟩, hedge⟩⟩
    show F (1, z) = u z
    by_cases hp : (z : ℂ) ∈ puncturedTriangle
    · rw [hin (1, z) hp]
      simp only [Icc.coe_one, one_smul]
      rw [(hval _ hp).2.2.2.2, diskExtension, dif_pos z.2]
    · exact hout (1, z) hp

end IsTriangleChart

end FloerAnalysis
