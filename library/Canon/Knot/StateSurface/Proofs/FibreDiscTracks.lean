/-
Tracks at a disc of a drawing.
-/
import Canon.Knot.StateSurface.Proofs.FibreModel
import Canon.Knot.StateSurface.Proofs.FibreTrackPaths
import Canon.Knot.StateSurface.Proofs.Injective.Ends

/-!
# Tracks at a disc

A disc of a drawing is, about any two of its inner points, the middle of a chart with convex target
below the plane and off the rest of the surface.  So two tracks that start on one disc into regions
which reach only one of its two halves are joined by tracks below the plane.

## Main results

* `SkeinStructure.StateSurface.exists_track_near`
* `SkeinStructure.StateSurface.Drawing.exists_discChart`
* `SkeinStructure.StateSurface.Drawing.joinedIn_track_of_disc`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface

variable {M : Type*} [TopologicalSpace M] {F K U V : Set M}

/-- A track is joined to a first piece of it inside a given neighbourhood of its start. -/
theorem exists_track_near (β : Track F K U) {A O : Set M} (hA : ∀ t, t ≠ 0 → β.1 t ∈ A)
    (hO : O ∈ 𝓝 (β.1 0)) :
    ∃ β' : Track F K U, β'.1 0 = β.1 0 ∧ (∀ t, β'.1 t ∈ O) ∧ (∀ t, t ≠ 0 → β'.1 t ∈ A) ∧
      JoinedIn {b : Track F K U | b.1 1 ∈ A} β β' := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((β.1.continuous.tendsto 0) hO)
  let q : I := ⟨min (r / 2) 1, le_min (half_pos hr).le zero_le_one, min_le_right _ _⟩
  have hq : (0 : ℝ) < q := lt_min (half_pos hr) one_pos
  let g : C(I × I, I) := ⟨fun x => ⟨(x.2 : ℝ) * (1 - (x.1 : ℝ) * (1 - (q : ℝ))),
    mul_nonneg x.2.2.1 (by nlinarith [x.1.2.1, x.1.2.2, q.2.1, q.2.2]),
    mul_le_one₀ x.2.2.2 (by nlinarith [x.1.2.1, x.1.2.2, q.2.1, q.2.2])
      (by nlinarith [x.1.2.1, x.1.2.2, q.2.1, q.2.2])⟩, by fun_prop⟩
  have hg0 : ∀ s, g (s, 0) = 0 := fun s => Subtype.ext (zero_mul _)
  have hgne : ∀ s t, t ≠ 0 → g (s, t) ≠ 0 := fun s t ht h => mul_ne_zero
    (fun h' => ht (Subtype.ext h')) (by nlinarith [s.2.1, s.2.2, q.2.2, hq])
    (congrArg Subtype.val h)
  have hU : ∀ s, ∀ᶠ t in 𝓝[≠] (0 : I), β.1 (g (s, t)) ∈ U := fun s => by
    have hc : Continuous fun t => g (s, t) := by fun_prop
    have h : Tendsto (fun t => g (s, t)) (𝓝[≠] (0 : I)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hg0 s ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun t ht => hgne s t ht)
    exact h.eventually β.2.2.2
  let β' : Track F K U := ⟨⟨fun t => β.1 (g (1, t)), by fun_prop⟩,
    (congrArg β.1 (hg0 1)).symm ▸ β.2.1, fun t ht => β.2.2.1 _ (hgne 1 t ht), hU 1⟩
  refine ⟨β', congrArg β.1 (hg0 1), fun t => hball ?_, fun t ht => hA _ (hgne 1 t ht), ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg (g (1, t)).2.1]
    show (t : ℝ) * (1 - ((1 : I) : ℝ) * (1 - (q : ℝ))) < r
    rw [Icc.coe_one, one_mul, sub_sub_cancel]
    exact (mul_le_of_le_one_left q.2.1 t.2.2).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr))
  · refine joinedIn_track_of_strip ⟨fun x => β.1 (g x), by fun_prop⟩
      (fun s => (congrArg β.1 (hg0 s)).symm ▸ β.2.1) (fun s t ht => β.2.2.1 _ (hgne s t ht)) hU
      (fun s => hA _ (hgne s 1 one_ne_zero)) (fun t => ?_) fun t => rfl
    exact congrArg β.1 (Subtype.ext (by simp [g]))

section Chart

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : OpenPartialHomeomorph M (W × ℝ)} {ε : ℝ}

/-- If a track starts into a half of a chart, the half starts into the side of the track along
the whole trace of the surface. -/
theorem eventually_half_mem_of_track (hconv : Convex ℝ e.target)
    (hflat : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) (hK : ∀ q ∈ e.source, q ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hN : ∀ x ∈ F \ K, ∃ N ∈ 𝓝 x, N \ F ⊆ U ∪ V) (hε : ε ≠ 0) (β : Track F K U)
    (hβ : β.1 0 ∈ e.source) (hh : ∀ t, t ≠ 0 → β.1 t ∈ chartHalf e ε) {q : M}
    (hq : q ∈ e.source) (hqF : q ∈ F) : ∀ᶠ r in 𝓝 q, r ∈ chartHalf e ε → r ∈ U := by
  refine eventually_half_mem hconv hflat hK hU hV hUV hN hε hβ β.2.1.1 ?_ hq hqF
  obtain ⟨N, hN', hsub⟩ := hN _ β.2.1
  obtain ⟨O, H, hOo, hO0, hHc, hHsub, hOH⟩ := exists_preconnected_half hflat hβ hN' hsub (ε := ε)
  have hO : ∀ᶠ r in 𝓝 (β.1 0), r ∈ chartHalf e ε → r ∈ H := by
    filter_upwards [hOo.mem_nhds hO0] with r hr hrh using hOH ⟨hr, hrh⟩
  have : (𝓝[≠] (0 : I)).NeBot :=
    (nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩).mono (nhdsWithin_mono _ fun u hu => ne_of_gt hu)
  obtain ⟨t, ⟨htU, htH⟩, ht⟩ := ((β.2.2.2.and (nhdsWithin_le_nhds
    ((β.1.continuous.tendsto 0).eventually hO))).and eventually_mem_nhdsWithin).exists
  exact hO.mono fun r hr hrh => hHc.subset_left_of_subset_union hU hV hUV hHsub
    ⟨_, htH (hh t ht), htU⟩ (hr hrh)

end Chart

namespace Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- About two inner points of a disc there is a chart below the plane, off the link, in which the
surface is flat. -/
theorem exists_discChart (d : Drawing L F V) (j : Fin d.numDiscs)
    {p p' : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ range (d.disc j)) (hpz : p 2 < 0)
    (hp' : p' ∈ range (d.disc j)) (hpz' : p' 2 < 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ),
      p ∈ e.source ∧ p' ∈ e.source ∧ Convex ℝ e.target ∧
      (∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) ∧ (∀ q ∈ e.source, q 2 < 0) ∧
      ∀ q ∈ e.source, q ∉ L.carrier := by
  obtain ⟨G, hG, hGd⟩ := d.flat_disc j
  obtain ⟨z, rfl⟩ := hp
  obtain ⟨z', rfl⟩ := hp'
  have hlt : ∀ y : Metric.closedBall (0 : ℂ) 1, d.disc j y 2 < 0 → ‖(y : ℂ)‖ < 1 := fun y hy =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) fun h => hy.ne ((d.disc_height j y).2.2 h)
  obtain ⟨R, hR, hR1⟩ := exists_between (max_lt (hlt z hpz) (hlt z' hpz'))
  obtain ⟨hRz, hRz'⟩ := max_lt_iff.1 hR
  -- the points below the plane off the bands and the other discs
  let O : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | q 2 < 0 ∧ (∀ c, q ∉ d.band c) ∧ ∀ i, i ≠ j → q ∉ range (d.disc i)}
  have hO : IsOpen O := by
    refine (isOpen_lt (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) (g := fun _ => (0 : ℝ))
      (by fun_prop) continuous_const).inter (IsOpen.inter ?_ ?_)
    · exact isOpen_iff_eventually.2 fun _ hq => eventually_all.2 fun c =>
        (isClosed_band (d := d) (c := c)).isOpen_compl.mem_nhds (hq c)
    · refine isOpen_iff_eventually.2 fun _ hq => eventually_all.2 fun i => ?_
      by_cases hi : i = j
      · exact .of_forall fun _ h => absurd hi h
      filter_upwards [(isCompact_range (d.isEmbedding_disc i).continuous).isClosed.isOpen_compl
        |>.mem_nhds (hq i hi)] with r hr _ using hr
  let K : Set (ℂ × ℝ) := Metric.closedBall 0 R ×ˢ {0}
  have hKO : K ⊆ G ⁻¹' O := by
    rintro ⟨w, r⟩ ⟨hw, hr⟩
    obtain rfl : r = 0 := hr
    have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hR1
    let y : Metric.closedBall (0 : ℂ) 1 := ⟨w, mem_closedBall_zero_iff.2 hw1.le⟩
    rw [mem_preimage, show G (w, 0) = d.disc j y from hGd y]
    have hz0 : d.disc j y 2 < 0 :=
      lt_of_le_of_ne (d.disc_height j y).1 fun h => hw1.ne ((d.disc_height j y).2.1 h)
    exact ⟨hz0, fun c => d.notMem_band_of_mem_disc ⟨y, rfl⟩ hz0,
      fun i hi h => disjoint_left.1 (d.disjoint_disc hi) h ⟨y, rfl⟩⟩
  obtain ⟨δ, hδ, hthick⟩ := ((isCompact_closedBall _ _).prod isCompact_singleton)
    |>.exists_thickening_subset_open (hO.preimage hG.continuous) hKO
  let W : Set (ℂ × ℝ) := Metric.ball 0 R ×ˢ Metric.ball 0 δ
  have hW : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hWO : ∀ w ∈ W, G w ∈ O := fun w ⟨hw1, hw2⟩ => hthick (Metric.mem_thickening_iff.2
    ⟨(w.1, 0), ⟨Metric.ball_subset_closedBall hw1, rfl⟩, by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ hw2⟩)
  let e := ((hG.toOpenPartialHomeomorph G).restrOpen W hW).symm
  have htgt : e.target = W := by simp [e]
  have hsrc : ∀ q ∈ e.source, ∃ w ∈ W, G w = q ∧ e q = w := fun q hq => by
    have h := e.map_source hq
    rw [htgt] at h
    exact ⟨e q, h, by simpa [e] using e.left_inv hq, rfl⟩
  have hmem : ∀ y : Metric.closedBall (0 : ℂ) 1, ‖(y : ℂ)‖ < R → d.disc j y ∈ e.source := by
    intro y hy
    have h : ((y : ℂ), (0 : ℝ)) ∈ e.target :=
      htgt ▸ ⟨mem_ball_zero_iff.2 hy, Metric.mem_ball_self hδ⟩
    simpa [e, hGd] using e.map_target h
  refine ⟨e, hmem z hRz, hmem z' hRz', htgt ▸ (convex_ball _ _).prod (convex_ball _ _),
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> obtain ⟨w, hw, rfl, hew⟩ := hsrc q hq
  · rw [hew]
    obtain ⟨hz0, hb, hd⟩ := hWO w hw
    constructor
    · intro hF
      rw [d.surface_eq] at hF
      rcases hF with h | h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        obtain rfl : i = j := by_contra fun hij => hd i hij hi
        obtain ⟨y, hy⟩ := hi
        rw [← hGd y] at hy
        rw [← hG.injective hy]
      · obtain ⟨c, hc⟩ := mem_iUnion.1 h
        exact absurd hc (hb c)
    · intro h0
      have h1 : ‖w.1‖ ≤ 1 := (mem_ball_zero_iff.1 hw.1).le.trans hR1.le
      refine d.surface_eq.symm.subset (.inl (mem_iUnion.2
        ⟨j, ⟨w.1, mem_closedBall_zero_iff.2 h1⟩, ?_⟩))
      rw [← hGd, ← h0]
  · exact (hWO w hw).1
  · intro hL
    obtain ⟨c, hc⟩ := d.exists_mem_band_of_mem_carrier hL (hWO w hw).1
    exact (hWO w hw).2.1 c hc

/-- Two tracks that start on one disc below the plane into a region are joined below the plane, if
another region apart from it reaches the start of the first. -/
theorem joinedIn_track_of_disc (d : Drawing L F V) {U U' : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hU' : IsOpen U') (hUU : Disjoint U U')
    (hN : ∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ U ∪ U')
    {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ q ∈ A, q ∈ {p | p 2 < 0} \ F ∧ connectedComponentIn ({p | p 2 < 0} \ F) q ⊆ A)
    (hB : B ⊆ Fᶜ) (hAB : Disjoint A B) {j : Fin d.numDiscs} (β β' : Track F L.carrier U)
    (h0 : β.1 0 ∈ range (d.disc j)) (hz : β.1 0 2 < 0)
    (h0' : β'.1 0 ∈ range (d.disc j)) (hz' : β'.1 0 2 < 0)
    (hβA : ∀ t, t ≠ 0 → β.1 t ∈ A) (hβA' : ∀ t, t ≠ 0 → β'.1 t ∈ A)
    (hBcl : β.1 0 ∈ closure B) :
    JoinedIn {b : Track F L.carrier U | b.1 1 2 < 0} β β' := by
  obtain ⟨e, he, he', hconv, hflat, hlow, hK⟩ := d.exists_discChart j h0 hz h0' hz'
  obtain ⟨b, hb0, hbs, hbA, hb⟩ := exists_track_near β hβA (e.open_source.mem_nhds he)
  obtain ⟨b', hb0', hbs', hbA', hb'⟩ := exists_track_near β' hβA' (e.open_source.mem_nhds he')
  have hoff : ∀ ε, chartHalf e ε ⊆ {p | p 2 < 0} \ F := fun ε q hq =>
    ⟨hlow q hq.1, fun hF => absurd hq.2 (by simp [(hflat q hq.1).1 hF])⟩
  have hin : ∀ ε q, q ∈ chartHalf e ε → q ∈ A → chartHalf e ε ⊆ A := fun ε q hq hqA =>
    ((isPreconnected_chartHalf hconv ε).subset_connectedComponentIn hq (hoff ε)).trans (hA q hqA).2
  have hcase : ∀ q ∈ e.source, q ∉ F → q ∈ chartHalf e 1 ∨ q ∈ chartHalf e (-1) := fun q hq hF => by
    rcases lt_or_gt_of_ne (fun h => hF ((hflat q hq).2 h)) with h | h
    · exact .inr ⟨hq, by linarith⟩
    · exact .inl ⟨hq, by linarith⟩
  obtain ⟨qB, hqBs, hqB⟩ := mem_closure_iff.1 hBcl _ e.open_source he
  -- only one half of the chart is in the region
  obtain ⟨ε, hε, honly⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ q ∈ e.source, q ∈ A → q ∈ chartHalf e ε := by
    rcases hcase qB hqBs (hB hqB) with h | h
    · exact ⟨-1, by norm_num, fun q hq hqA => (hcase q hq (hA q hqA).1.2).resolve_left
        fun h' => disjoint_left.1 hAB (hin _ q h' hqA h) hqB⟩
    · exact ⟨1, one_ne_zero, fun q hq hqA => (hcase q hq (hA q hqA).1.2).resolve_right
        fun h' => disjoint_left.1 hAB (hin _ q h' hqA h) hqB⟩
  have hhalf : ∀ {β : Track F L.carrier U}, (∀ t, β.1 t ∈ e.source) →
      (∀ t, t ≠ 0 → β.1 t ∈ A) → ∀ t, t ≠ 0 → β.1 t ∈ chartHalf e ε := fun hs hA' t ht =>
    honly _ (hs t) (hA' t ht)
  have hstart : b.1 0 ∈ e.source := hbs 0
  have hmid := joinedIn_track_of_chart hconv hflat hK
    (fun q hq hqF => eventually_half_mem_of_track hconv hflat hK hU hU' hUU hN hε b hstart
      (hhalf hbs hbA) hq hqF) b b' hstart (hbs' 0) (hhalf hbs hbA) (hhalf hbs' hbA')
  exact (hb.mono fun _ h => (hA _ h).1.1).trans ((hmid.mono fun _ h => (hoff ε h).1).trans
    (hb'.mono fun _ h => (hA _ h).1.1).symm)

end Drawing

end SkeinStructure.StateSurface
