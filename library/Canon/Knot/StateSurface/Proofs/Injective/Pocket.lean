import Canon.Knot.StateSurface.Proofs.Injective.Ends
import Canon.Knot.StateSurface.Proofs.Injective.Labels

/-!
# The discs are out of the pockets near the ends of the bands

Beyond the end of a corner segment a state circle runs outside the box, and there a disc is in
no pocket. As the disc does not reach the second axis along the segment, it is in no pocket near
any of its points.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_carrier_beyond`
* `SkeinStructure.StateSurface.Drawing.eventually_not_isBeside_rim`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V}

/-- The end coordinate is a nonzero point of `[-1, 1]`. -/
theorem endCoord_mem (σ : Bool) : endCoord σ ∈ Icc (-1 : ℝ) 1 ∧ endCoord σ ≠ 0 := by
  cases σ <;> norm_num [endCoord]

/-- An end of a band is in the plane. -/
theorem bandPoint_end (d : Drawing L F V) (c : Fin C.numCrossings) (σ : Bool) (u : ℝ) :
    d.bandPoint c (endCoord σ, u) =
      planeHeightHomeomorph (d.box c (bandBase (endCoord σ) u), 0) := by
  cases σ <;> simp [bandPoint, endCoord, d.hi_end, d.lo_end]

/-- The column over a box is closed. -/
theorem isClosed_overBox (d : Drawing L F V) (c : Fin C.numCrossings) :
    IsClosed (groundPoint ⁻¹' (d.box c '' square)) :=
  ((isCompact_Icc.prod isCompact_Icc).image (d.continuous_box c)).isClosed.preimage
    Canon.continuous_groundPoint

/-- Beyond each end of a box the link goes on outside the boxes. -/
theorem exists_carrier_beyond (d : Drawing L F V) (c : Fin C.numCrossings) (σ : Bool)
    {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ∈ 𝓝 (d.bandPoint c (endCoord σ, 0))) :
    ∃ p ∈ N, p ∈ L.carrier ∧ ∀ c', groundPoint p ∉ d.box c' '' square := by
  obtain ⟨hσ, hσ0⟩ := endCoord_mem σ
  set P := d.bandPoint c (endCoord σ, 0)
  have hu0 : ((endCoord σ, 0) : ℝ × ℝ) ∈ square := ⟨hσ, by norm_num⟩
  have hP : groundPoint P = d.box c (endCoord σ, 0) := by
    simp [P, groundPoint_bandPoint, bandBase]
  obtain ⟨i, t₀, hit⟩ : ∃ i t, L.toPeriodOne.curve i t = P := by
    have hm : P ∈ L.carrier := by
      simp only [P, bandPoint_end]
      refine (d.mem_carrier_iff c _ (by simpa [bandBase] using hu0) 0).2 (Or.inl ?_)
      cases σ <;> simp [bandBase, endCoord, d.hi_end]
    rw [← Knot.Link.image_toPeriodOne] at hm
    simpa [Canon.Link.image] using hm
  have hc : Continuous (L.toPeriodOne.curve i) := (L.toPeriodOne.smooth i).continuous
  -- nearby the point is near the box of `c` alone
  have hother : ∀ᶠ p in 𝓝 P, ∀ c', c' ≠ c → groundPoint p ∉ d.box c' '' square := by
    refine eventually_all.2 fun c' => ?_
    by_cases hcc : c' = c
    · exact Eventually.of_forall fun p h => absurd hcc h
    · filter_upwards [(d.isClosed_overBox c').isOpen_compl.mem_nhds (show P ∈ _ from fun h =>
        disjoint_left.1 (d.disjoint_box hcc) h ⟨_, hu0, hP.symm⟩)] with p hp _ using hp
  have hcont : ContinuousOn (fun p => (d.coord c p).1)
      (groundPoint ⁻¹' (d.box c '' square)) :=
    continuous_fst.comp_continuousOn
      ((Canon.StateSurface.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
        (d.continuous_box c).continuousOn (d.injOn_box c)).comp
          Canon.continuous_groundPoint.continuousOn fun _ h => h)
  have hside : ∀ᶠ p in 𝓝 P, groundPoint p ∈ d.box c '' square → (d.coord c p).1 ≠ 0 :=
    eventually_nhdsWithin_iff.1 ((hcont P ⟨_, hu0, hP.symm⟩).eventually_ne
      (by simp only [coord_eq hu0 hP]; exact hσ0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto t₀).eventually (hit.symm ▸ ((eventually_mem_set.2 hN).and (hother.and hside))))
  set η := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη' : η ≤ 1 / 4 := min_le_right _ _
  by_contra hn
  push Not at hn
  -- else all the nearby points of the link are on the first axis of the box
  have hall : ∀ t ∈ Icc (t₀ - η) (t₀ + η),
      ∃ x ∈ Icc (-1 : ℝ) 1, L.toPeriodOne.curve i t = planeHeightHomeomorph (d.box c (x, 0),
        d.hi c x) ∧ (d.coord c (L.toPeriodOne.curve i t)).1 = x := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hball (show dist t t₀ < δ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (δ / 2) (1 / 4)])
    obtain ⟨c', hc'⟩ := hn _ h1 (mem_carrier_curve i t)
    obtain rfl : c' = c := by_contra fun h => h2 c' h hc'
    obtain ⟨u, hu, e⟩ := hc'
    have hco := coord_eq hu e.symm
    rw [L.toPeriodOne.groundPoint_curve] at e
    rcases height_cases hu e.symm with ⟨h0, hz⟩ | ⟨h0, -⟩
    · refine ⟨u.1, hu.1, ?_, by rw [hco]⟩
      rw [← planeHeightHomeomorph.apply_symm_apply (L.toPeriodOne.curve i t)]
      refine congrArg _ (Prod.ext ?_ hz)
      rw [← h0]
      exact e.symm
    · exact absurd (hco ▸ h0) (h3 (L.toPeriodOne.groundPoint_curve _ _ ▸ ⟨u, hu, e⟩))
  choose x hx hxeq hxco using hall
  let g : ℝ → ℝ := fun t => (d.coord c (L.toPeriodOne.curve i t)).1
  have hgc : ContinuousOn g (Icc (t₀ - η) (t₀ + η)) :=
    hcont.comp hc.continuousOn fun t ht => by
      rw [mem_preimage, hxeq t ht, (groundPoint_planeHeightHomeomorph _).1]
      exact ⟨_, ⟨hx t ht, by norm_num⟩, rfl⟩
  have hginj : InjOn g (Icc (t₀ - η) (t₀ + η)) := by
    intro s hs t ht he
    have he' : x s hs = x t ht := (hxco s hs).symm.trans (he.trans (hxco t ht))
    obtain ⟨-, k, hk⟩ := L.toPeriodOne.eq_imp i i s t (by rw [hxeq s hs, hxeq t ht, he'])
    have hk0 : k = 0 := by
      have h : |((k : ℤ) : ℝ)| < 1 := abs_lt.2
        ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h)
    simp [hk, hk0]
  have hmid : g t₀ = endCoord σ := by
    simp only [g, hit, coord_eq hu0 hP]
  have hb : ∀ t ∈ Icc (t₀ - η) (t₀ + η), g t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    simp only [g, hxco t ht]
    exact hx t ht
  have hm : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  have hl : t₀ - η ∈ Icc (t₀ - η) (t₀ + η) := left_mem_Icc.2 (by linarith)
  have hr : t₀ + η ∈ Icc (t₀ - η) (t₀ + η) := right_mem_Icc.2 (by linarith)
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hgc hginj with hg | hg <;>
    have h1 := hg hl hm (by linarith) <;> have h2 := hg hm hr (by linarith) <;>
    cases σ <;> simp only [hmid, endCoord, if_true, Bool.false_eq_true, if_false] at h1 h2 <;>
    linarith [(hb _ hl).1, (hb _ hl).2, (hb _ hr).1, (hb _ hr).2]

variable {e : Fin C.numCrossings → Bool → Fin d.numDiscs}

/-- The inside of a disc is below the plane off the bands. -/
theorem disc_mem_below (d : Drawing L F V) (j : Fin d.numDiscs) {z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) : d.disc j z ∈ d.below := by
  have hneg : d.disc j z 2 < 0 :=
    (d.disc_height j z).1.lt_of_ne fun h => hz.ne ((d.disc_height j z).2.1 h)
  exact ⟨hneg, fun _ => notMem_band_of_mem_disc (mem_range_self z) hneg⟩

/-- The inside of a disc is off the link. -/
theorem disc_not_mem_carrier {j : Fin d.numDiscs} {z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) : d.disc j z ∉ L.carrier := fun hL =>
  let ⟨hneg, hband⟩ := d.disc_mem_below j hz
  let ⟨c, hc⟩ := exists_mem_band_of_mem_carrier hL hneg
  hband c hc

/-- Near each point of a corner segment, the disc there is beside no B-quadrant. -/
theorem eventually_not_isBeside_rim (he : d.IsEndDisc e) (c : Fin C.numCrossings) (σ : Bool)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {z : Metric.closedBall (0 : ℂ) 1}
    (hz : d.disc (e c σ) z = d.bandPoint c (endCoord σ, u)) :
    ∀ᶠ w : Metric.closedBall (0 : ℂ) 1 in 𝓝 z, ‖(w : ℂ)‖ < 1 →
      d.disc (e c σ) w ∈ d.aboveBox c ∧ ∀ c', ¬ d.IsBeside c' (d.disc (e c σ) w) := by
  obtain ⟨hσ, hσ0⟩ := endCoord_mem σ
  set j := e c σ
  set Γ := d.disc j
  have hΓ : Continuous Γ := (d.isEmbedding_disc j).continuous
  have hexists : ∀ v : Ico (0 : ℝ) 1, ∃ w, Γ w = d.bandPoint c (endCoord σ, v) :=
    fun v => he c σ v ⟨v.2.1, v.2.2.le⟩
  choose w hw using hexists
  have hwc : Continuous w := by
    refine (d.isEmbedding_disc j).continuous_iff.2 ?_
    rw [show d.disc j ∘ w = fun v : Ico (0 : ℝ) 1 => d.bandPoint c (endCoord σ, v) from funext hw]
    exact (d.continuous_bandPoint c).comp (by fun_prop)
  have hsq : ∀ v : Ico (0 : ℝ) 1, bandBase (endCoord σ) v ∈ square := fun v =>
    bandBase_mem_square hσ ⟨v.2.1, v.2.2.le⟩
  have hone : ∀ v, ‖(w v : ℂ)‖ = 1 := fun v =>
    (d.disc_height j (w v)).2.1 (by rw [show d.disc j (w v) = Γ (w v) from rfl, hw, bandPoint_end,
      (groundPoint_planeHeightHomeomorph _).2])
  -- near such a point the disc is off the second axis
  have hoff : ∀ v : Ico (0 : ℝ) 1, ∀ᶠ p in 𝓝 (Γ (w v)), p ∈ d.aboveBox c →
      (d.coord c p).1 ≠ 0 := fun v => by
    have hK : IsClosed (groundPoint ⁻¹' (d.box c '' ({0} ×ˢ Icc (-1 : ℝ) 1))) :=
      ((isCompact_singleton.prod isCompact_Icc).image (d.continuous_box c)).isClosed.preimage
        Canon.continuous_groundPoint
    have hpK : Γ (w v) ∉ groundPoint ⁻¹' (d.box c '' ({0} ×ˢ Icc (-1 : ℝ) 1)) := by
      rintro ⟨u', ⟨h1, h2⟩, e'⟩
      rw [hw, groundPoint_bandPoint] at e'
      obtain rfl := d.injOn_box c ⟨by rw [h1]; norm_num, h2⟩ (hsq v) e'
      exact mul_ne_zero (sub_pos.2 v.2.2).ne' hσ0 h1
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with p hp hpc h0
    exact hp ⟨_, ⟨h0, (openSquare_subset (coord_spec hpc).1).2⟩, (coord_spec hpc).2⟩
  -- so on a small piece of the disc there, all points are in a pocket or none
  have hdich : ∀ v, (∀ᶠ y : Metric.closedBall (0 : ℂ) 1 in 𝓝 (w v),
        ‖(y : ℂ)‖ < 1 → d.IsPocket c (Γ y)) ∨
      ∀ᶠ y : Metric.closedBall (0 : ℂ) 1 in 𝓝 (w v), ‖(y : ℂ)‖ < 1 → ¬ d.IsPocket c (Γ y) := by
    intro v
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hΓ.tendsto _).eventually (hoff v))
    let T : Set (Metric.closedBall (0 : ℂ) 1) := {y | ‖(y : ℂ)‖ < 1 ∧ dist y (w v) < δ}
    have hT : IsPreconnected T := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      rw [show Subtype.val '' T = Metric.ball (0 : ℂ) 1 ∩ Metric.ball (w v : ℂ) δ from ?_]
      · exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ext y
      refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨y, Metric.ball_subset_closedBall h1⟩,
        ⟨by simpa using h1, h2⟩, rfl⟩⟩
      rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, h2⟩
    have hsub : Γ '' T ⊆ {p | d.IsPocket c p} ∪ {p | ∀ᶠ r in 𝓝 p, ¬ d.IsPocket c r} := by
      rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
      by_cases hp : d.IsPocket c (Γ y)
      · exact Or.inl hp
      · exact Or.inr (eventually_not_isPocket (disc_mem_below d j h1) hp (hball h2))
    have hnear : ∀ᶠ y in 𝓝 (w v), dist y (w v) < δ := Metric.ball_mem_nhds _ hδ
    rcases (hT.image _ hΓ.continuousOn).subset_or_subset
      (isOpen_iff_eventually.2 fun p hp => eventually_isPocket hp)
      (isOpen_iff_eventually.2 fun p (hp : ∀ᶠ r in 𝓝 p, ¬ d.IsPocket c r) =>
        eventually_eventually_nhds.2 hp)
      (disjoint_left.2 fun p hp (hq : ∀ᶠ r in 𝓝 p, ¬ d.IsPocket c r) => hq.self_of_nhds hp) hsub
        with h | h
    · exact Or.inl (hnear.mono fun y hy h1 => h ⟨y, ⟨h1, hy⟩, rfl⟩)
    · exact Or.inr (hnear.mono fun y hy h1 => by
        have h' : ∀ᶠ r in 𝓝 (Γ y), ¬ d.IsPocket c r := h ⟨y, ⟨h1, hy⟩, rfl⟩
        exact h'.self_of_nhds)
  -- each point of the rim is a limit of the inside
  have hinner : ∀ (y : Metric.closedBall (0 : ℂ) 1) (Q : Set (Metric.closedBall (0 : ℂ) 1)),
      Q ∈ 𝓝 y → ∃ y' ∈ Q, ‖(y' : ℂ)‖ < 1 := by
    intro y Q hQ
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hQ
    have hy := mem_closedBall_zero_iff.1 y.2
    set a : ℝ := max 0 (1 - δ / 2)
    have ha : 0 ≤ a ∧ a < 1 ∧ 1 - δ / 2 ≤ a :=
      ⟨le_max_left _ _, max_lt one_pos (by linarith), le_max_right _ _⟩
    have hn : ‖(a : ℂ) * y‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_right ha.1 hy).trans_lt ha.2.1
    refine ⟨⟨(a : ℂ) * y, mem_closedBall_zero_iff.2 hn.le⟩, hball ?_, hn⟩
    show dist ((a : ℂ) * y) (y : ℂ) < δ
    rw [dist_eq_norm, show (a : ℂ) * y - y = ((a - 1 : ℝ) : ℂ) * y by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : a - 1 < 0)]
    nlinarith [norm_nonneg (y : ℂ)]
  have hno : ∀ v, ¬ ((∀ᶠ y : Metric.closedBall (0 : ℂ) 1 in 𝓝 (w v),
        ‖(y : ℂ)‖ < 1 → d.IsPocket c (Γ y)) ∧
      ∀ᶠ y : Metric.closedBall (0 : ℂ) 1 in 𝓝 (w v), ‖(y : ℂ)‖ < 1 → ¬ d.IsPocket c (Γ y)) :=
      fun v h => by
    obtain ⟨y, hy, hy1⟩ := hinner _ _ (h.1.and h.2)
    exact hy.2 hy1 (hy.1 hy1)
  -- beyond the end the disc is outside the box
  have hend : ∀ᶠ y : Metric.closedBall (0 : ℂ) 1 in 𝓝 (w ⟨0, le_rfl, one_pos⟩),
      ‖(y : ℂ)‖ < 1 → ¬ d.IsPocket c (Γ y) := by
    refine (hdich _).resolve_left fun h => ?_
    set w₀ := w ⟨0, le_rfl, one_pos⟩
    have hw₀ : Γ w₀ = d.bandPoint c (endCoord σ, 0) := hw _
    obtain ⟨O, hOP, hO, hwO⟩ := _root_.mem_nhds_iff.1 h
    have hclosed : IsClosed (⋃ k ∈ {k | k ≠ j}, range (d.disc k)) :=
      (toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_range (d.isEmbedding_disc k).continuous).isClosed
    obtain ⟨U, hU, hUO⟩ := (d.isEmbedding_disc j).toIsInducing.isOpen_iff.1 hO
    have hN : U ∩ (⋃ k ∈ {k | k ≠ j}, range (d.disc k))ᶜ ∈ 𝓝 (Γ w₀) := by
      refine inter_mem (hU.mem_nhds (by rwa [← hUO] at hwO)) (hclosed.isOpen_compl.mem_nhds ?_)
      rintro hmem
      obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 hmem
      exact disjoint_left.1 (d.disjoint_disc hk) hk' (mem_range_self w₀)
    obtain ⟨p, hp, hpL, hpbox⟩ := d.exists_carrier_beyond c σ (hw₀ ▸ hN)
    have hp0 := d.height_eq_zero p hpL hpbox
    obtain ⟨k, y, hy, hky⟩ : ∃ k, ∃ y : Metric.closedBall (0 : ℂ) 1, ‖(y : ℂ)‖ = 1 ∧
        d.disc k y = p := by
      have : p ∈ ⋃ k, d.disc k '' {z | ‖(z : ℂ)‖ = 1} := by
        refine d.rims.symm.subset ⟨groundPoint p, Or.inl ⟨⟨p, hpL, rfl⟩, by simpa using hpbox⟩, ?_⟩
        show planeHeightHomeomorph (groundPoint p, 0) = p
        rw [← hp0]
        exact planeHeightHomeomorph.apply_symm_apply p
      obtain ⟨k, y, hy, hky⟩ := mem_iUnion.1 this
      exact ⟨k, y, hy, hky⟩
    obtain rfl : k = j := by_contra fun hk =>
      hp.2 (mem_biUnion hk ⟨y, hky⟩)
    obtain ⟨y', ⟨hy'O, hy'box⟩, hy'1⟩ := hinner y ({y' | y' ∈ O} ∩
        {y' | groundPoint (Γ y') ∉ d.box c '' square}) (inter_mem (hO.mem_nhds (by
          rw [← hUO]
          show Γ y ∈ U
          exact (show Γ y = p from hky) ▸ hp.1))
      (((d.isClosed_overBox c).preimage hΓ).isOpen_compl.mem_nhds
          (show y ∈ _ from fun h => hpbox c (hky ▸ h))))
    exact hy'box (image_mono openSquare_subset (hOP hy'O hy'1).1)
  -- the alternative is the same all along the segment
  have hall : ∀ v, ∀ᶠ y : Metric.closedBall (0 : ℂ) 1 in 𝓝 (w v),
      ‖(y : ℂ)‖ < 1 → ¬ d.IsPocket c (Γ y) := by
    have hopen : ∀ Q : Metric.closedBall (0 : ℂ) 1 → Prop,
        IsOpen {v | ∀ᶠ y in 𝓝 (w v), Q y} := fun Q =>
      (isOpen_iff_eventually.2 fun y (hy : ∀ᶠ y' in 𝓝 y, Q y') =>
        eventually_eventually_nhds.2 hy).preimage hwc
    have : PreconnectedSpace (Ico (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
    intro v
    have huniv := IsPreconnected.subset_left_of_subset_union (s := univ)
      (hopen fun y => ‖(y : ℂ)‖ < 1 → ¬ d.IsPocket c (Γ y))
      (hopen fun y => ‖(y : ℂ)‖ < 1 → d.IsPocket c (Γ y))
      (disjoint_left.2 fun v h h' => hno v ⟨h', h⟩)
      (fun v _ => (hdich v).symm) ⟨_, mem_univ _, hend⟩ isPreconnected_univ
    exact huniv (mem_univ v)
  obtain rfl : w ⟨u, hu.1.le, hu.2⟩ = z :=
    (d.isEmbedding_disc j).injective ((hw _).trans hz.symm)
  have hab : Γ (w ⟨u, hu.1.le, hu.2⟩) ∈ d.aboveBox c := by
    rw [hw]
    refine ⟨bandBase (endCoord σ) u, ?_,
      (groundPoint_bandPoint (d := d) (c := c) (endCoord σ, u)).symm⟩
    obtain ⟨u0, u1⟩ := hu
    cases σ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bandBase, endCoord] <;> linarith
  filter_upwards [hall _, (hΓ.tendsto _).eventually (isOpen_aboveBox.mem_nhds hab),
    (hΓ.tendsto _).eventually (hoff ⟨u, hu.1.le, hu.2⟩)] with y h1 h2 h3 hy
  refine ⟨h2, fun c' hc' => ?_⟩
  obtain rfl := eq_of_mem_aboveBox hc'.mem_aboveBox h2
  exact hc'.elim (h1 hy) fun h => h3 h2 h.2

end SkeinStructure.StateSurface.Drawing
