/-
A set cleanly cut by a circle, just outside the circle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Substar
import Canon.Lemmas.DefectTQFT.FRS.Net.Union

/-!
# Outward arcs at clean crossings

Just outside a circle that cuts a closed set cleanly, the set consists of one arc at each crossing,
on which the distance from the centre increases. So the slightly larger concentric circles cut it
cleanly as well, and the part between the circles retracts along the arcs onto the crossings.

## Main results

* `DefectTQFT.Net.exists_gt_subset_target`: discs are not maximal.
* `DefectTQFT.Net.CutsCleanly.exists_outer`: the set between the circle and larger ones.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A compact set of a chart target leaves room around it: every disc extends to larger radii,
below any given bound above its radius. -/
theorem exists_gt_subset_target (D : Disc X) {b : ℝ} (hb : D.radius < b) :
    ∃ D₁ : Disc X, D₁.chart = D.chart ∧ D₁.centre = D.centre ∧ D.radius < D₁.radius ∧
      D₁.radius < b := by
  set O := (𝓡∂ 2).symm ⁻¹' D.chart.target with hO
  have hOo : IsOpen O := D.chart.open_target.preimage (𝓡∂ 2).continuous_symm
  have htgt : D.coord.target = O ∩ upper := by
    rw [Disc.coord, D.chart.extend_target, range_model]
  set K := (closedBall D.centre (D.radius + 1) ∩ upper) \ O with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right isClosed_upper).diff hOo
  obtain ⟨m, hm, hKm⟩ : ∃ m, D.radius < m ∧ ∀ z ∈ K, m ≤ dist z D.centre := by
    rcases K.eq_empty_or_nonempty with h | hne
    · exact ⟨D.radius + 1, by linarith, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hne
        (continuous_id.dist continuous_const : Continuous fun z => dist z D.centre).continuousOn
      refine ⟨_, not_le.1 fun hle => hz.2 ?_, hmin⟩
      have h := D.subset_target ⟨mem_closedBall.2 hle, hz.1.2⟩
      rw [← Disc.coord, htgt] at h
      exact h.1
  obtain ⟨B, hB, hB'⟩ : ∃ B, D.radius < B ∧ (D.centre 0 = 0 ∨ B ≤ D.centre 0) := by
    rcases D.centred with h | h
    exacts [⟨D.radius + 1, by linarith, Or.inl h⟩, ⟨D.centre 0, h, Or.inr le_rfl⟩]
  obtain ⟨R, hR, hR'⟩ :=
    exists_between (lt_min (lt_min hb hm) (lt_min (lt_add_one D.radius) hB))
  simp only [lt_min_iff] at hR'
  refine ⟨⟨D.chart, D.chart_mem, D.centre, D.centre_mem, R, D.radius_pos.trans hR, ?_, ?_⟩,
    rfl, rfl, hR, hR'.1.1⟩
  · intro z hz
    rw [← Disc.coord, htgt]
    refine ⟨by_contra fun h => ?_, hz.2⟩
    have := hKm z ⟨⟨closedBall_subset_closedBall hR'.2.1.le hz.1, hz.2⟩, h⟩
    linarith [mem_closedBall.1 hz.1, hR'.1.2]
  · exact hB'.imp id fun h => hR'.2.2.trans_le h

variable [T2Space X]

omit [T2Space X] in
/-- **The outward arc of a crossing.** Near a clean crossing the distance from the centre increases
along the outward ray, with non-zero speed. -/
theorem exists_outward_radius {G : Set X} {D E : Disc X} {θ : Fin 2 → ℝ → ℝ}
    (hEc : E.chart = D.chart) (hs : IsStar G E θ)
    (hout : 0 < ⟪dir (θ 0 0), D.coord E.centrePt - D.centre⟫) :
    ∃ δ, 0 < δ ∧ δ ≤ E.radius ∧
      StrictMonoOn (fun s => dist (polar E.centre s (θ 0 s)) D.centre) (Icc 0 δ) ∧
      ∀ s ∈ Ioo 0 δ, deriv (fun t => ‖polar E.centre t (θ 0 t) - D.centre‖ ^ 2) s ≠ 0 := by
  set f : ℝ → Plane := fun s => dir (θ 0 s) with hf
  have hfs : ContDiffOn ℝ ∞ f (Icc 0 E.radius) := contDiff_dir.comp_contDiffOn (hs.smooth 0)
  set g : ℝ → ℝ := fun t => ‖polar E.centre t (θ 0 t) - D.centre‖ ^ 2 with hg
  set h : ℝ → ℝ := fun s =>
    2 * ⟪polar E.centre s (θ 0 s) - D.centre, s • derivWithin f (Icc 0 E.radius) s + f s⟫ with hh
  have hud := uniqueDiffOn_Icc E.radius_pos
  have hcont : ContinuousOn h (Icc 0 E.radius) := by
    have hfc := hfs.continuousOn
    have hfd := hfs.continuousOn_derivWithin hud (by simp)
    have hp : ContinuousOn (fun s => polar E.centre s (θ 0 s)) (Icc 0 E.radius) :=
      (continuous_polar _ continuous_id (hs.continuous 0)).continuousOn
    exact continuousOn_const.mul
      ((hp.sub continuousOn_const).inner ((continuousOn_id.smul hfd).add hfc))
  have h0 : 0 < h 0 := by
    have hcd : D.coord E.centrePt = E.centre := by
      rw [show D.coord E.centrePt = E.coord E.centrePt by rw [Disc.coord, Disc.coord, hEc],
        E.coord_centrePt]
    simp only [hh, polar_zero, zero_smul, zero_add, hf]
    rw [real_inner_comm]
    rw [hcd] at hout
    linarith
  obtain ⟨e, he, hesub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont 0 (left_mem_Icc.2 E.radius_pos.le)).eventually_const_lt h0)
  set δ := min E.radius (e / 2) with hδ
  have hδ0 : 0 < δ := lt_min E.radius_pos (half_pos he)
  have hpos : ∀ s ∈ Ioo 0 δ, HasDerivAt g (h s) s ∧ 0 < h s := fun s hs' => by
    have hsI : s ∈ Icc 0 E.radius := ⟨hs'.1.le, hs'.2.le.trans (min_le_left _ _)⟩
    have hnhds : Icc 0 E.radius ∈ 𝓝 s :=
      Icc_mem_nhds hs'.1 (hs'.2.trans_le (min_le_left _ _))
    have hd : HasDerivAt f (derivWithin f (Icc 0 E.radius) s) s := by
      have h1 := ((hfs s hsI).differentiableWithinAt (by simp)).hasDerivWithinAt
      exact h1.hasDerivAt hnhds
    have hγ : HasDerivAt (fun t => polar E.centre t (θ 0 t))
        (s • derivWithin f (Icc 0 E.radius) s + f s) s := by
      simpa [polar, hf] using ((hasDerivAt_id s).smul hd).const_add E.centre
    refine ⟨(hγ.sub_const D.centre).norm_sq, hesub ⟨?_, hsI⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs'.1]
    linarith [hs'.2, min_le_right E.radius (e / 2)]
  have hmono : StrictMonoOn g (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun s hs' => ?_
    · exact (((continuous_polar _ continuous_id (hs.continuous 0)).sub continuous_const).norm.pow
        2).continuousOn
    · rw [interior_Icc] at hs'
      rw [(hpos s hs').1.deriv]
      exact (hpos s hs').2
  refine ⟨δ, hδ0, min_le_left _ _, fun a ha b hb hab => ?_, fun s hs' => ?_⟩
  · have := hmono ha hb hab
    simp only [hg, ← dist_eq_norm] at this
    exact pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero |>.1 this
  · rw [(hpos s hs').1.deriv]
    exact (hpos s hs').2.ne'

/-- **Just outside a clean cut.** For the slightly larger concentric circles the marks inside are
the same, the cut is clean, and the set between the circles retracts continuously, along its
connected arcs, onto the crossings with the circle, each of which is reached. -/
theorem CutsCleanly.exists_outer {M G : Set X} {D : Disc X} (hG : IsClosed G) (hM : M.Finite)
    (hc : CutsCleanly M G D) (hMG : M ⊆ G) {b : ℝ} (hb : D.radius < b) :
    ∃ (D₁ : Disc X) (π : X → X), D₁.chart = D.chart ∧ D₁.centre = D.centre ∧
      D.radius < D₁.radius ∧ D₁.radius < b ∧ M ∩ D₁.carrier = M ∩ D.carrier ∧
      ContinuousOn π (G ∩ (D₁.carrier \ D.openPart)) ∧
      (∀ x ∈ G ∩ D.rim, π x = x) ∧
      ∀ r (hr : 0 < r) (hle : r ≤ D₁.radius), D.radius ≤ r →
        CutsCleanly M G (D₁.shrink r hr hle) ∧
        (∀ x ∈ G ∩ ((D₁.shrink r hr hle).carrier \ D.openPart), π x ∈ G ∩ D.rim ∧
          π x ∈ connectedComponentIn (G ∩ ((D₁.shrink r hr hle).carrier \ D.openPart)) x) ∧
        ∀ p ∈ G ∩ D.rim, ∃ q ∈ G ∩ (D₁.shrink r hr hle).rim, π q = p := by
  classical
  have hfin := hc.finite
  choose E θ hEc hEp hs hout hin using hc.crossing
  obtain ⟨W, hW, hWd⟩ := hfin.t2_separation
  -- small discs at the crossings
  have key : ∀ p (hp : p ∈ G ∩ D.rim), ∃ r, ∃ hr : 0 < r, ∃ hle : r ≤ (E p hp).radius,
      ((E p hp).shrink r hr hle).carrier ⊆ W p ∩ Mᶜ ∧
      StrictMonoOn (fun s => dist (polar (E p hp).centre s (θ p hp 0 s)) D.centre) (Icc 0 r) ∧
      (∀ s ∈ Ioo 0 r,
        deriv (fun t => ‖polar (E p hp).centre t (θ p hp 0 t) - D.centre‖ ^ 2) s ≠ 0) ∧
      IsStar (G ∩ D.carrier) ((E p hp).shrink r hr hle) fun _ : Fin 1 => θ p hp 1 := by
    intro p hp
    obtain ⟨δ, hδ, hδE, hmono, hder⟩ :=
      exists_outward_radius (hEc p hp) (hs p hp) ((hEp p hp).symm ▸ hout p hp)
    obtain ⟨r₀, hr₀, hr₀E, hin₁⟩ := exists_star_inward (hEc p hp) ((hEp p hp).symm ▸ hp.2)
      (hs p hp) ((hEp p hp).symm ▸ hout p hp) ((hEp p hp).symm ▸ hin p hp)
    obtain ⟨r₁, hr₁, hr₁E, hsub⟩ := (E p hp).exists_shrink_subset (U := W p ∩ Mᶜ)
      ((hEp p hp).symm ▸ inter_mem ((hW p).2.mem_nhds (hW p).1)
        (hM.isClosed.isOpen_compl.mem_nhds (hc.notMem_marks p hp)))
    set r := min (min δ r₀) r₁
    have hr : 0 < r := lt_min (lt_min hδ hr₀) hr₁
    have hle : r ≤ (E p hp).radius := (min_le_right _ _).trans hr₁E
    exact ⟨r, hr, hle, hsub r hr hle (min_le_right _ _),
      hmono.mono (Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_left _ _))),
      fun s hs' => hder s ⟨hs'.1, hs'.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
      hin₁ r hr hle ((min_le_left _ _).trans (min_le_right _ _))⟩
  choose ρ hρ hρE hsub hmono hder hinward using key
  have : Finite ↥(G ∩ D.rim) := hfin.to_subtype
  set F : ↥(G ∩ D.rim) → Disc X := fun p =>
    (E p.1 p.2).shrink (ρ p.1 p.2) (hρ p.1 p.2) (hρE p.1 p.2) with hF
  set γ : ↥(G ∩ D.rim) → ℝ → Plane := fun p s => polar (F p).centre s (θ p.1 p.2 0 s) with hγ
  have hFc : ∀ p, (F p).centrePt = p.1 := fun p => hEp p.1 p.2
  have hFD : ∀ p y, (F p).coord y = D.coord y := fun p y => by
    show (E p.1 p.2).coord y = _
    rw [Disc.coord, hEc p.1 p.2]; rfl
  have hsF : ∀ p, IsStar G (F p) (θ p.1 p.2) := fun p =>
    (hs p.1 p.2).shrink (hρ p.1 p.2) (hρE p.1 p.2)
  have hFdisj : ∀ p q, p ≠ q → Disjoint (F p).carrier (F q).carrier := fun p q hpq =>
    (hWd p.2 q.2 fun h => hpq (Subtype.ext h)).mono ((hsub p.1 p.2).trans inter_subset_left)
      ((hsub q.1 q.2).trans inter_subset_left)
  have hγ0 : ∀ p, γ p 0 = D.coord p.1 := fun p => by
    simp only [hγ, polar_zero]
    rw [← hFD p, ← (F p).coord_centrePt, hFc]
  have hγR : ∀ p, dist (γ p 0) D.centre = D.radius := fun p => by
    rw [hγ0]; exact mem_sphere.1 p.2.2.2
  -- the radius
  obtain ⟨B, hB, hBarc⟩ : ∃ B, D.radius < B ∧
      ∀ p, B < dist (γ p ((F p).radius / 2)) D.centre := by
    have hlt : ∀ p, D.radius < dist (γ p ((F p).radius / 2)) D.centre := fun p => by
      rw [← hγR p]
      exact hmono p.1 p.2 ⟨le_rfl, (hρ _ _).le⟩
        ⟨(half_pos (hρ _ _)).le, half_le_self (hρ _ _).le⟩ (half_pos (hρ _ _))
    obtain ⟨B, hB, hB'⟩ := (((eventually_all.2 fun p =>
      eventually_lt_nhds (hlt p)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin : ∀ᶠ B in 𝓝[>] D.radius, _ ∧ D.radius < B).exists
    exact ⟨B, hB', hB⟩
  obtain ⟨D₀, hD₀c, hD₀x, hD₀R, hD₀b⟩ := exists_gt_subset_target D (lt_min hb hB)
  have hD₀D : ∀ y, D₀.coord y = D.coord y := fun y => by rw [Disc.coord, hD₀c]; rfl
  set K := ((G ∩ (D₀.carrier \ D.openPart)) \ ⋃ p, (F p).openPart) ∪ (M ∩ (D₀.carrier \ D.openPart))
    with hK
  have hKc : IsCompact K := (D₀.isCompact_carrier.of_isClosed_subset
    ((hG.inter (D₀.isClosed_carrier.sdiff D.isOpen_openPart)).sdiff
      (isOpen_iUnion fun p => (F p).isOpen_openPart)) fun x hx => hx.1.2.1).union
    (hM.inter_of_left _).isCompact
  obtain ⟨m, hm, hKm⟩ : ∃ m, D.radius < m ∧ ∀ x ∈ K, m ≤ dist (D.coord x) D.centre := by
    rcases K.eq_empty_or_nonempty with h | hne
    · exact ⟨D.radius + 1, by linarith, by simp [h]⟩
    · have hKD : K ⊆ D₀.carrier := fun x hx => hx.elim (fun h => h.1.2.1) fun h => h.2.1
      have hcont : ContinuousOn (fun x => dist (D.coord x) D.centre) K := by
        have h := (D₀.continuousOn_coord.mono hKD).congr fun x _ => (hD₀D x).symm
        exact (continuous_id.dist continuous_const).comp_continuousOn h
      obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hne hcont
      refine ⟨_, ?_, hmin⟩
      have hsrc : x ∈ D.chart.source := hD₀c ▸ (hKD hx).1
      have hno : x ∉ D.openPart := hx.elim (fun h => h.1.2.2) fun h => h.2.2
      refine (not_lt.1 fun h => hno ⟨hsrc, mem_ball.2 h⟩).lt_of_ne fun h => ?_
      have hrim : x ∈ D.rim := ⟨hsrc, mem_sphere.2 h.symm⟩
      rcases hx with hx | hx
      · refine hx.2 (mem_iUnion.2 ⟨⟨x, hx.1.1, hrim⟩, ?_⟩)
        have := (F ⟨x, hx.1.1, hrim⟩).centrePt_mem_openPart
        rwa [hFc] at this
      · exact hc.notMem_marks x ⟨hMG hx.1, hrim⟩ hx.1
  obtain ⟨R, hR, hR'⟩ := exists_between (lt_min hD₀R hm)
  rw [lt_min_iff] at hR'
  set D₁ := D₀.shrink R (D.radius_pos.trans hR) hR'.1.le with hD₁
  have hD₁D : ∀ y, D₁.coord y = D.coord y := hD₀D
  have hann : ∀ x ∈ D₁.carrier \ D.openPart,
      D.radius ≤ dist (D.coord x) D.centre ∧ dist (D.coord x) D.centre ≤ R := fun x hx => by
    refine ⟨not_lt.1 fun h => hx.2 ⟨hD₀c ▸ hx.1.1, mem_ball.2 h⟩, ?_⟩
    have h : dist (D₀.coord x) D₀.centre ≤ R := mem_closedBall.1 hx.1.2
    rwa [hD₀D, hD₀x] at h
  -- the points between the circles lie on the outward arcs
  have harc : ∀ x ∈ G ∩ (D₁.carrier \ D.openPart), ∃ p, ∃ s ∈ Ico 0 (F p).radius,
      x ∈ (F p).openPart ∧ D.coord x = γ p s := by
    intro x hx
    obtain ⟨p, hp⟩ : ∃ p, x ∈ (F p).openPart := by
      refine mem_iUnion.1 (not_not.1 fun h => ?_)
      have := hKm x (Or.inl ⟨⟨hx.1, D₀.carrier_shrink_subset _ _ hx.2.1, hx.2.2⟩, h⟩)
      linarith [(hann x hx.2).2, hR'.2]
    have hpc := (F p).openPart_subset_carrier hp
    refine ⟨p, ?_⟩
    rcases mem_insert_iff.1 (((hsF p).mem_iff hpc).1 hx.1) with h | h
    · exact ⟨0, ⟨le_rfl, (F p).radius_pos⟩, hp, by simp [hγ, ← hFD p, h]⟩
    obtain ⟨j, s, hs', he⟩ := mem_iUnion.1 h
    have hslt : s < (F p).radius := by
      have h1 := mem_ball.1 hp.2
      rwa [← he, dist_polar, abs_of_nonneg hs'.1] at h1
    match j with
    | 0 => exact ⟨s, ⟨hs'.1, hslt⟩, hp, by rw [← hFD p]; exact he.symm⟩
    | 1 =>
      refine ⟨0, ⟨le_rfl, (F p).radius_pos⟩, hp, ?_⟩
      rw [hγ0]
      congr 1
      -- an inward point is in the disc, so it is the crossing
      have hxD : x ∈ D.carrier := by
        have hmem : (F p).coord x ∈
            rays (F p).centre (fun _ : Fin 1 => θ p.1 p.2 1) (F p).radius :=
          mem_insert_of_mem _ (mem_iUnion.2 ⟨0, s, hs', he⟩)
        exact (((hinward p.1 p.2).mem_iff hpc).2 hmem).2
      have hrim : x ∈ D.rim :=
        ⟨hxD.1, mem_sphere.2 (le_antisymm (mem_closedBall.1 hxD.2) (hann x hx.2).1)⟩
      by_contra hne
      have hxp : (⟨x, hx.1, hrim⟩ : ↥(G ∩ D.rim)) ≠ p := fun h => hne (congrArg Subtype.val h)
      have hxc := (F ⟨x, hx.1, hrim⟩).openPart_subset_carrier
        (F ⟨x, hx.1, hrim⟩).centrePt_mem_openPart
      rw [hFc] at hxc
      exact (hFdisj _ _ hxp).notMem_of_mem_left hxc hpc
  have huniq : ∀ {x p q}, x ∈ (F p).openPart → x ∈ (F q).openPart → p = q := fun {x p q} hp hq =>
    by_contra fun h => (hFdisj p q h).notMem_of_mem_left ((F p).openPart_subset_carrier hp)
      ((F q).openPart_subset_carrier hq)
  set π : X → X := fun x => if h : ∃ p, x ∈ (F p).openPart then h.choose.1 else x with hπ
  have hπp : ∀ {x p}, x ∈ (F p).openPart → π x = p.1 := fun {x p} hp => by
    rw [hπ]
    simp only
    rw [dif_pos ⟨p, hp⟩, huniq (Exists.choose_spec (⟨p, hp⟩ : ∃ q, x ∈ (F q).openPart)) hp]
  refine ⟨D₁, π, hD₀c, hD₀x, hR, hR'.1.trans (hD₀b.trans_le (min_le_left _ _)),
    ?_, ?_, fun x hx => ?_, fun r hr hle hRr => ?_⟩
  · refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) fun x hx => ⟨hx.1, ?_⟩
    · by_contra hxD
      have hxo : x ∉ D.openPart := fun h => hxD (D.openPart_subset_carrier h)
      have := hKm x (Or.inr ⟨hx.1, D₀.carrier_shrink_subset _ _ hx.2, hxo⟩)
      linarith [(hann x ⟨hx.2, hxo⟩).2, hR'.2]
    · refine ⟨show x ∈ D₀.chart.source by rw [hD₀c]; exact hx.2.1, ?_⟩
      rw [mem_preimage, hD₁D, show D₁.centre = D.centre from hD₀x, mem_closedBall]
      exact (mem_closedBall.1 hx.2.2).trans hR.le
  · intro x hx
    obtain ⟨p, s, -, hp, -⟩ := harc x hx
    refine (continuousWithinAt_const (b := p.1)).congr_of_eventuallyEq ?_ (hπp hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((F p).isOpen_openPart.mem_nhds hp)] with y hy
    exact hπp hy
  · refine hπp (p := ⟨x, hx⟩) ?_
    have := (F ⟨x, hx⟩).centrePt_mem_openPart
    rwa [hFc] at this
  set Dr := D₁.shrink r hr hle with hDr
  have hDrD : ∀ y, Dr.coord y = D.coord y := hD₀D
  have hrR : r ≤ R := hle
  -- an outward arc up to a parameter at which the distance is at most `r`
  have hup : ∀ p, ∀ t ∈ Ico 0 (F p).radius, dist (γ p t) D.centre ≤ r → ∀ u ∈ Icc 0 t,
      (D.coord.symm (γ p u) ∈ G ∩ (Dr.carrier \ D.openPart) ∧
        D.coord.symm (γ p u) ∈ (F p).openPart ∧ D.coord (D.coord.symm (γ p u)) = γ p u) := by
    intro p t ht hd u hu
    have huI : u ∈ Icc 0 (F p).radius := ⟨hu.1, hu.2.trans ht.2.le⟩
    have hmem : γ p u ∈ rays (F p).centre (θ p.1 p.2) (F p).radius :=
      mem_insert_of_mem _ (mem_iUnion.2 ⟨0, u, huI, rfl⟩)
    have htgt := (F p).mem_target (rays_subset_closedBall _ _ (F p).radius_pos.le hmem)
      ((hsF p).rays_subset_upper hmem)
    set y := (F p).coord.symm (γ p u) with hy
    have hys : y ∈ (F p).chart.source := (F p).coord_source ▸ (F p).coord.map_target htgt
    have hyc : D.coord y = γ p u := by rw [← hFD p]; exact (F p).coord.right_inv htgt
    have hye : D.coord.symm (γ p u) = y := by
      rw [← hyc]
      exact D.coord.left_inv (by rw [D.coord_source]; exact hEc p.1 p.2 ▸ hys)
    have hyo : y ∈ (F p).openPart := by
      refine ⟨hys, ?_⟩
      rw [mem_preimage, hFD, hyc, mem_ball, dist_polar, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ht.2
    have h1 : D.radius ≤ dist (γ p u) D.centre := by
      rw [← hγR p]
      exact (hmono p.1 p.2).monotoneOn ⟨le_rfl, (hρ _ _).le⟩ huI hu.1
    have h2 : dist (γ p u) D.centre ≤ r :=
      ((hmono p.1 p.2).monotoneOn huI ⟨ht.1, ht.2.le⟩ hu.2).trans hd
    refine ⟨⟨?_, ⟨?_, ?_⟩, fun h => ?_⟩, hye ▸ hyo, hye ▸ hyc⟩
    · rw [hye, (hsF p).mem_iff ((F p).openPart_subset_carrier hyo), hFD, hyc]
      exact hmem
    · rw [hye]
      show y ∈ D₀.chart.source
      rw [hD₀c, ← hEc p.1 p.2]
      exact hys
    · rw [hye, mem_preimage, hDrD, hyc, show Dr.centre = D.centre from hD₀x]
      exact mem_closedBall.2 h2
    · rw [hye] at h
      have h3 := mem_ball.1 h.2
      rw [hyc] at h3
      linarith
  have hsubr : Dr.carrier \ D.openPart ⊆ D₁.carrier \ D.openPart :=
    sdiff_subset_sdiff_left (D₁.carrier_shrink_subset _ _)
  refine ⟨?_, fun x hx => ?_, fun p hp => ?_⟩
  · rcases hRr.eq_or_lt with heq | hlt
    · subst heq
      have hrim : Dr.rim = D.rim := by
        simp only [Disc.rim, hDr, hD₁, Disc.shrink, Disc.coord, hD₀c, hD₀x]
      refine ⟨hrim ▸ hc.finite, fun q hq => hc.notMem_marks q (hrim ▸ hq), fun q hq => ?_⟩
      obtain ⟨E', θ', h1, h2, h3, h4, h5⟩ := hc.crossing q (hrim ▸ hq)
      refine ⟨E', θ', h1.trans hD₀c.symm, h2, h3, ?_, ?_⟩ <;>
        rw [hDrD, show Dr.centre = D.centre from hD₀x]
      exacts [h4, h5]
    have hd : ∀ {q}, q ∈ Dr.rim → dist (D.coord q) D.centre = r := fun {q} hq => by
      have h : dist (Dr.coord q) Dr.centre = r := mem_sphere.1 hq.2
      rwa [hDrD, show Dr.centre = D.centre from hD₀x] at h
    have hnotD : ∀ q ∈ G ∩ Dr.rim, q ∈ G ∩ (D₁.carrier \ D.openPart) := fun q hq =>
      ⟨hq.1, hsubr ⟨Dr.rim_subset_carrier hq.2, fun h => by
        linarith [mem_ball.1 h.2, hd hq.2]⟩⟩
    refine CutsCleanly.of_crossing hG (fun q hq hqM => ?_) fun q hq => ?_
    · obtain ⟨p, s, -, hqo, -⟩ := harc q (hnotD q hq)
      exact (hsub p.1 p.2 ((F p).openPart_subset_carrier hqo)).2 hqM
    obtain ⟨p, s, hs', hqo, hqc⟩ := harc q (hnotD q hq)
    have hs0 : 0 < s := hs'.1.lt_of_ne fun h0 => by
      have := hd hq.2
      rw [hqc, ← h0, hγR] at this
      exact hlt.ne this
    have hcd : ∀ y, (F p).coord y = Dr.coord y := fun y => (hFD p y).trans (hDrD y).symm
    have hqp : (F p).coord q = polar (F p).centre s (θ p.1 p.2 0 s) := (hFD p q).trans hqc
    have hdom : s ∈ rayDomain Dr (F p) (θ p.1 p.2) 0 := by
      refine ⟨⟨hs0, hs'.2⟩, ?_, ?_⟩ <;> simp only [mem_preimage, ← hqp]
      · exact (F p).coord.map_source (by rw [(F p).coord_source]; exact hqo.1)
      · rw [(F p).coord.left_inv (by rw [(F p).coord_source]; exact hqo.1)]
        exact hq.2.1
    refine exists_crossing_of_ray (D := Dr) (hsF p) hdom hqo hqp ?_
    have hev : (fun t => ‖readRay Dr (F p) (θ p.1 p.2) 0 t - Dr.centre‖ ^ 2) =ᶠ[𝓝 s]
        fun t => ‖γ p t - D.centre‖ ^ 2 := by
      filter_upwards [(isOpen_rayDomain Dr (hsF p) 0).1.mem_nhds hdom] with t ht
      show ‖Dr.coord ((F p).coord.symm (γ p t)) - Dr.centre‖ ^ 2 = _
      rw [← hcd, (F p).coord.right_inv ht.2.1, show Dr.centre = D.centre from hD₀x]
    rw [hev.deriv_eq]
    exact hder p.1 p.2 s ⟨hs0, hs'.2⟩
  · obtain ⟨p, s, hs', hxo, hxc⟩ := harc x ⟨hx.1, hsubr hx.2⟩
    rw [hπp hxo]
    refine ⟨p.2, ?_⟩
    have hd : dist (γ p s) D.centre ≤ r := by
      have h : dist (Dr.coord x) Dr.centre ≤ r := mem_closedBall.1 hx.2.1.2
      rwa [hDrD, show Dr.centre = D.centre from hD₀x, hxc] at h
    have hcont : ContinuousOn (fun u => D.coord.symm (γ p u)) (Icc 0 s) := by
      refine (D.chart.continuousOn_extend_symm).comp
        (continuous_polar _ continuous_id ((hsF p).continuous 0)).continuousOn fun u hu => ?_
      obtain ⟨⟨-, hyc, -⟩, -, he⟩ := hup p s hs' hd u hu
      show γ p u ∈ D.coord.target
      rw [← he]
      refine D.coord.map_source ?_
      rw [D.coord_source, ← hD₀c]
      exact hyc.1
    have hstart : D.coord.symm (γ p s) = x := by
      rw [← hxc]
      exact D.coord.left_inv (by rw [D.coord_source]; exact hD₀c ▸ hx.2.1.1)
    have hzero : D.coord.symm (γ p 0) = p.1 := by
      rw [hγ0]
      exact D.coord.left_inv (by rw [D.coord_source]; exact p.2.2.1)
    exact (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
      ⟨s, right_mem_Icc.2 hs'.1, hstart⟩
      (image_subset_iff.2 fun u hu => (hup p s hs' hd u hu).1) ⟨0, left_mem_Icc.2 hs'.1, hzero⟩
  · set q₀ : ↥(G ∩ D.rim) := ⟨p, hp⟩
    have hh : (F q₀).radius / 2 ∈ Icc 0 (F q₀).radius :=
      ⟨(half_pos (F q₀).radius_pos).le, half_le_self (F q₀).radius_pos.le⟩
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hh.1
      ((continuous_polar _ continuous_id ((hsF q₀).continuous 0)).dist
        continuous_const).continuousOn
      (show r ∈ Icc (dist (γ q₀ 0) D.centre) (dist (γ q₀ ((F q₀).radius / 2)) D.centre) from
        ⟨(hγR q₀).symm ▸ hRr, hrR.trans ((hR'.1.trans (hD₀b.trans_le (min_le_right _ _))).le.trans
          (hBarc q₀).le)⟩)
    have ht' : t ∈ Ico 0 (F q₀).radius :=
      ⟨ht.1, ht.2.trans_lt (half_lt_self (F q₀).radius_pos)⟩
    obtain ⟨⟨hG', hyc, -⟩, hyo, he⟩ := hup q₀ t ht' hte.le t (right_mem_Icc.2 ht.1)
    refine ⟨_, ⟨hG', hyc.1, ?_⟩, hπp hyo⟩
    rw [mem_preimage, hDrD, he, show Dr.centre = D.centre from hD₀x]
    exact mem_sphere.2 hte

end

end DefectTQFT.Net
