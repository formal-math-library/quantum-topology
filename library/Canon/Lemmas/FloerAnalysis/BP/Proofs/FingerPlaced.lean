/-
The side with a finger pushed past the small arc of a pair of basepoints.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerSquare
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SmallPair
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove

/-!
# The pushed side of a small pair

When the small lower arc of a placed pair has a finger chart, the push of a thin column moves the
side to one at which the diagram without the pair is placed: the knot below the new surface is the
old one without the small arc, and the marks other than the two ends of that arc stay.

## Main definitions and results

* `FloerAnalysis.BP.IsFingerPair hp θ θ' r ψ h`: the setting.
* `FloerAnalysis.BP.IsFingerPair.isPlaced`: the diagram without the pair at the pushed side.
* `FloerAnalysis.BP.IsFingerPair.inter_frontier_eq`: the marks that remain.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3} {E : PointedDiagram} {y : Set E.Surface} {q : E.Surface}
  {χ : ℂ → E.Surface} {O : Set ℂ} {hf : IsFreeDisc E y q χ O} {K : Circle → M.carrier}
  {U : Set M.carrier} {e : E.Surface → M.carrier}

/-- The small lower arc of a placed pair over `[θ, θ']` with a finger chart and the push of its
column of a quarter of the width. -/
structure IsFingerPair (hp : IsPlacedPair hf K U e) (θ θ' r : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → M.carrier) (h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) :
    Prop where
  /-- The knot is embedded. -/
  isEmbedding : IsEmbedding K
  /-- The angles are in order. -/
  lt : θ < θ'
  /-- The arc begins at `χ (-1)`. -/
  left : K (Circle.exp θ) = e (χ (-1))
  /-- The arc ends at the centre. -/
  right : K (Circle.exp θ') = e (χ 0)
  /-- The arc is in the side. -/
  mem : ∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U
  /-- The chart. -/
  chart : IsFingerChart K U e χ θ θ' r ψ
  /-- The push. -/
  push : IsColumnPush ψ (r / 4) h

/-- The points of the disc over which a thin column stands lie near the segment. -/
theorem footprint_bounds {r : ℝ} (hr : r ≤ 1 / 2) {z : ℂ} (hz : z ∈ footprint r) :
    z ∈ closedBall (0 : ℂ) 5 ∧ z ∈ ball (-1 : ℂ) 3 ∧ z ≠ 1 := by
  obtain ⟨h1, h2⟩ := hz
  rw [abs_lt] at h1 h2
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
      rcases abs_cases z.re with h' | h' <;> rcases abs_cases z.im with h'' | h'' <;> linarith)
  · rw [mem_ball, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      add_zero]
    rcases abs_cases (z.re + 1) with h' | h' <;> rcases abs_cases z.im with h'' | h'' <;> linarith
  · rw [h] at h1
    simp at h1
    linarith [h1.2]

namespace IsFingerPair

variable {hp : IsPlacedPair hf K U e} {θ θ' r : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier}
  {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- The arc in the side. -/
theorem isArcIn (hm : IsFingerPair hp θ θ' r ψ h) : IsArcIn K U θ θ' :=
  hp.placed.isArcIn hm.lt hm.left hm.right hm.mem

/-- The chart with the rectangle of the column. -/
theorem thinChart (hm : IsFingerPair hp θ θ' r ψ h) : IsFingerChart K U e χ θ θ' (r / 4) ψ :=
  hm.chart.mono (by linarith [hm.chart.r_pos]) (by linarith [hm.chart.r_pos])

/-- Off the footprint the surface is not moved. -/
theorem apply_eq (hm : IsFingerPair hp θ θ' r ψ h) {x : E.Surface}
    (hx : x ∉ χ '' footprint (r / 4)) : h (e x) = e x :=
  not_not.1 fun hne => hx (hm.thinChart.mem_footprint hm.push hp.placed.isEmbedding.injective
    hp.placed.mem_closure_diff hne)

/-- The footprint misses what the free disc avoids and the point `χ 1`. -/
theorem footprint_disjoint (hm : IsFingerPair hp θ θ' r ψ h) {x : E.Surface}
    (hx : x ∈ obstacles E y q ∪ {χ 1}) : x ∉ χ '' footprint (r / 4) := by
  rintro ⟨z, hz, rfl⟩
  obtain ⟨h5, -, h1⟩ := footprint_bounds hm.thinChart.r_le hz
  rcases hx with hx | hx
  · exact disjoint_left.1 hp.clear (mem_image_of_mem χ h5) hx
  · exact h1 (hp.injOn h5 (by simp) hx)

/-- The two ends of the small arc are in the chart. -/
theorem ends_mem_range (hm : IsFingerPair hp θ θ' r ψ h) :
    e (χ (-1)) ∈ range ψ ∧ e (χ 0) ∈ range ψ := by
  obtain ⟨a, ha, -⟩ := hm.chart.arc θ (left_mem_Icc.2 hm.lt.le)
  obtain ⟨b, hb, -⟩ := hm.chart.arc θ' (right_mem_Icc.2 hm.lt.le)
  exact ⟨⟨a, ha.trans hm.left⟩, ⟨b, hb.trans hm.right⟩⟩

/-- A point of the knot in the closed side and in the chart is on the small arc. -/
theorem mem_arc (hm : IsFingerPair hp θ θ' r ψ h) {s : ℝ} (hs : K (Circle.exp s) ∈ closure U)
    (hr : K (Circle.exp s) ∈ range ψ) :
    ∃ u ∈ Icc θ θ', K (Circle.exp u) = K (Circle.exp s) := by
  obtain ⟨p, hp'⟩ := hr
  obtain ⟨-, -, -, u, hu, hue⟩ := hm.chart.only_arc p
    ((hm.chart.mem_closure_iff p).1 (hp' ▸ hs)) (hp' ▸ mem_range_self _)
  exact ⟨u, hu, hue.trans hp'⟩

/-- The other marks are off the chart. -/
theorem mark_notMem_range (hm : IsFingerPair hp θ θ' r ψ h) {x : E.Surface}
    (hx : e x ∈ range K) (h0 : x ≠ χ 0) (h1 : x ≠ χ (-1)) : e x ∉ range ψ := by
  intro hr
  obtain ⟨u', hu'⟩ := hx
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u'
  obtain ⟨u, hu, hue⟩ := hm.mem_arc (hu' ▸ (hp.placed.mem_closure_diff x).1) (hu' ▸ hr)
  rw [hu'] at hue
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu''
  · exact h1 (hp.placed.isEmbedding.injective (hue.symm.trans hm.left))
  · exact h0 (hp.placed.isEmbedding.injective (hue.symm.trans hm.right))
  · exact (hp.placed.mem_closure_diff x).2 (hue ▸ hm.mem u hu'')

/-- The points of another arc in the side are off the chart. -/
theorem arc_notMem_range (hm : IsFingerPair hp θ θ' r ψ h) {φ φ' : ℝ} (harc : IsArcIn K U φ φ')
    (hne : K (Circle.exp φ') ≠ e (χ 0)) {s : ℝ} (hs : s ∈ Ioo φ φ') :
    K (Circle.exp s) ∉ range ψ := fun hr => by
  obtain ⟨u, hu, hue⟩ := hm.mem_arc (subset_closure (harc.2.1 s hs)) hr
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
  · exact hm.isArcIn.2.2.1 (hue ▸ harc.2.1 s hs)
  · exact hm.isArcIn.2.2.2 (hue ▸ harc.2.1 s hs)
  · obtain ⟨m, -, hm'⟩ := hm.isArcIn.eq_turn_of_meet hm.isEmbedding.injective harc hu' hs hue.symm
    exact hne (by rw [hm', IsArcIn.apply_add_turn K, hm.right])

/-- The push fixes the points off the chart. -/
theorem apply_of_notMem (hm : IsFingerPair hp θ θ' r ψ h) {p : M.carrier} (hp : p ∉ range ψ) :
    h p = p :=
  let ⟨_, _, _, hfix⟩ := hm.push.exists_support
  hfix p fun hp' => hp (image_subset_range _ _ hp')

/-- The pushed side is smaller. -/
theorem image_subset (hm : IsFingerPair hp θ θ' r ψ h) : h '' U ⊆ U :=
  hm.thinChart.image_subset hm.push

/-- **The marks that remain.** -/
theorem inter_frontier_eq (hm : IsFingerPair hp θ θ' r ψ h) :
    range K ∩ frontier (h '' U) = (h ∘ e) '' (range E.w ∪ insert (χ 1) (y \ {q})) := by
  have hfr : frontier (h '' U) = range (h ∘ e) := by
    rw [range_comp, hp.placed.range_eq]
    exact (h.toHomeomorph.image_frontier U).symm
  ext p
  constructor
  · rintro ⟨hpK, hpf⟩
    rw [hfr] at hpf
    obtain ⟨x, rfl⟩ := hpf
    obtain ⟨-, hr⟩ := (hm.thinChart.mem_image_closure_iff hm.push hpK).1
      (mem_image_of_mem h (hp.placed.mem_closure_diff x).1)
    have hfix : h (e x) = e x := h.injective (hm.apply_of_notMem hr)
    have hxK : e x ∈ range K := hfix ▸ hpK
    have hxr : e x ∉ range ψ := hfix ▸ hr
    refine ⟨x, ?_, rfl⟩
    rcases hp.placed.mark_of_mem_range hxK with hw | (h' | h') | hy
    · rw [hf.range_w] at hw
      rcases hw with h' | hw
      · exact absurd (h' ▸ hm.ends_mem_range.2) hxr
      · exact Or.inl hw
    · exact Or.inr (Or.inl h')
    · exact absurd (h' ▸ hm.ends_mem_range.1) hxr
    · exact Or.inr (Or.inr hy)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, hfr ▸ mem_range_self x⟩
    have hobs : x ∈ obstacles E y q ∪ {χ 1} := by
      rcases hx with hw | h' | hy
      exacts [Or.inl (Or.inl (Or.inr hw)), Or.inr h', Or.inl (Or.inr hy)]
    rw [comp_apply, hm.apply_eq (hm.footprint_disjoint hobs)]
    refine hp.placed.mark_mem_range ?_
    rcases hx with hw | h' | hy
    exacts [Or.inl (hf.range_w ▸ mem_insert_of_mem _ hw), Or.inr (Or.inl (Or.inl h')),
      Or.inr (Or.inr hy)]

/-- A remaining mark stays and is off the chart. -/
theorem mark_fixed (hm : IsFingerPair hp θ θ' r ψ h) {x : E.Surface}
    (hx : x ∈ range E.w ∪ insert (χ 1) (y \ {q})) :
    h (e x) = e x ∧ e x ∈ range K ∧ e x ∉ range ψ := by
  have hK := (hm.inter_frontier_eq.ge (mem_image_of_mem _ hx)).1
  rw [comp_apply] at hK
  have hobs : x ∈ obstacles E y q ∪ {χ 1} := by
    rcases hx with hw | h' | hy
    exacts [Or.inl (Or.inl (Or.inr hw)), Or.inr h', Or.inl (Or.inr hy)]
  have hfix := hm.apply_eq (hm.footprint_disjoint hobs)
  rw [hfix] at hK
  refine ⟨hfix, hK, hm.mark_notMem_range hK (fun he => ?_) fun he => ?_⟩
  · rcases hobs with ho | ho
    · exact disjoint_left.1 hp.clear (mem_image_of_mem χ (by simp)) (he ▸ ho)
    · exact absurd (hp.injOn (by simp) (by simp) (he.symm.trans ho)) (by norm_num)
  · rcases hobs with ho | ho
    · exact disjoint_left.1 hp.clear (mem_image_of_mem χ (by simp)) (he ▸ ho)
    · exact absurd (hp.injOn (by simp) (by simp) (he.symm.trans ho)) (by norm_num)

/-- Near a remaining mark nothing changes. -/
theorem eventually_eq (hm : IsFingerPair hp θ θ' r ψ h) {x : E.Surface}
    (hx : x ∈ range E.w ∪ insert (χ 1) (y \ {q})) :
    ∀ᶠ p in 𝓝 (e x), (p ∈ h '' U ↔ p ∈ U) ∧ (p ∈ closure (h '' U) ↔ p ∈ closure U) := by
  obtain ⟨C, hC, -, hfix⟩ := hm.push.exists_support
  have hnot : e x ∉ ψ '' C := fun hm' => (hm.mark_fixed hx).2.2 (image_subset_range _ _ hm')
  filter_upwards [(hC.image hm.chart.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hnot]
    with p hp'
  have hi : h '' closure U = closure (h '' U) := h.toHomeomorph.image_closure U
  rw [← hi]
  constructor <;> (conv_lhs => rw [← hfix p hp']) <;> exact h.injective.mem_set_image

/-- The pushed set is a side. -/
theorem isSide (hm : IsFingerPair hp θ θ' r ψ h) : IsSide (h '' U) :=
  let ⟨N, hN⟩ := hp.placed.isSide
  ⟨N, Relation.ReflTransGen.trans hN (hm.push.movable U)⟩

/-- **The diagram without the pair is placed at the pushed side**, off the knot. -/
theorem isPlaced (hm : IsFingerPair hp θ θ' r ψ h) : IsPlaced E (range K) (h '' U) (h ∘ e) := by
  have hP : IsPlaced E ∅ U e :=
    { isEmbedding := hp.placed.isEmbedding
      contMDiff := hp.placed.contMDiff
      injective_mfderiv := hp.placed.injective_mfderiv
      range_eq := hp.placed.range_eq
      oriented := hp.placed.oriented
      lower_null := fun i => by
        obtain ⟨F, hF, hFu⟩ := hp.placed.lower_null i.succ
        exact ⟨F, hF.trans (sdiff_subset_sdiff_right (empty_subset _)),
          fun ζ u hu => by simpa using hFu ζ u hu⟩
      upper_null := fun i => by
        obtain ⟨F, hF, hFu⟩ := hp.placed.upper_null i.succ
        exact ⟨F, hF.trans (sdiff_subset_sdiff_right (empty_subset _)),
          fun ζ u hu => by simpa using hFu ζ u hu⟩ }
  obtain ⟨φ, X, -, hφ, he⟩ := hm.push.exists_flow
  have hi := IsPlaced.image hφ (image_empty _) hP
  rw [← he] at hi
  refine { hi with lower_null := fun i => ?_, upper_null := fun i => ?_ }
  · obtain ⟨F, hF, hFu⟩ := hp.placed.lower_null i.succ
    refine ⟨⟨h ∘ F, h.continuous.comp F.continuous⟩, ?_,
      fun ζ u hu => congrArg h ((hFu ζ u hu).trans (by simp))⟩
    rintro - ⟨ζ, rfl⟩
    obtain ⟨hc, hn⟩ := hF (mem_range_self ζ)
    refine ⟨?_, hm.thinChart.apply_notMem_range hm.push hc hn⟩
    rw [show closure (h '' U) = h '' closure U from (h.toHomeomorph.image_closure U).symm]
    exact mem_image_of_mem h hc
  · obtain ⟨F, hF, hFu⟩ := hp.placed.upper_null i.succ
    refine ⟨F, hF.trans (sdiff_subset_sdiff_left (compl_subset_compl.2 hm.image_subset)),
      fun ζ u hu => ?_⟩
    rw [comp_apply, hm.apply_eq (hm.footprint_disjoint
      (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩))))))]
    simpa using hFu ζ u hu

end IsFingerPair

end FloerAnalysis.BP

end
