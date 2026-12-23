/-
Orbits of a side flow leave the side or tend to zeros; discs at the zeros.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox

/-!
# Exits of a side flow

An orbit that stays in the side forwards tends to a zero and does not touch the edge again.  So a
point on no disc into a zero leaves in finite time.  Near a zero of index one the set out of it is
a plane of a linear chart, and the orbits of the points off the plane leave backwards.

## Main results

* `Canon.Sutured.SideFlow.exists_neg_forward`, `Canon.Sutured.SideFlow.exists_neg_backward`
* `Canon.Sutured.SideFlow.exists_low_box`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SideFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N}
  {h s : N → ℝ} (F : SideFlow o h s) {φ : ℝ → N → N}

omit [CompactSpace N] [T2Space N] in
/-- The height does not decrease along the field inside the side. -/
theorem rate_height_nonneg {x : N} (hx : 0 ≤ h x) : 0 ≤ rateAlong F.field F.height x := by
  by_cases h0 : F.field x = 0
  · simp only [rateAlong, h0]
    exact le_of_eq ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.height x).map_zero).symm
  · exact (F.increases x hx h0).le

omit [CompactSpace N] [T2Space N] in
/-- Along an orbit segment in the side the height is monotone. -/
theorem monotoneOn_height (hφ : IsFlowOf φ F.field) {x : N} {S : Set ℝ} (hS : Convex ℝ S)
    (hin : ∀ t ∈ S, 0 ≤ h (φ t x)) : MonotoneOn (fun t => F.height (φ t x)) S :=
  monotoneOn_of_hasDerivWithinAt_nonneg hS
    (fun t _ => (hφ.hasDerivAt_comp (F.contMDiff_height.mdifferentiable (by simp)) x
      t).continuousAt.continuousWithinAt)
    (fun t _ => (hφ.hasDerivAt_comp (F.contMDiff_height.mdifferentiable (by simp)) x
      t).hasDerivWithinAt)
    fun t ht => F.rate_height_nonneg (hin t (interior_subset ht))

omit [CompactSpace N] [T2Space N] in
/-- An orbit that stays in the side forwards is in the open side at later times. -/
theorem pos_of_nonneg (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hφ : IsFlowOf φ F.field) {x : N} (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ h (φ t x)) {t : ℝ}
    (ht : 0 < t) : 0 < h (φ t x) := by
  refine lt_of_le_of_ne (hnn t ht.le) fun h0 => ?_
  set q := φ t x
  have hd := hφ.hasDerivAt_comp (f := h) (hh.contMDiff.mdifferentiable (by simp)) x t
  have hmin : IsLocalMin (fun u => h (φ u x)) t := by
    filter_upwards [eventually_ge_nhds ht] with u hu
    exact h0.symm.trans_le (hnn u hu)
  have hz : rateAlong F.field h q = 0 := hmin.hasDerivAt_eq_zero hd
  obtain ⟨c, hc, hr⟩ := F.rate_edge
  have hsq : s q = 0 := by
    have h2 := (hr q h0.symm).2.symm.trans hz
    exact (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left (hr q h0.symm).1.ne'
  obtain ⟨u, hu, hut⟩ := ((eventually_neg_of_touch F.contMDiff_field hφ hh.contMDiff hs h0.symm
    hsq (hh.regular q h0.symm) hc.continuousAt hr (F.rate_sign q h0.symm hsq)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (neg_lt_zero.2 ht)))).exists
  rw [← hφ.map_add] at hu
  exact absurd (hnn (u + t) (by linarith)) hu.not_ge

/-- An orbit that stays in the side forwards tends to one of the zeros. -/
theorem exists_tendsto_forward (hh : Chartwise.IsCompactSide h) (hφ : IsFlowOf φ F.field) {x : N}
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ h (φ t x)) :
    ∃ p ∈ range F.low ∪ range F.high, Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  set C := range F.low ∪ range F.high
  have hC : C.Finite := (finite_range _).union (finite_range _)
  have hc : Continuous fun t => φ t x :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  set g : ℝ → ℝ := fun t => F.height (φ (max t 0) x)
  have hm : Monotone g := fun a b hab =>
    F.monotoneOn_height hφ (convex_Ici 0) hnn (mem_Ici.2 (le_max_right a 0))
      (mem_Ici.2 (le_max_right b 0))
      (max_le_max_right 0 hab)
  have hbdd : BddAbove (range g) := (isCompact_range F.contMDiff_height.continuous).bddAbove.mono
    (range_comp_subset_range (fun t => φ (max t 0) x) F.height)
  have hL : Tendsto (fun t => F.height (φ t x)) atTop (𝓝 (⨆ t, g t)) :=
    (tendsto_atTop_ciSup hm hbdd).congr'
      ((eventually_ge_atTop 0).mono fun t ht => by simp [g, max_eq_left ht])
  set L := ⨆ t, g t
  have cluster : ∀ z, MapClusterPt z atTop (fun t => φ t x) → z ∈ C := by
    intro z hz
    have hval : ∀ u ≥ (0 : ℝ), 0 ≤ h (φ u z) ∧ F.height (φ u z) = L := by
      intro u hu
      have hcu : Continuous fun w => φ u w :=
        hφ.continuous.comp (continuous_const.prodMk continuous_id)
      have h1 : MapClusterPt (φ u z) atTop (fun t => φ (u + t) x) := by
        simp only [hφ.map_add]
        exact hz.continuousAt_comp hcu.continuousAt
      refine ⟨?_, ?_⟩
      · refine (isClosed_le continuous_const hh.contMDiff.continuous).mem_of_mapClusterPt h1 ?_
        exact (eventually_ge_atTop 0).mono fun t ht => hnn _ (add_nonneg hu ht)
      · have h2 := h1.continuousAt_comp (f := F.height) F.contMDiff_height.continuous.continuousAt
        exact eq_of_nhds_neBot
          (ClusterPt.mono h2 (hL.comp (tendsto_atTop_add_const_left _ u tendsto_id)))
    have h0 : 0 ≤ h z := by simpa [hφ.map_zero] using (hval 0 le_rfl).1
    refine F.zeros z h0 ?_
    by_contra hne
    have hd := (hφ.hasDerivAt_comp (F.contMDiff_height.mdifferentiable (by simp)) z 0
      ).tendsto_slope_zero_right
    have hpos : 0 < rateAlong F.field F.height z := F.increases z h0 hne
    rw [hφ.map_zero] at hd
    obtain ⟨u, hu, hu0⟩ := ((hd.eventually (eventually_gt_nhds hpos)).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    rw [zero_add, (hval u (le_of_lt hu0)).2,
      show F.height z = L by simpa [hφ.map_zero] using (hval 0 le_rfl).2, sub_self, smul_zero] at hu
    exact lt_irrefl _ hu
  obtain ⟨V, hV, hdisj⟩ := hC.t2_separation
  have hU : IsOpen (⋃ p ∈ C, V p) := isOpen_biUnion fun p _ => (hV p).2
  have hev : ∀ᶠ t in atTop, φ t x ∈ ⋃ p ∈ C, V p := by
    by_contra hne
    have : (map (fun t => φ t x) atTop ⊓ 𝓟 (⋃ p ∈ C, V p)ᶜ).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨t, ht, htU⟩ := ((not_eventually.1 hne).and_eventually
        (mem_map.1 hU)).exists
      exact ⟨_, htU, ht⟩
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace
      (map (fun t => φ t x) atTop ⊓ 𝓟 (⋃ p ∈ C, V p)ᶜ)
    refine hU.isClosed_compl.closure_subset (mem_closure_iff_clusterPt.2
      (hz.mono inf_le_right)) (mem_biUnion (cluster z (hz.mono inf_le_left)) (hV z).1)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨p, hp, hpT⟩ := mem_iUnion₂.1 (hT T le_rfl)
  have hin : ∀ t, T ≤ t → φ t x ∈ V p := by
    intro t ht
    have hconn := isPreconnected_Ici.image _ hc.continuousOn (s := Ici T)
    have hsub : (fun t => φ t x) '' Ici T ⊆ V p ∪ ⋃ q ∈ C \ {p}, V q := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨q, hq, huq⟩ := mem_iUnion₂.1 (hT u hu)
      by_cases hqp : q = p
      · exact Or.inl (hqp ▸ huq)
      · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ huq)
    have hd : Disjoint (V p) (⋃ q ∈ C \ {p}, V q) := by
      simp only [disjoint_iUnion_right]
      exact fun q hq => hdisj hp hq.1 (fun e => hq.2 e.symm)
    exact hconn.subset_left_of_subset_union (hV p).2
      (isOpen_biUnion fun q _ => (hV q).2) hd hsub ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl), hpT⟩
      (mem_image_of_mem _ (mem_Ici.2 ht))
  refine ⟨p, hp, tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_⟩
  have hzC := cluster z hz
  by_contra hzp
  obtain ⟨t, ht, ht'⟩ := ((mapClusterPt_iff_frequently.1 hz (V z) ((hV z).2.mem_nhds (hV z).1))
    |>.and_eventually (eventually_ge_atTop T)).exists
  exact (hdisj hzC hp hzp).notMem_of_mem_left ht (hin t ht')

/-- A point of the open side in no set into a zero leaves the side forwards. -/
theorem exists_neg_forward (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) {x : N} (hx : 0 < h x)
    (hlow : ∀ k, x ∉ stableIn h F.field (F.low k))
    (hhigh : ∀ j, x ∉ stableIn h F.field (F.high j)) : ∃ t, 0 < t ∧ h (φ t x) < 0 := by
  by_contra! hnn
  have hnn' : ∀ t ≥ (0 : ℝ), 0 ≤ h (φ t x) := fun t ht => by
    rcases ht.lt_or_eq with hlt | rfl
    · exact hnn t hlt
    · rw [hφ.map_zero]; exact hx.le
  have hpos : ∀ t ≥ (0 : ℝ), 0 < h (φ t x) := fun t ht => by
    rcases ht.lt_or_eq with hlt | rfl
    · exact F.pos_of_nonneg hh hs hφ hnn' hlt
    · rwa [hφ.map_zero]
  obtain ⟨p, ⟨k, rfl⟩ | ⟨j, rfl⟩, hp⟩ := F.exists_tendsto_forward hh hφ hnn'
  · exact hlow k ((mem_stableIn_iff F.contMDiff_field hφ).2 ⟨hpos, hp⟩)
  · exact hhigh j ((mem_stableIn_iff F.contMDiff_field hφ).2 ⟨hpos, hp⟩)

/-- A point of the open side in no set out of a zero leaves the side backwards. -/
theorem exists_neg_backward (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field) {x : N} (hx : 0 < h x)
    (hlow : ∀ k, x ∉ unstableIn h F.field (F.low k))
    (hhigh : ∀ j, x ∉ unstableIn h F.field (F.high j)) : ∃ t, t < 0 ∧ h (φ t x) < 0 := by
  obtain ⟨t, ht, hneg⟩ := (F.reverse (hs.mdifferentiable (by simp))).exists_neg_forward hh hs.neg
    hφ.reverse hx (fun k => by simp only [reverse, stableIn_neg]; exact hhigh k)
    fun j => by simp only [reverse, stableIn_neg]; exact hlow j
  exact ⟨-t, neg_lt_zero.2 ht, hneg⟩

omit [CompactSpace N] in
/-- Along a segment in the open side an orbit stays in the set out of a point. -/
theorem flow_mem_unstableIn_iff (hφ : IsFlowOf φ F.field) {x r : N} {t : ℝ}
    (hseg : ∀ u ∈ uIcc 0 t, 0 < h (φ u x)) :
    φ t x ∈ unstableIn h F.field r ↔ x ∈ unstableIn h F.field r :=
  Canon.Sutured.flow_mem_unstableIn_iff F.contMDiff_field hφ hseg

omit [CompactSpace N] in
/-- Along a segment in the open side an orbit stays in the set into a point. -/
theorem flow_mem_stableIn_iff (hφ : IsFlowOf φ F.field) {x r : N} {t : ℝ}
    (hseg : ∀ u ∈ uIcc 0 t, 0 < h (φ u x)) :
    φ t x ∈ stableIn h F.field r ↔ x ∈ stableIn h F.field r :=
  Canon.Sutured.flow_mem_stableIn_iff F.contMDiff_field hφ hseg

omit [CompactSpace N] [T2Space N] in
/-- A segment in the open side stays there for nearby points. -/
theorem eventually_segment_pos (hh : Continuous h) (hφ : IsFlowOf φ F.field) {x : N} {t : ℝ}
    (hseg : ∀ u ∈ uIcc 0 t, 0 < h (φ u x)) :
    ∀ᶠ y in 𝓝 x, ∀ u ∈ uIcc 0 t, 0 < h (φ u y) :=
  isCompact_uIcc.eventually_forall_of_forall_eventually fun u hu => by
    have hc : Continuous fun p : N × ℝ => h (φ p.2 p.1) :=
      hh.comp (hφ.continuous.comp (continuous_snd.prodMk continuous_fst))
    exact hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hseg u hu))

omit [CompactSpace N] in
/-- An orbit from a zero of index one to a zero of index one is that zero alone. -/
theorem notMem_stableIn_low (hφ : IsFlowOf φ F.field) {x : N} {i : Fin F.size}
    (hx : x ∈ unstableIn h F.field (F.low i)) (hne : x ≠ F.low i) (k : Fin F.size) :
    x ∉ stableIn h F.field (F.low k) := by
  intro hx'
  obtain rfl : k = i := by
    by_contra hki
    exact disjoint_left.1 (F.no_low_low i k (Ne.symm hki)) hx hx'
  obtain ⟨hn, hln⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hx
  obtain ⟨hp, hlp⟩ := (mem_stableIn_iff F.contMDiff_field hφ).1 hx'
  have hall : ∀ t, 0 ≤ h (φ t x) := fun t =>
    (le_total t 0).elim (fun ht => (hn t ht).le) fun ht => (hp t ht).le
  have hm : Monotone fun t => F.height (φ t x) :=
    monotoneOn_univ.1 (F.monotoneOn_height hφ convex_univ fun t _ => hall t)
  have hL := (F.contMDiff_height.continuous.tendsto (F.low k)).comp hln
  have hR := (F.contMDiff_height.continuous.tendsto (F.low k)).comp hlp
  have hconst : (fun t => F.height (φ t x)) = fun _ => F.height (F.low k) :=
    funext fun t => le_antisymm (hm.ge_of_tendsto hR t) (hm.le_of_tendsto hL t)
  have hd := hφ.hasDerivAt_comp (F.contMDiff_height.mdifferentiable (by simp)) x 0
  rw [hconst, hφ.map_zero] at hd
  have h0 : F.field x = 0 := by
    by_contra hf
    exact (F.increases x (by simpa [hφ.map_zero] using hall 0) hf).ne
      ((hasDerivAt_const (0 : ℝ) (F.height (F.low k))).unique hd)
  exact hne (tendsto_nhds_unique ((mem_unstableIn_iff F.contMDiff_field hφ).1
    (mem_unstableIn_self (by simpa [hφ.map_zero] using hn 0 le_rfl) h0).1).2 hln)

/-- **The set out of a zero of index one near it**: a linear chart with a ball in which it is the
plane of the first coordinate, and off that plane no orbit stays in the side backwards. -/
theorem exists_low_box (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hφ : IsFlowOf φ F.field) (i : Fin F.size) :
    ∃ (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ),
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N ∧ F.low i ∈ e.source ∧ e (F.low i) = 0 ∧ 0 < ρ ∧
      Metric.ball 0 ρ ⊆ e.target ∧
      ∀ x ∈ e.source, e x ∈ Metric.ball 0 ρ → 0 < h x ∧
        ((e x 0 = 0 ∧ x ∈ unstableIn h F.field (F.low i) ∧
            ∀ r, x ∈ unstableIn h F.field r → r = F.low i) ∨
          (e x 0 ≠ 0 ∧ ∀ r, x ∉ unstableIn h F.field r)) := by
  set p := F.low i
  obtain ⟨hp0, hlin, hpneg⟩ := F.low_zero i
  obtain ⟨χ, hc⟩ := hlin.exists_chart
  have hs3 : ∀ l : Fin 3, morseSign 1 l = if l = 0 then -1 else 1 := fun l => by
    fin_cases l <;> simp [morseSign]
  -- a cube over which the side is open and the height negative
  have hU : χ.target ∩ χ.symm ⁻¹' ({x | 0 < h x} ∩ {x | F.height x < 0}) ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    refine (χ.isOpen_inter_preimage_symm ((isOpen_lt continuous_const hh.contMDiff.continuous).inter
      (isOpen_lt F.contMDiff_height.continuous continuous_const))).mem_nhds ?_
    rw [← hc.map_center]
    exact ⟨χ.map_source hc.mem_source, by
      simpa [χ.left_inv hc.mem_source] using And.intro hp0 hpneg⟩
  obtain ⟨r, hr0, hrU⟩ := exists_coordBox_subset hU
  have hr : coordBox r ⊆ χ.target := fun y hy => (hrU hy).1
  have hside : ∀ {y}, y ∈ coordBox r → 0 < h (χ.symm y) ∧ F.height (χ.symm y) < 0 :=
    fun hy => (hrU hy).2
  -- points of the branches leave the side backwards
  have hbranch : ∀ a : ℝ, |a| = r → ∃ T < 0, h (φ T (χ.symm (EuclideanSpace.single 0 a))) < 0 := by
    intro a ha
    set y := EuclideanSpace.single (0 : Fin 3) a
    have hy : y ∈ coordBox r := fun l => by
      by_cases hl : l = 0 <;> simp [y, hl, ha, hr0.le]
    have hst : χ.symm y ∈ stableIn h F.field p := by
      rw [mem_stableIn_iff F.contMDiff_field hφ]
      have hmem : ∀ t ≥ (0 : ℝ), linFlow 1 t y ∈ coordBox r := fun t ht l => by
        rw [linFlow_apply, hs3]
        by_cases hl : l = 0
        · subst hl
          rw [if_pos rfl, abs_mul, Real.abs_exp]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
            |>.trans (hy 0)
        · simp [y, hl, hr0.le]
      refine ⟨fun t ht => ?_, ?_⟩
      · rw [hc.flow_symm hφ F.contMDiff_field hr hy (hmem t ht)]
        exact (hside (hmem t ht)).1
      · refine (hc.tendsto_atTop_iff hφ F.contMDiff_field hr0 hr).2 ⟨0, ?_⟩
        rw [hφ.map_zero, χ.right_inv (hr hy)]
        exact ⟨χ.map_target (hr hy), hy, fun l hl => by
          have : l ≠ 0 := fun e => by rw [hs3, if_pos e] at hl; norm_num at hl
          simp [y, this]⟩
    obtain ⟨hy0, hyh⟩ := hside hy
    refine F.exists_neg_backward hh hs hφ hy0 (fun k hk => ?_) fun j hj => ?_
    · refine F.notMem_stableIn_low hφ hk (fun e => ?_) i hst
      obtain ⟨χ', hc'⟩ := (F.low_zero k).2.1.exists_chart
      have hk' : F.low k = p := tendsto_nhds_unique
        (tendsto_const_nhds.congr fun t => (hc'.flow_center hφ F.contMDiff_field t).symm)
        (((mem_stableIn_iff F.contMDiff_field hφ).1 (e ▸ hst)).2)
      have h1 : y = 0 := by rw [← χ.right_inv (hr hy), e, hk', hc.map_center]
      have h2 : a = 0 := by simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h1
      rw [h2, abs_zero] at ha
      exact hr0.ne ha
    · obtain ⟨hp, hl⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hj
      obtain ⟨t, ht, htj⟩ := ((eventually_le_atBot (0 : ℝ)).and
        (((F.contMDiff_height.continuous.tendsto _).comp hl).eventually
          (eventually_gt_nhds (F.high_zero j).2.2))).exists
      have := F.monotoneOn_height hφ (convex_Iic 0) (fun u hu => (hp u hu).le)
        (mem_Iic.2 ht) (mem_Iic.2 le_rfl) ht
      simp only [hφ.map_zero] at this
      change 0 < F.height (φ t (χ.symm y)) at htj
      linarith
  obtain ⟨Tp, hTp, hnp⟩ := hbranch r (abs_of_pos hr0)
  obtain ⟨Tm, hTm, hnm⟩ := hbranch (-r) (by rw [abs_neg, abs_of_pos hr0])
  have hnear : ∀ {a T : ℝ}, |a| = r → h (φ T (χ.symm (EuclideanSpace.single 0 a))) < 0 →
      ∀ᶠ y in 𝓝 (EuclideanSpace.single (0 : Fin 3) a), h (φ T (χ.symm y)) < 0 := by
    intro a T ha hneg
    have hmem : EuclideanSpace.single (0 : Fin 3) a ∈ χ.target :=
      hr fun l => by by_cases hl : l = 0 <;> simp [hl, ha, hr0.le]
    have hc1 : Continuous fun w => h (φ T w) :=
      hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    exact (hc1.continuousAt.comp (χ.continuousAt_symm hmem)).preimage_mem_nhds (Iio_mem_nhds hneg)
  obtain ⟨δp, hδp, hp'⟩ := Metric.eventually_nhds_iff.1 (hnear (abs_of_pos hr0) hnp)
  obtain ⟨δm, hδm, hm'⟩ :=
    Metric.eventually_nhds_iff.1 (hnear (by rw [abs_neg, abs_of_pos hr0]) hnm)
  set ρ := min r (min δp δm / 3)
  have hρ : 0 < ρ := lt_min hr0 (by positivity)
  have hball : ∀ {y : EuclideanSpace ℝ (Fin 3)}, y ∈ Metric.ball 0 ρ → ∀ l, |y l| < ρ :=
    fun {y} hy l => ((Real.norm_eq_abs (y l)).symm.trans_le (PiLp.norm_apply_le y l)).trans_lt
      (mem_ball_zero_iff.1 hy)
  have hbox : ∀ {y : EuclideanSpace ℝ (Fin 3)}, y ∈ Metric.ball 0 ρ → y ∈ coordBox r :=
    fun hy l => (hball hy l).le.trans (min_le_left _ _)
  refine ⟨χ, ρ, hc.mem_atlas, hc.mem_source, hc.map_center, hρ, fun y hy => hr (hbox hy),
    fun x hx hxb => ?_⟩
  have hy := hbox hxb
  have hxh : 0 < h x := by have := (hside hy).1; rwa [χ.left_inv hx] at this
  refine ⟨hxh, ?_⟩
  set y := χ x
  by_cases h0 : y 0 = 0
  · refine Or.inl ⟨h0, ?_⟩
    have hmem : ∀ t ≤ (0 : ℝ), linFlow 1 t y ∈ coordBox r := fun t ht l => by
      rw [linFlow_apply, hs3]
      by_cases hl : l = 0
      · simp [hl, h0, hr0.le]
      · rw [if_neg hl, abs_mul, Real.abs_exp]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.2 (by linarith))).trans (hy l)
    have hu : x ∈ unstableIn h F.field p := by
      rw [mem_unstableIn_iff F.contMDiff_field hφ]
      refine ⟨fun t ht => ?_, (hc.tendsto_atBot_iff hφ F.contMDiff_field hr0 hr).2 ⟨0, ?_⟩⟩
      · rw [hc.flow_eq hφ F.contMDiff_field hr hx hy (hmem t ht)]
        exact (hside (hmem t ht)).1
      · rw [hφ.map_zero]
        exact ⟨hx, hy, fun l hl => by
          have : l = 0 := by by_contra e; rw [hs3, if_neg e] at hl; norm_num at hl
          rw [this]; exact h0⟩
    exact ⟨hu, fun q hq => tendsto_nhds_unique ((mem_unstableIn_iff F.contMDiff_field hφ).1 hq).2
      ((mem_unstableIn_iff F.contMDiff_field hφ).1 hu).2⟩
  · refine Or.inr ⟨h0, fun q hq => ?_⟩
    have ha : |y 0| ≤ r := hy 0
    set t := Real.log (|y 0| / r)
    have het : Real.exp t = |y 0| / r := Real.exp_log (div_pos (abs_pos.2 h0) hr0)
    have ht0 : t ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hr0).2 ha)
    set z := linFlow 1 t y
    have hz0 : z 0 = if 0 < y 0 then r else -r := by
      simp only [z, linFlow_apply, hs3, if_pos, Real.exp_neg, neg_one_mul, het, inv_div]
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · rw [abs_of_neg hlt, if_neg hlt.not_gt]; field_simp
      · rw [abs_of_pos hgt, if_pos hgt]; field_simp
    have hzl : ∀ l : Fin 3, l ≠ 0 → |z l| < ρ := fun l hl => by
      simp only [z, linFlow_apply, hs3, if_neg hl, one_mul]
      rw [abs_mul, Real.abs_exp]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ht0)).trans_lt
        (hball hxb l)
    have hzbox : z ∈ coordBox r := fun l => by
      by_cases hl : l = 0
      · rw [hl, hz0]; split_ifs <;> simp [abs_of_pos hr0]
      · exact (hzl l hl).le.trans (min_le_left _ _)
    have hdist : ∀ a, z 0 = a → dist z (EuclideanSpace.single (0 : Fin 3) a) < min δp δm := by
      intro a ha
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hρ3 : 3 * ρ ≤ min δp δm := by
        have := min_le_right r (min δp δm / 3)
        linarith
      refine lt_of_le_of_lt (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
        (lt_of_lt_of_le (show 2 * ρ < 3 * ρ by linarith) hρ3)
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, PiLp.sub_apply]
      simp [ha]
      nlinarith [hzl 1 (by decide), hzl 2 (by decide), abs_nonneg (z 1), abs_nonneg (z 2),
        sq_abs (z 1), sq_abs (z 2)]
    obtain ⟨hqp, -⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hq
    have hfl : φ t x = χ.symm z := hc.flow_eq hφ F.contMDiff_field hr hx hy hzbox
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hneg := hm' ((hdist (-r) (by rw [hz0, if_neg hlt.not_gt])).trans_le (min_le_right _ _))
      rw [← hfl, ← hφ.map_add] at hneg
      exact absurd (hqp (Tm + t) (by linarith)) hneg.not_gt
    · have hneg := hp' ((hdist r (by rw [hz0, if_pos hgt])).trans_le (min_le_left _ _))
      rw [← hfl, ← hφ.map_add] at hneg
      exact absurd (hqp (Tp + t) (by linarith)) hneg.not_gt

end Canon.Sutured.SideFlow
