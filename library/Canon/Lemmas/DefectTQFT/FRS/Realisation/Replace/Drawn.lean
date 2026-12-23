/-
Replacements are drawn along the second net.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Discs

/-!
# Replacements are drawn networks

## Main results

* `DefectTQFT.FRS.IsReplacement.isDrawnAlong`: a replacement is drawn along the net of the second
  network, with its division and discs.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

namespace IsReplacement

variable (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
include h

theorem planar : H.IsPlanarNearBoundary P (⋃ b, (P.zone b).openPart)ᶜ := by
  refine ⟨fun i p hp hr => ?_, fun r s hs hr => ?_, fun r s hs hr => ?_, fun r s hs hr hd => ?_,
    fun r s hs hr hd => ?_, fun r s hs hr hd => ?_⟩
  · rcases h.splice.coupon i with ⟨-, i₀, hc⟩ | ⟨-, i₀, hc⟩
    · rcases h.drawn.planar.coupon i₀ p hp (hc.plaque ▸ hr) with
        ⟨hf, hd⟩ | ⟨hf, x₀, hx₀, hcr, hy, hd⟩
      · exact Or.inl ⟨hc.isFanOrEdge hf, by rw [hc.plaque]; exact hd⟩
      · exact Or.inr ⟨hf.imp hc.isBoundaryFan hc.isBoundaryFieldCoupon, x₀, hx₀,
          hc.plaque.symm ▸ hcr, fun y e => hc.plaque.symm ▸ hy y (hc.kind ▸ e),
          by rw [hc.plaque]; exact hd⟩
    · rcases h.drawn'.planar.coupon i₀ p hp (hc.plaque ▸ hr) with
        ⟨hf, hd⟩ | ⟨hf, x₀, hx₀, hcr, hy, hd⟩
      · exact Or.inl ⟨hc.isFanOrEdge hf, by rw [hc.plaque]; exact hd⟩
      · exact Or.inr ⟨hf.imp hc.isBoundaryFan hc.isBoundaryFieldCoupon, x₀, hx₀,
          hc.plaque.symm ▸ hcr, fun y e => hc.plaque.symm ▸ hy y (hc.kind ▸ e),
          by rw [hc.plaque]; exact hd⟩
  · rcases h.source r hs with ⟨-, ρ, t, ht, -, hsame, -⟩ | ⟨-, ρ, t, ht, -, hsame, -⟩ <;>
      rw [hsame.1] at hr ⊢
    exacts [h.drawn.planar.slice ρ t ht hr, h.drawn'.planar.slice ρ t ht hr]
  · rcases h.source r hs with ⟨-, ρ, t, ht, -, hsame, -⟩ | ⟨-, ρ, t, ht, -, hsame, -⟩ <;>
      rw [hsame.1] at hr <;> rw [hsame.2.1]
    exacts [h.drawn.planar.framing ρ t ht hr, h.drawn'.planar.framing ρ t ht hr]
  · rcases h.source r hs with ⟨-, ρ, t, ht, hcol, hsame, -⟩ | ⟨-, ρ, t, ht, hcol, hsame, -⟩ <;>
      rw [hsame.1] at hr hd <;> rw [hcol]
    exacts [h.drawn.planar.inner ρ t ht hr hd, h.drawn'.planar.inner ρ t ht hr hd]
  · rcases h.source r hs with ⟨-, ρ, t, ht, hcol, hsame, hm, -⟩ |
      ⟨-, ρ, t, ht, hcol, hsame, hm, -⟩ <;> rw [hsame.1] at hr hd ⊢ <;> rw [hcol]
    exacts [(h.drawn.planar.line ρ t ht hr hd).imp hm.2 id,
      (h.drawn'.planar.line ρ t ht hr hd).imp hm.2 id]
  · rcases h.source r hs with ⟨-, ρ, t, ht, -, hsame, -, hleg, -⟩ |
      ⟨-, ρ, t, ht, -, hsame, -, hleg, -⟩ <;> rw [hsame.1] at hr hd ⊢
    · obtain ⟨b, hb, e⟩ := h.drawn.planar.outer ρ t ht hr hd
      exact ⟨b, (hleg b).2 hb, e⟩
    · obtain ⟨b, hb, e⟩ := h.drawn'.planar.outer ρ t ht hr hd
      exact ⟨b, (hleg b).2 hb, e⟩

theorem fragment (b : X.Bulk) :
    (∃! i, H.kind i = .bulkField b) ∧ (∃! i, H.kind i = .pair b) ∧
      ∀ i, (H.kind i = .pair b ∨ H.kind i = .bulkField b) →
        H.HasShape i ∧ H.plaque i '' RibbonGraphB.unitSquare ⊆ (P.zone b).openPart := by
  have hz : (P.zone b).openPart ⊆ (P.zone b).carrier := (P.zone b).openPart_subset_carrier
  have hne : ∀ N : Network X, ∀ i : Fin N.graph.coupons,
      (N.plaque i '' RibbonGraphB.unitSquare).Nonempty := fun N i =>
    ⟨_, mem_image_of_mem _ (show ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare by
      simp [RibbonGraphB.unitSquare])⟩
  have huniq : ∀ {N : Network X} {i j : Fin H.graph.coupons} {i₀ : Fin N.graph.coupons},
      Network.IsCopy H i N i₀ → Network.IsCopy H j N i₀ → i = j := fun {N i j i₀} h1 h2 => by
    have hm : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by simp [RibbonGraphB.unitSquare]
    exact (H.plaque_injective i j _ hm _ hm (by rw [h1.plaque, h2.plaque])).1
  rcases h.zone_cases b with ⟨-, hsub⟩ | ⟨-, hd⟩
  · obtain ⟨⟨f, hf, hfu⟩, ⟨g, hg, hgu⟩, hsh⟩ := h.drawn.fragment b
    have key : ∀ i, (H.kind i = .pair b ∨ H.kind i = .bulkField b) →
        ∃ i₀, Network.IsCopy H i K i₀ := by
      intro i hi
      rcases h.splice.coupon i with ⟨-, hc⟩ | ⟨hdis, i₀, hc⟩
      · exact hc
      · exfalso
        rw [hc.kind] at hi
        obtain ⟨y, hy⟩ := hne K' i₀
        exact disjoint_left.1 hdis (hc.plaque ▸ hy)
          (subset_closure (hsub (hz ((h.drawn'.fragment b).2.2 i₀ hi |>.2 hy))))
    obtain ⟨f', hf'⟩ := h.splice.coupon_in f
      ((hsh f (Or.inr hf)).2.trans (hz.trans hsub))
    obtain ⟨g', hg'⟩ := h.splice.coupon_in g
      ((hsh g (Or.inl hg)).2.trans (hz.trans hsub))
    refine ⟨⟨f', hf'.kind.trans hf, fun j hj => ?_⟩, ⟨g', hg'.kind.trans hg, fun j hj => ?_⟩,
      fun i hi => ?_⟩
    · obtain ⟨j₀, hc⟩ := key j (Or.inr hj)
      exact huniq hc (hfu j₀ (hc.kind.symm.trans hj) ▸ hf')
    · obtain ⟨j₀, hc⟩ := key j (Or.inl hj)
      exact huniq hc (hgu j₀ (hc.kind.symm.trans hj) ▸ hg')
    · obtain ⟨i₀, hc⟩ := key i hi
      rw [hc.kind] at hi
      exact ⟨hc.hasShape (hsh i₀ hi).1, hc.plaque ▸ (hsh i₀ hi).2⟩
  · obtain ⟨⟨f, hf, hfu⟩, ⟨g, hg, hgu⟩, hsh⟩ := h.drawn'.fragment b
    have key : ∀ i, (H.kind i = .pair b ∨ H.kind i = .bulkField b) →
        ∃ i₀, Network.IsCopy H i K' i₀ := by
      intro i hi
      rcases h.splice.coupon i with ⟨hin, i₀, hc⟩ | ⟨-, hc⟩
      · exfalso
        rw [hc.kind] at hi
        obtain ⟨y, hy⟩ := hne K i₀
        exact disjoint_left.1 hd (hz ((h.drawn.fragment b).2.2 i₀ hi |>.2 hy))
          (subset_closure (hin (hc.plaque ▸ hy)))
      · exact hc
    obtain ⟨f', hf'⟩ := h.splice.coupon_out f
      ((hd.mono_left hz).mono_left (hsh f (Or.inr hf)).2)
    obtain ⟨g', hg'⟩ := h.splice.coupon_out g
      ((hd.mono_left hz).mono_left (hsh g (Or.inl hg)).2)
    refine ⟨⟨f', hf'.kind.trans hf, fun j hj => ?_⟩, ⟨g', hg'.kind.trans hg, fun j hj => ?_⟩,
      fun i hi => ?_⟩
    · obtain ⟨j₀, hc⟩ := key j (Or.inr hj)
      exact huniq hc (hfu j₀ (hc.kind.symm.trans hj) ▸ hf')
    · obtain ⟨j₀, hc⟩ := key j (Or.inl hj)
      exact huniq hc (hgu j₀ (hc.kind.symm.trans hj) ▸ hg')
    · obtain ⟨i₀, hc⟩ := key i hi
      rw [hc.kind] at hi
      exact ⟨hc.hasShape (hsh i₀ hi).1, hc.plaque ▸ (hsh i₀ hi).2⟩

theorem zone_exit (b : X.Bulk) :
    (H.trace ∩ (P.zone b).rim).Subsingleton ∧ Net.CutsCleanly ∅ H.trace (P.zone b) := by
  have hrim : (P.zone b).rim ⊆ (P.zone b).carrier := (P.zone b).rim_subset_carrier
  rcases h.zone_cases b with ⟨-, hsub⟩ | ⟨-, hd⟩
  · have e : K.trace ∩ P.openReach c (disc q).openPart =
        H.trace ∩ P.openReach c (disc q).openPart :=
      Set.ext fun y => and_congr_left fun hy => (h.mem_trace_iff_of_mem hy).symm
    refine ⟨fun y hy z hz => (h.drawn.zone_exit b).1 ⟨?_, hy.2⟩ ⟨?_, hz.2⟩,
      (h.drawn.zone_exit b).2.congr h.isOpen_region (hrim.trans hsub) e⟩
    exacts [(h.mem_trace_iff_of_mem (hsub (hrim hy.2))).1 hy.1,
      (h.mem_trace_iff_of_mem (hsub (hrim hz.2))).1 hz.1]
  · have hsub : (P.zone b).rim ⊆ (closure (P.openReach c (disc q).openPart))ᶜ :=
      fun y hy => disjoint_left.1 hd (hrim hy)
    have e : K'.trace ∩ (closure (P.openReach c (disc q).openPart))ᶜ =
        H.trace ∩ (closure (P.openReach c (disc q).openPart))ᶜ :=
      Set.ext fun y => and_congr_left fun hy =>
        (h.mem_trace_iff_of_notMem fun hh => hy (subset_closure hh)).symm
    have hout : ∀ y ∈ (P.zone b).rim, y ∉ P.openReach c (disc q).openPart := fun y hy hh =>
      hsub hy (subset_closure hh)
    exact ⟨fun y hy z hz => (h.drawn'.zone_exit b).1
      ⟨(h.mem_trace_iff_of_notMem (hout y hy.2)).1 hy.1, hy.2⟩
      ⟨(h.mem_trace_iff_of_notMem (hout z hz.2)).1 hz.1, hz.2⟩,
      (h.drawn'.zone_exit b).2.congr isClosed_closure.isOpen_compl hsub e⟩

theorem zone_cut (b : X.Bulk) : ∃ t : ℝ → ℝ,
    ContDiffOn ℝ ∞ t (Icc (P.zone b).radius (disc' (X.bulkPt b)).radius) ∧
      ∀ ρ ∈ Icc (P.zone b).radius (disc' (X.bulkPt b)).radius,
        P.push ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t ρ))) ∉ H.trace ∧
          (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t ρ)) ∉ G' := by
  have hmem : ∀ {G₁ V₁ E₁ : Set X.carrier} {d₁ : X.carrier → Net.Disc X.carrier} {K₁ : Network X},
      IsDrawnAlong P G₁ V₁ E₁ d₁ K₁ → ∀ ρ ∈ Icc (P.zone b).radius (d₁ (X.bulkPt b)).radius, ∀ t,
        (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ t) ∈ (d₁ (X.bulkPt b)).carrier := by
    intro G₁ V₁ E₁ d₁ K₁ hd₁ ρ hρ t
    obtain ⟨hch, hce⟩ := hd₁.zone_chart b
    set W := d₁ (X.bulkPt b)
    have hco : (P.zone b).coord = W.coord := by unfold Net.Disc.coord; rw [hch]
    rw [hco, ← hce, W.carrier_eq_image]
    have hz : Net.polar W.centre ρ t ∈ closedBall W.centre W.radius := by
      rw [mem_closedBall, Net.dist_polar, abs_of_nonneg ((P.zone b).radius_pos.le.trans hρ.1)]
      exact hρ.2
    refine mem_image_of_mem _ ⟨hz, ?_⟩
    have hW : W.radius < W.centre 0 := W.centred.resolve_left fun h0 => by
      have hb := (P.zone b).centred.resolve_left fun h0' => P.notMem_zone_of_boundary
        (x := (P.zone b).centrePt) (by
          show (𝓡∂ 2).IsBoundaryPoint (P.zone b).centrePt
          rw [Net.isBoundaryPoint_iff_zero (P.zone b).chart (P.zone b).centrePt_mem_source,
            ← h0']
          exact congrArg (fun z : Net.Plane => z 0) (P.zone b).coord_centrePt) b
        ((P.zone b).openPart_subset_carrier (P.zone b).centrePt_mem_openPart)
      rw [← hce, h0] at hb
      linarith [(P.zone b).radius_pos]
    have h2 := PiLp.dist_apply_le (p := 2) (Net.polar W.centre ρ t) W.centre 0
    rw [Real.dist_eq] at h2
    show 0 ≤ Net.polar W.centre ρ t 0
    linarith [(abs_le.1 h2).1, mem_closedBall.1 hz]
  by_cases e : X.bulkPt b = q
  · subst e
    obtain ⟨t, ht, htK⟩ := h.drawn.zone_cut b
    rw [h.disc_eq]
    refine ⟨t, ht, fun ρ hρ =>
      ⟨fun hH => (htK ρ hρ).1 ((h.push_mem_trace_iff (hmem h.drawn ρ hρ _)).1 hH),
        fun hG => (htK ρ hρ).2 ?_⟩⟩
    exact ((h.net_eq b rfl).symm ▸ ⟨hG, hmem h.drawn ρ hρ _⟩ :
      _ ∈ G ∩ (disc (X.bulkPt b)).carrier).1
  · obtain ⟨t, ht, htK⟩ := h.drawn'.zone_cut b
    refine ⟨t, ht, fun ρ hρ =>
      ⟨fun hH => (htK ρ hρ).1 ((h.push_mem_trace_iff' fun ho => ?_).1 hH), (htK ρ hρ).2⟩⟩
    have hd := h.drawn'.apart _ (h.drawn'.bulkPt_mem_union b) q h.mem_union' e
    rw [h.disc_eq] at hd
    exact disjoint_left.1 hd (hmem h.drawn' ρ hρ _) ((disc q).openPart_subset_carrier ho)

theorem free_end (b : Fin H.graph.ribbons × Bool) (hb : H.graph.IsFree b) :
    (H.strand b.1 (RibbonGraphB.level b.2)).1 ∈ P.fixedPart := by
  obtain ⟨U, -, -, hs, hs', -⟩ := h.band
  rcases h.splice.isFree_source hs hs' hb with ⟨-, ρ, hρ, e⟩ | ⟨-, r', hr', e⟩ <;> rw [e]
  exacts [h.drawn.free_end _ hρ, h.drawn'.free_end _ hr']

theorem column (b : X.Bulk) (r : Fin H.graph.ribbons) (above : Bool)
    (hv : H.IsVertical b above r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (H.strand r s).1 ∈ (P.zone b).openPart := by
  rcases h.source r hs with ⟨-, ρ, t, ht, -, hsame, -, -, hv'⟩ |
    ⟨-, ρ, t, ht, -, hsame, -, -, hv'⟩ <;> rw [hsame.1]
  exacts [h.drawn.column b ρ above ((hv' b above).1 hv) t ht,
    h.drawn'.column b ρ above ((hv' b above).1 hv) t ht]

theorem coupon_in_disc (i : Fin H.graph.coupons)
    (hi : ¬ H.plaque i '' RibbonGraphB.unitSquare ⊆ ⋃ b, (P.zone b).openPart) :
    ∃ q' ∈ V' ∪ E', H.plaque i '' RibbonGraphB.unitSquare ⊆ P.reach (disc' q').openPart := by
  rcases h.splice.coupon i with ⟨hin, -⟩ | ⟨-, i₀, hc⟩
  · exact ⟨q, h.mem_union', h.disc_eq.symm ▸
      hin.trans (P.openReach_subset_reach h.half_lt.le _)⟩
  · rw [hc.plaque] at hi ⊢
    exact h.drawn'.coupon_in_disc i₀ hi

theorem trace_near {q' : X.carrier} (hq' : q' ∈ V' ∪ E') {x : X.carrier}
    (hx : x ∈ (disc' q').rim) : ∀ᶠ y in 𝓝 x, P.push y ∈ H.trace ↔ y ∈ G' := by
  by_cases hne : q' = q
  · subst hne
    rw [h.disc_eq] at hx
    filter_upwards [h.drawn.trace_near q' h.mem_union x hx,
      h.drawn'.trace_near q' hq' x (h.disc_eq.symm ▸ hx), h.near x hx] with y hy hy' hG
    by_cases hyo : y ∈ (disc q').openPart
    · rw [h.push_mem_trace_iff ((disc q').openPart_subset_carrier hyo), hy, hG]
    · rw [h.push_mem_trace_iff' hyo, hy']
  · have hd := h.drawn'.apart q' hq' q h.mem_union' hne
    rw [h.disc_eq] at hd
    filter_upwards [h.drawn'.trace_near q' hq' x hx, (disc q).isClosed_carrier.isOpen_compl.mem_nhds
      (disjoint_left.1 hd ((disc' q').rim_subset_carrier hx))] with y hy hy'
    rw [h.push_mem_trace_iff' fun ho => hy' ((disc q).openPart_subset_carrier ho), hy]

theorem field (b : X.Bdry) : ∃ i, P.push (X.bdryPt b) ∈ H.plaque i '' RibbonGraphB.unitSquare ∧
    ∀ i', H.kind i' = .boundaryField b ↔ i' = i := by
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by simp [RibbonGraphB.unitSquare]
  have hinj : ∀ {N : Network X} {i i' : Fin H.graph.coupons} {i₀ : Fin N.graph.coupons},
      Network.IsCopy H i N i₀ → Network.IsCopy H i' N i₀ → i = i' := fun hc hc' =>
    (H.plaque_injective _ _ _ hq _ hq (by rw [hc.plaque, hc'.plaque])).1
  obtain ⟨f, hf, hfiff⟩ := h.drawn.field b
  obtain ⟨f', hf', hfiff'⟩ := h.drawn'.field b
  by_cases hO : P.push (X.bdryPt b) ∈ P.openReach c (disc q).openPart
  · have hin := (h.coupon f).resolve_right fun hd => disjoint_left.1 hd hf
      (P.closure_openReach_openPart_subset h.half_lt.le _ (subset_closure hO))
    obtain ⟨i, hi⟩ := h.splice.coupon_in f hin
    refine ⟨i, hi.plaque.symm ▸ hf, fun i' =>
      ⟨fun hk => ?_, fun e => e ▸ hi.kind.trans ((hfiff f).2 rfl)⟩⟩
    rcases h.splice.coupon i' with ⟨-, i₀, hc⟩ | ⟨hd, i₀, hc⟩
    · rw [(hfiff i₀).1 (hc.kind.symm.trans hk)] at hc
      exact hinj hc hi
    · rw [(hfiff' i₀).1 (hc.kind.symm.trans hk)] at hc
      exact absurd (subset_closure hO) (disjoint_left.1 hd (hc.plaque.symm ▸ hf'))
  · have hout := (h.coupon' f').resolve_left fun hs => hO (hs hf')
    obtain ⟨i, hi⟩ := h.splice.coupon_out f'
      (hout.mono_right (P.closure_openReach_openPart_subset h.half_lt.le _))
    refine ⟨i, hi.plaque.symm ▸ hf', fun i' =>
      ⟨fun hk => ?_, fun e => e ▸ hi.kind.trans ((hfiff' f').2 rfl)⟩⟩
    rcases h.splice.coupon i' with ⟨hs, i₀, hc⟩ | ⟨-, i₀, hc⟩
    · rw [(hfiff i₀).1 (hc.kind.symm.trans hk)] at hc
      exact absurd (hs (hc.plaque.symm ▸ hf)) hO
    · rw [(hfiff' i₀).1 (hc.kind.symm.trans hk)] at hc
      exact hinj hc hi

/-- **A replacement is drawn along the net of the second network**, with its division and
discs. -/
theorem isDrawnAlong : IsDrawnAlong P G' V' E' disc' H where
  division := h.drawn'.division
  centre := h.drawn'.centre
  star := h.drawn'.star
  apart := h.drawn'.apart
  cuts := h.drawn'.cuts
  marks_centre := h.drawn'.marks_centre
  inner := h.drawn'.inner
  zone_subset := h.drawn'.zone_subset
  zone_chart := h.drawn'.zone_chart
  zone_rest := h.drawn'.zone_rest
  zone_exit := h.zone_exit
  zone_cut := h.zone_cut
  fragment := h.fragment
  column b r above hv _ hs := h.column b r above hv hs
  agree := h.agree_fixedPart
  planar := h.planar
  coupon_in_disc := h.coupon_in_disc
  trace_eq x hx := by
    rw [h.push_mem_trace_iff' fun ho => hx
      (mem_biUnion h.mem_union' (h.disc_eq.symm ▸ ho))]
    exact h.drawn'.trace_eq x hx
  trace_near _ hq' _ hx := h.trace_near hq' hx
  outer x h1 h2 hx := by
    by_cases hO : x ∈ P.openReach c (disc q).openPart
    · exact Or.inr ⟨q, h.mem_union', h.disc_eq.symm ▸ P.openReach_subset_reach h.half_lt.le _ hO⟩
    · exact h.drawn'.outer x h1 h2 ((h.mem_trace_iff_of_notMem hO).1 hx)
  covered x hx := by
    by_cases hO : x ∈ P.openReach c (disc q).openPart
    · exact (h.mem_trace_iff_of_mem hO).2 (h.drawn.covered x hx)
    · exact (h.mem_trace_iff_of_notMem hO).2 (h.drawn'.covered x hx)
  connected _ hq' := h.connected hq'
  starts _ hq' r _ hs hA hp hd _ hs' hle := h.starts hq' r hs hA hp hd hs' hle
  ends _ hq' r _ hs hp _ hs' hle := h.ends hq' r hs hp hs' hle
  interval _ hq' r := h.interval hq' r
  free_end := h.free_end
  module_forward r hr _ hs n hn := h.module_forward r hr hs n hn
  leg_line _ _ hl := ⟨h.leg_strictMonoOn hl, fun _ hs => (h.leg_props hl hs).2⟩
  leg_depth _ _ hl _ hs := (h.leg_props hl hs).1
  leg := h.exists_leg
  field := h.field
  module_line r hr _ hs := h.module_line r hr hs

end IsReplacement

end DefectTQFT.FRS

end
