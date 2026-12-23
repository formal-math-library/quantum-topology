/-
Moves of divided nets at bulk insertions keep the vectors of their drawings.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Moves
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Crossing

/-!
# Moves at bulk insertions

A radius which misses the first net and meets the second once at most, along a concentric circle,
is bent to a cut which avoids the ribbon that leaves the zone.  Both nets are drawn with small
discs off the cut; in the annulus around the zone the first drawing then misses the cut and the
second crosses it once at most, so the invariance in annuli compares their vectors.

## Main definitions

* `DefectTQFT.FRS.IsAnnulusInvariant Z P`: drawn networks equal off an annulus around a zone, one
  missing a cut and one crossing it once at most, have equal vectors.

## Main results

* `DefectTQFT.FRS.canMoveAtMark`: the move at a bulk insertion from the invariance in annuli.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- Two carried networks which are parts in the annulus around a zone with a disc apart from the
other zones which the embedding fixes and agree off it, the first one there with a drawn network
and the second drawn, of which the first misses a cut across it and the second crosses it once at
most, have equal vectors. -/
def IsAnnulusInvariant (Z : RTTheory k θ d) (P : Model D) : Prop :=
  ∀ (b : X.Bulk) (W : Net.Disc X.carrier), W.chart = (P.zone b).chart →
    W.centre = (P.zone b).centre → W.carrier ⊆ (𝓡∂ 2).interior X.carrier →
    markSet X ∩ W.carrier ⊆ {W.centrePt} → (∀ x ∈ W.carrier, P.push x = x) →
    (∀ b', b' ≠ b → Disjoint (P.zone b').carrier W.carrier) → ∀ hlt : (P.zone b).radius < W.radius,
    ∀ {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
      {N N₀ N' : Network X}, IsDrawnAlong P G V E disc N₀ → N₀.IsInRegion D → N.IsInRegion D →
      Network.AgreeOn D.height N N₀ (W.openPart \ (P.zone b).carrier)ᶜ →
      IsDrawnAlong P G' V' E' disc' N' → N'.IsInRegion D →
      IsAnnulusPart N W (P.zone b).radius (P.zone b).radius_pos hlt.le →
      IsAnnulusPart N' W (P.zone b).radius (P.zone b).radius_pos hlt.le →
      ∀ t : ℝ → ℝ, ContDiffOn ℝ ∞ t (Icc (P.zone b).radius W.radius) →
      Disjoint N.trace (W.cut (P.zone b).radius t) →
      CrossesOnceAtMost N' W (P.zone b).radius (P.zone b).radius_pos hlt.le t →
      Network.AgreeOn D.height N N' (W.openPart \ (P.zone b).carrier)ᶜ →
      ∀ M M', IsCarried D N M → IsCarried D N' M' →
        fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M'

variable {Z : RTTheory k θ d} {P : Model D}

/-- **The move at a bulk insertion**, given the invariance in annuli. -/
theorem canMoveAtMark (hann : IsAnnulusInvariant Z P) (hex : CanExchange Z P)
    (hdraw : CanDraw P) : CanMoveAtMark Z P := by
  classical
  intro G V E G' V' E' disc disc' K K' hG hG' hK hKr hKc hK' hK'r hK'c b W hch hce hlt hoffc hrest
    hM hzone hoff hoff' hsame hGG' hreach hcut hcut' hlink hlink' hrad
  obtain ⟨τ, hmiss, hsing, hxd, hcon⟩ := hrad
  have hint := Model.subset_interior_of_lt_centre (X := X) hoffc
  have hfix : ∀ x ∈ W.carrier, P.push x = x := fun x hx => P.push_eq_of_eventually hrest hx
  have honly : ∀ b', X.bulkPt b' ∈ W.carrier → b' = b := fun b' h =>
    X.bulkPt_injective ((hM ⟨Or.inl (mem_range_self b'), h⟩).trans (P.centrePt_eq_bulkPt hch hce))
  have hconn : ∀ {F : Set X.carrier}, (∀ x ∈ F ∩ W.carrier, Net.Linked F W W.centrePt x) →
      _root_.IsPreconnected (F ∩ W.carrier) := fun {F} h => by
    rw [Subset.antisymm (fun x hx => h x hx)
      (connectedComponentIn_subset (F ∩ W.carrier) W.centrePt)]
    exact isPreconnected_connectedComponentIn
  -- the crossing of the radius is inside the disc
  have hinR : ∀ x ∈ G' ∩ W.carrier ∩ W.radial τ, dist (W.coord x) W.centre < W.radius := by
    rintro x ⟨⟨hxG, hxW⟩, hxr⟩
    refine (mem_closedBall.1 hxW.2).lt_of_ne fun e => ?_
    have hx : x ∉ W.openPart := fun h => (mem_ball.1 h.2).ne e
    exact disjoint_left.1 hmiss ⟨(hGG' x hx).self_of_nhds.2 hxG, hxW⟩ hxr
  -- the radius of the small disc at the insertion
  obtain ⟨rU, hzU, hUR, hUd, hUd', hUx⟩ : ∃ rU, (P.zone b).radius < rU ∧ rU < W.radius ∧
      rU < (disc (X.bulkPt b)).radius ∧ rU < (disc' (X.bulkPt b)).radius ∧
      ∀ x ∈ G' ∩ W.carrier ∩ W.radial τ, rU < dist (W.coord x) W.centre := by
    have hz := hK.zone_lt_disc b
    have hz' := hK'.zone_lt_disc b
    have h1 : ∀ᶠ r in 𝓝[>] (P.zone b).radius, r < W.radius ∧
        r < (disc (X.bulkPt b)).radius ∧ r < (disc' (X.bulkPt b)).radius :=
      Eventually.filter_mono nhdsWithin_le_nhds
        ((eventually_lt_nhds hlt).and ((eventually_lt_nhds hz).and (eventually_lt_nhds hz')))
    have h2 : ∀ᶠ r in 𝓝[>] (P.zone b).radius,
        ∀ x ∈ G' ∩ W.carrier ∩ W.radial τ, r < dist (W.coord x) W.centre := by
      rcases (G' ∩ W.carrier ∩ W.radial τ).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · exact Eventually.of_forall fun r y hy => absurd hy (h ▸ notMem_empty y)
      · filter_upwards [(eventually_lt_nhds (hxd x hx).1).filter_mono nhdsWithin_le_nhds]
          with r hr y hy
        rwa [hsing hy hx]
    obtain ⟨r, ⟨⟨a1, a2, a3⟩, a4⟩, hr⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨r, hr, a1, a2, a3, a4⟩
  have hrU0 : 0 < rU := (P.zone b).radius_pos.trans hzU
  set U := W.shrink rU hrU0 hUR.le
  have hUo : U.carrier ⊆ W.openPart := fun x hx =>
    ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hUR)⟩
  have hUeq : ∀ {N : Network X} {F S T : Set X.carrier} {d : X.carrier → Net.Disc X.carrier},
      IsDrawnAlong P F S T d N → ∀ hr : rU < (d (X.bulkPt b)).radius,
      Net.IsNet F → U.carrier ⊆ (d (X.bulkPt b)).carrier ∧ (S ∪ T) ∩ U.carrier ⊆ {X.bulkPt b} ∧
        Net.CutsCleanly ∅ F U ∧ ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar F U φ := by
    intro N F S T d hN hr hF
    obtain ⟨h1, h2⟩ := hN.zone_chart b
    have e : (d (X.bulkPt b)).shrink rU hrU0 hr.le = U :=
      Net.Disc.eq_of_eq (h1.trans hch.symm) (h2.trans hce.symm) rfl
    obtain ⟨m, φ, hφ⟩ := hN.star _ (hN.bulkPt_mem_union b)
    have hsub : U.carrier ⊆ (d (X.bulkPt b)).carrier :=
      e ▸ Net.Disc.carrier_shrink_subset _ _ _
    exact ⟨hsub, hN.inter_subset_singleton hsub,
      e ▸ hφ.cutsCleanly_shrink hF.isClosed (by simp) hrU0 hr, m, φ, e ▸ hφ.shrink _ _⟩
  obtain ⟨hUsub, hUG⟩ := hUeq hK hUd hG
  obtain ⟨-, hUG'⟩ := hUeq hK' hUd' hG'
  -- the bent cut
  obtain ⟨t, ht, htG, htK, hcase₀⟩ := Net.Disc.exists_markCut hoffc
    (hG.isClosed.inter W.isClosed_carrier) (hG'.isClosed.inter W.isClosed_carrier)
    (P.zone b).radius_pos hzU hUR hmiss hsing
    (fun x hx => ⟨hUx x hx, hinR x hx, (hxd x hx).2⟩) (hconn hcon) (T := K.trace)
    (by rw [P.shrink_eq_zone hch hce]; exact (hK.zone_exit b).1) (Q := V' ∪ E')
    (hK'.division.finite.union hK'.division.finite')
  set pt : ℝ → X.carrier := fun ρ => W.coord.symm (Net.polar W.centre ρ (t ρ)) with hpt
  have hρ0 : ∀ ρ ∈ Icc (P.zone b).radius W.radius, ρ ∈ Ioc 0 W.radius := fun ρ hρ =>
    ⟨(P.zone b).radius_pos.trans_le hρ.1, hρ.2⟩
  have hptW : ∀ ρ ∈ Icc (P.zone b).radius W.radius,
      pt ρ ∈ W.carrier ∧ dist (W.coord (pt ρ)) W.centre = ρ := fun ρ hρ => by
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoffc (Ioc_subset_Icc_self (hρ0 ρ hρ)) (t ρ)
    exact ⟨h1, by rw [hpt, h2, Net.dist_polar, abs_of_pos (hρ0 ρ hρ).1]⟩
  -- a closed set around the crossing, off the points of the division and the small disc
  obtain ⟨L, hL, hLQ, hLU, hcase⟩ : ∃ L : Set X.carrier, IsClosed L ∧ Disjoint (V' ∪ E') L ∧
      Disjoint U.carrier L ∧
      ((∀ ρ ∈ Ioc 0 W.radius, pt ρ ∉ G') ∨ ∃ d η, d ∈ Ioo rU W.radius ∧ 0 < η ∧ η < 1 ∧
        pt d ∉ V' ∪ E' ∧ (∀ ρ ∈ Ioc 0 W.radius, pt ρ ∈ G' → ρ = d) ∧
        (∀ᶠ y in 𝓝 (pt d), y ∈ G' ↔ dist (W.coord y) W.centre = d) ∧
        W.sector d (t d) η ⊆ L ∧
        G' ∩ W.carrier ∩ W.sector d (t d) η =
          (fun α => W.coord.symm (Net.polar W.centre d α)) '' Ioo (t d - η) (t d + η) ∧
        _root_.IsPreconnected ((G' ∩ W.carrier) \ W.sector d (t d) η)) := by
    rcases hcase₀ with h | ⟨d, hd, hdQ, honce, hcirc, hev⟩
    · exact ⟨∅, isClosed_empty, disjoint_empty _, disjoint_empty _, Or.inl h⟩
    have hdIcc : d ∈ Icc (P.zone b).radius W.radius := ⟨(hzU.trans hd.1).le, hd.2.le⟩
    have hdU : pt d ∉ U.carrier := fun h =>
      hd.1.not_ge ((hptW d hdIcc).2.symm.trans_le (mem_closedBall.1 h.2))
    obtain ⟨L, hLn, hL, hLs⟩ := exists_mem_nhds_isClosed_subset
      (((hK'.division.finite.union hK'.division.finite').isClosed.union
        U.isClosed_carrier).isOpen_compl.mem_nhds (fun h => h.elim hdQ hdU))
    obtain ⟨η, ⟨⟨hη1, harc, hpre⟩, hsub⟩, hη⟩ :=
      ((hev.and (Net.Disc.eventually_sector_subset hoffc ⟨hrU0.trans hd.1, hd.2⟩ (t d) hLn)).and
        self_mem_nhdsWithin).exists
    exact ⟨L, hL, disjoint_right.2 fun x hx h => hLs hx (Or.inl h),
      disjoint_right.2 fun x hx h => hLs hx (Or.inr h),
      Or.inr ⟨d, η, hd, hη, hη1, hdQ, honce, hcirc, hsub, harc, hpre⟩⟩
  -- discs and cuts at the other insertions
  obtain ⟨U₀, t₀, hU₀⟩ := hK.exists_bulkDiscs hG
    (C₀ := W.carrier \ U.openPart) (W.isCompact_carrier.diff U.isOpen_openPart) fun b' => by
      rcases eq_or_ne b' b with rfl | hne
      · refine disjoint_left.2 fun x hx hx' => hx'.2 ⟨hx'.1.1, mem_ball.2 ?_⟩
        show dist (W.coord x) W.centre < rU
        rw [Net.Disc.coord, hch, hce]
        exact (mem_closedBall.1 hx.2).trans_lt hzU
      · exact (hzone b' hne).mono_right sdiff_subset
  have hU₀W : ∀ b', b' ≠ b → Disjoint (U₀ b').carrier W.carrier := fun b' hne =>
    disjoint_left.2 fun x hx hxW => by
      by_cases h : x ∈ U.openPart
      · exact disjoint_left.1 (hK.apart _ (hK.bulkPt_mem_union b') _ (hK.bulkPt_mem_union b)
          fun e => hne (X.bulkPt_injective e)) ((hU₀ b').1.2.2.2.1 hx)
          (hUsub (U.openPart_subset_carrier h))
      · exact disjoint_left.1 (hU₀ b').1.2.2.2.2.1 hx ⟨hxW, h⟩
  have hU₀int : ∀ b', (U₀ b').carrier ⊆ (𝓡∂ 2).interior X.carrier := fun b' =>
    ((hU₀ b').1.2.2.2.1).trans (hK.inner _ (hK.bulkPt_mem_union b') (X.bulkPt_interior b'))
  have hU₀G' := fun b' (hne : b' ≠ b) => disc_conditions_of_disjoint hsame hGG' (hU₀W b' hne)
    (hK.inter_subset_singleton (hU₀ b').1.2.2.2.1) (hU₀ b').1.2.2.2.2.2.1 (hU₀ b').1.2.2.2.2.2.2
  set Us : X.Bulk → Net.Disc X.carrier := fun b' => if b' = b then U else U₀ b'
  set ts : X.Bulk → ℝ → ℝ := fun b' => if b' = b then t else t₀ b'
  have hUsb : Us b = U := if_pos rfl
  have htsb : ts b = t := if_pos rfl
  have hUsn : ∀ b', b' ≠ b → Us b' = U₀ b' ∧ ts b' = t₀ b' := fun b' hne =>
    ⟨if_neg hne, if_neg hne⟩
  have hUsd : ∀ b', (Us b').carrier ⊆ (disc (X.bulkPt b')).carrier := fun b' => by
    rcases eq_or_ne b' b with rfl | hne
    · rw [hUsb]; exact hUsub
    · rw [(hUsn b' hne).1]; exact (hU₀ b').1.2.2.2.1
  -- the matched drawings
  set Cs : Set X.carrier := W.cut (P.zone b).radius t with hCs
  have hCc : IsClosed Cs := by
    refine (isCompact_Icc.image_of_continuousOn (W.continuousOn_coord_symm.comp ?_
      fun ρ hρ => polar_mem_disc (r := 0) hoffc le_rfl le_rfl
        (Ioc_subset_Icc_self (hρ0 ρ hρ)) _)).isClosed
    exact (Net.continuous_polar _ continuous_id ht.continuous).continuousOn
  have hCG : Disjoint (V ∪ E) Cs := by
    rw [disjoint_left]
    rintro _ hq ⟨ρ, hρ, rfl⟩
    exact htG ρ (hρ0 ρ hρ) (hq.elim (fun h => hK.division.subset h)
      fun h => hK.division.subset' h)
  have hCG' : Disjoint (V' ∪ E') (Cs ∪ L) := by
    refine disjoint_union_right.2 ⟨?_, hLQ⟩
    rw [disjoint_left]
    rintro _ hq ⟨ρ, hρ, rfl⟩
    have hqG : pt ρ ∈ G' := hq.elim (fun h => hK'.division.subset h)
      fun h => hK'.division.subset' h
    rcases hcase with h | ⟨d, η, hd, -, -, hdQ, honce, -⟩
    · exact h ρ (hρ0 ρ hρ) hqG
    · obtain rfl := honce ρ (hρ0 ρ hρ) hqG
      exact hdQ hq
  obtain ⟨d₀, K₀, d₁, K₁, ⟨hK₀, hK₀r, hK₀c, hv⟩, ⟨hK₁, hK₁r, hK₁c, hv'⟩, hbd, hdd, h₀, h₁,
      havoid⟩ :=
    hK.exists_matched hex hdraw hG hG' hKr hKc hK' hK'r hK'c W hoff hoff' hsame hGG'
      hCc (hCc.union hL) hCG hCG' Us ts
      (fun b' => by
        rcases eq_or_ne b' b with rfl | hne
        · rw [hUsb]
          exact ⟨hch, hce, hzU, hUo.trans (W.openPart_subset_carrier.trans hint),
            fun x hx => hK.zone_rest _ x (hUsub hx), Or.inl hUo⟩
        · rw [(hUsn b' hne).1]
          exact ⟨(hU₀ b').1.1, (hU₀ b').1.2.1, (hU₀ b').1.2.2.1, hU₀int b',
            fun x hx => hK.zone_rest b' x ((hU₀ b').1.2.2.2.1 hx), Or.inr (hU₀W b' hne)⟩)
      (fun b' b'' hne => (hK.apart _ (hK.bulkPt_mem_union b') _ (hK.bulkPt_mem_union b'')
        fun e => hne (X.bulkPt_injective e)).mono (hUsd b') (hUsd b''))
      (fun b' => by
        rcases eq_or_ne b' b with rfl | hne
        · rw [hUsb]; exact hUG
        · rw [(hUsn b' hne).1]
          exact ⟨hK.inter_subset_singleton (hU₀ b').1.2.2.2.1, (hU₀ b').1.2.2.2.2.2⟩)
      (fun b' => by
        rcases eq_or_ne b' b with rfl | hne
        · rw [hUsb]; exact hUG'
        · rw [(hUsn b' hne).1]; exact (hU₀G' b' hne).1)
      fun b' => by
        rcases eq_or_ne b' b with rfl | hne
        · rw [hUsb, htsb]
          refine ⟨ht.contDiffOn, fun ρ hρ => ⟨htG ρ ⟨hρ.1, hρ.2.trans hUR.le⟩, fun h => ?_⟩, htK⟩
          rcases hcase with h' | ⟨d, η, hd, -, -, -, honce, -⟩
          · exact h' ρ ⟨hρ.1, hρ.2.trans hUR.le⟩ h
          · exact hd.1.not_ge (honce ρ ⟨hρ.1, hρ.2.trans hUR.le⟩ h ▸ hρ.2)
        · rw [(hUsn b' hne).1, (hUsn b' hne).2]
          refine ⟨(hU₀ b').2.1, fun ρ hρ => ⟨(hU₀ b').2.2.1 ρ hρ, fun h => (hU₀ b').2.2.1 ρ hρ
            (((hU₀G' b' hne).2 _ ?_).2 h)⟩, (hU₀ b').2.2.2⟩
          rw [(U₀ b').carrier_eq_image]
          exact mem_image_of_mem _ (polar_mem_disc (r := 0) (radius_lt_centre_of_interior
            (hU₀int b' ((U₀ b').openPart_subset_carrier (U₀ b').centrePt_mem_openPart)))
            le_rfl le_rfl ⟨hρ.1.le, hρ.2⟩ _)
  obtain ⟨H, hH, hHr, hHc, hv₁, hag, hout⟩ := hK₀.exists_agreeOn_outside (Z := Z) hK₀r hK₀c hK₁
    hK₁r hK₁c hsame hGG' (fun x hx hxW _ => hreach x hx hxW) hdd
    (fun q hq => ⟨fun h => (d₀ q).openPart_subset_carrier.trans ((h₀ q hq).1 h).1, (h₀ q hq).2⟩)
    fun q hq h => (d₁ q).openPart_subset_carrier.trans ((h₁ q hq).1 h).1
  refine (hv.trans ?_).trans ((hv₁ hex hG').trans hv')
  -- the parts in the annulus
  have hs₀ : ∀ q ∈ V ∪ E, (d₀ q).carrier ⊆ W.openPart ∨ Disjoint (d₀ q).carrier W.carrier :=
    fun q hq => (em (q ∈ W.carrier)).imp (fun h => ((h₀ q hq).1 h).1) (h₀ q hq).2
  have hs₁ : ∀ q ∈ V' ∪ E', (d₁ q).carrier ⊆ W.openPart ∨ Disjoint (d₁ q).carrier W.carrier :=
    fun q hq => (em (q ∈ W.carrier)).imp (fun h => ((h₁ q hq).1 h).1) (h₁ q hq).2
  have hA₀ := hK₀.isAnnulusPart hoffc hfix hzone hs₀ hch hce hlt honly
    (hcut.anti (empty_subset _)) (hconn hlink)
  have hA₁ := hH.isAnnulusPart hoffc hfix hzone hs₁ hch hce hlt honly
    (hcut'.anti (empty_subset _)) (hconn hlink')
  -- beyond the small disc the cut is off the small discs
  have hfar : ∀ {S T Cx : Set X.carrier} {d : X.carrier → Net.Disc X.carrier}, Cs ⊆ Cx →
      (∀ b', d (X.bulkPt b') = Us b') →
      (∀ q ∈ S ∪ T, (q ∈ W.carrier → (d q).carrier ⊆ W.openPart ∧
        (q ∉ range X.bulkPt → Disjoint (d q).carrier Cx)) ∧
        (q ∉ W.carrier → Disjoint (d q).carrier W.carrier)) →
      ∀ ρ ∈ Ioc rU W.radius, ∀ q ∈ S ∪ T, pt ρ ∉ (d q).openPart := by
    intro S T Cx d hCx hd h ρ hρ q hq hm
    have hρI : ρ ∈ Icc (P.zone b).radius W.radius := ⟨(hzU.trans hρ.1).le, hρ.2⟩
    have hm' := (d q).openPart_subset_carrier hm
    by_cases hqW : q ∈ W.carrier
    · by_cases hb : q ∈ range X.bulkPt
      · obtain ⟨b', rfl⟩ := hb
        obtain rfl := honly b' hqW
        rw [hd, hUsb] at hm'
        exact hρ.1.not_ge ((hptW ρ hρI).2.symm.trans_le (mem_closedBall.1 hm'.2))
      · exact disjoint_left.1 (((h q hq).1 hqW).2 hb) hm' (hCx (mem_image_of_mem _ hρI))
    · exact disjoint_left.1 ((h q hq).2 hqW) hm' (hptW ρ hρI).1
  have hnear : ∀ ρ ∈ Icc (P.zone b).radius rU, pt ρ ∉ K₀.trace ∧ pt ρ ∉ K₁.trace := fun ρ hρ => by
    have := havoid b ρ (by rw [hUsb]; exact hρ)
    rw [hUsb, htsb] at this
    rwa [show U.coord.symm (Net.polar U.centre ρ (t ρ)) = pt ρ from rfl,
      hfix _ (hptW ρ ⟨hρ.1, hρ.2.trans hUR.le⟩).1] at this
  have htrace₀ : Disjoint K₀.trace Cs := disjoint_right.2 fun x ⟨ρ, hρ, e⟩ hx => by
    subst e
    rcases le_or_gt ρ rU with h | h
    · exact (hnear ρ ⟨hρ.1, h⟩).1 hx
    · have := (hK₀.eventually_trace_iff
        (hfar Subset.rfl (fun b' => (hbd b').1) h₀ ρ ⟨h, hρ.2⟩)).self_of_nhds
      rw [hfix _ (hptW ρ hρ).1] at this
      exact htG ρ (hρ0 ρ hρ) (this.1 hx)
  have hpos : ∀ x ∈ W.carrier, 0 < D.height x := fun x hx =>
    lt_of_le_of_ne (D.isBoundaryDefining.nonneg x) fun e =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hint hx)
        ((D.isBoundaryDefining.eq_zero_iff x).1 e.symm)
  have hpts₁ : ∀ ρ ∈ Icc (P.zone b).radius W.radius, pt ρ ∈ H.trace → pt ρ ∈ G' := by
    intro ρ hρ hx
    rcases le_or_gt ρ rU with h | h
    · refine absurd ?_ (hnear ρ ⟨hρ.1, h⟩).2
      refine hout.mem_trace (fun r s hs e => hA₁.planar.slice r s hs (e ▸ ⟨(hptW ρ hρ).1, fun hz =>
        hρ.1.not_gt ((hptW ρ hρ).2 ▸ mem_ball.1 hz.2)⟩)) hx (fun hr => ?_) (hpos _ (hptW ρ hρ).1)
      · rw [← hfix _ (hptW ρ hρ).1, P.push_mem_reach_iff] at hr
        obtain ⟨q, hq, hm⟩ := mem_iUnion₂.1 hr
        exact disjoint_left.1 ((h₀ q hq.1).2 hq.2) ((d₀ q).openPart_subset_carrier hm)
          (hptW ρ hρ).1
    · have := (hH.eventually_trace_iff
        (hfar subset_union_left (fun b' => (hbd b').2) h₁ ρ ⟨h, hρ.2⟩)).self_of_nhds
      rw [hfix _ (hptW ρ hρ).1] at this
      exact this.1 hx
  have hcross : CrossesOnceAtMost H W (P.zone b).radius (P.zone b).radius_pos hlt.le t := by
    rcases hcase with h | ⟨d, η, hd, hη, hη1, -, honce, hcirc, hsub, harc, hpre⟩
    · refine hA₁.crossesOnceAtMost_of_disjoint (disjoint_right.2 ?_)
      rintro _ ⟨ρ, hρ, rfl⟩ hx
      exact h ρ (hρ0 ρ hρ) (hpts₁ ρ hρ hx)
    refine hH.crossesOnceAtMost hoffc hfix hzone hs₁ hch hce hlt ⟨hzU.trans hd.1, hd.2⟩ hη hη1
      (fun q hq => ?_) harc hpre hcirc fun ρ hρ hx => honce ρ (hρ0 ρ hρ) (hpts₁ ρ hρ hx)
    by_cases hqW : q ∈ W.carrier
    · by_cases hb : q ∈ range X.bulkPt
      · obtain ⟨b', rfl⟩ := hb
        obtain rfl := honly b' hqW
        rw [(hbd b').2, hUsb]
        exact hLU.mono_right hsub
      · exact (((h₁ q hq).1 hqW).2 hb).mono_right (hsub.trans subset_union_right)
    · exact ((h₁ q hq).2 hqW).mono_right fun y hy => W.openPart_subset_carrier hy.1
  -- the agreement off the annulus
  have hreachW : P.reach W.openPart ⊆ W.openPart := by
    rintro x (⟨y, hy, rfl⟩ | ⟨-, h1, h2⟩)
    · rwa [hfix y (W.openPart_subset_carrier hy)]
    · have := hint (W.openPart_subset_carrier h2)
      rw [← ModelWithCorners.compl_boundary] at this
      exact absurd (P.proj_mem_boundary h1.le) this
  have hagree : Network.AgreeOn D.height K₀ H (W.openPart \ (P.zone b).carrier)ᶜ :=
    Network.AgreeOn.of_inter_of_sdiff (O := (P.zone b).carrier)
      ((hK₀.agreeOn_zone_carrier hK₀r hH hHr b).mono inter_subset_right)
      (hag.symm.mono fun x hx hr => hx.1 ⟨hreachW hr, hx.2⟩)
  exact ⟨iff_of_true hK₀c hHc, fun M M' hM₀ hM₁ => hann b W hch hce hint hM hfix hzone hlt hK₀
    hK₀r hK₀r ⟨rfl, rfl⟩ hH hHr hA₀ hA₁ t ht.contDiffOn htrace₀ hcross hagree M M' hM₀ hM₁⟩

end DefectTQFT.FRS

end
