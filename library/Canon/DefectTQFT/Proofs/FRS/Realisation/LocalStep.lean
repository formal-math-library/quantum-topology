/-
Drawings of divided nets which differ inside one disc, compared.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Drawings
import Canon.DefectTQFT.Proofs.FRS.Realisation.InteriorMove
import Canon.Lemmas.DefectTQFT.FRS.Net.Substar
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Outside

/-!
# The local step

Given that divided nets can be drawn, two divided nets which differ inside an interior disc off
the zones only, and link its rim alike, have drawings with equal vectors, whatever the small discs.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_bulkDiscs`: discs at the bulk insertions off a compact set.
* `DefectTQFT.FRS.IsDrawnAlong.exists_matched`: drawings of two nets equal outside a disc, with
  equal discs outside it.
* `DefectTQFT.FRS.IsDrawnAlong.exists_agreeOn_outside`: of two such, the second made equal to the
  first outside the disc.
* `DefectTQFT.FRS.IsDrawnAlong.exists_agreeing_drawings`: drawings of divided nets which differ in
  one disc, made equal outside it.
* `DefectTQFT.FRS.IsDrawnAlong.haveEqualVectors_of_local`.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

namespace FRS.IsDrawnAlong

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {P : Model D}
  {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

/-- **Discs at the bulk insertions off a compact set**, with cuts that miss the network and a
finite set of angles on the zones. -/
theorem exists_bulkDiscs (hK : IsDrawnAlong P G V E disc K) (hG : Net.IsNet G)
    {C₀ : Set X.carrier} (hC : IsCompact C₀) (hoff : ∀ b, Disjoint (P.zone b).carrier C₀) :
    ∃ (W : X.Bulk → Net.Disc X.carrier) (t : X.Bulk → ℝ → ℝ), ∀ b,
      ((W b).chart = (P.zone b).chart ∧ (W b).centre = (P.zone b).centre ∧
        (P.zone b).radius < (W b).radius ∧ (W b).carrier ⊆ (disc (X.bulkPt b)).carrier ∧
        Disjoint (W b).carrier C₀ ∧ Net.CutsCleanly ∅ G (W b) ∧
        ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G (W b) φ) ∧
      ContDiffOn ℝ ∞ (t b) (Icc 0 (W b).radius) ∧
      (∀ ρ ∈ Ioc 0 (W b).radius,
        (W b).coord.symm (Net.polar (W b).centre ρ (t b ρ)) ∉ G) ∧
      (W b).coord.symm (Net.polar (W b).centre (P.zone b).radius (t b (P.zone b).radius)) ∉
        K.trace := by
  have key : ∀ b, ∃ r, (P.zone b).radius < r ∧ r < (disc (X.bulkPt b)).radius ∧
      ∀ x ∈ C₀ ∩ (disc (X.bulkPt b)).carrier,
        r < dist ((disc (X.bulkPt b)).coord x) (disc (X.bulkPt b)).centre := fun b => by
    set U := disc (X.bulkPt b) with hU
    obtain ⟨hch, hce⟩ := hK.zone_chart b
    have hco : U.coord = (P.zone b).coord := by unfold Net.Disc.coord; rw [hch]
    rcases (C₀ ∩ U.carrier).eq_empty_or_nonempty with h0 | hne
    · exact ⟨((P.zone b).radius + U.radius) / 2, by linarith [hK.zone_lt_disc b],
        by linarith [hK.zone_lt_disc b], by simp [h0]⟩
    obtain ⟨x, hx, hmin⟩ := (hC.inter_right U.isClosed_carrier).exists_isMinOn hne
      (f := fun y => dist (U.coord y) U.centre)
      (continuous_dist.comp_continuousOn
        ((ContinuousOn.mono (U.chart.continuousOn_extend (I := 𝓡∂ 2)) (by
          rw [U.chart.extend_source]; exact fun y hy => hy.2.1)).prodMk continuousOn_const))
    have hgt : (P.zone b).radius < dist (U.coord x) U.centre := by
      by_contra hle
      have hxz : x ∈ (P.zone b).carrier := by
        refine ⟨by rw [← hch]; exact hx.2.1, ?_⟩
        rw [mem_preimage, ← hco, ← hce]
        exact mem_closedBall.2 (not_lt.1 hle)
      exact disjoint_left.1 (hoff b) hxz hx.1
    have hxR : dist (U.coord x) U.centre ≤ U.radius := mem_closedBall.1 hx.2.2
    exact ⟨((P.zone b).radius + dist (U.coord x) U.centre) / 2, by linarith,
      by linarith, fun y hy => by linarith [isMinOn_iff.1 hmin y hy]⟩
  choose r hr hrR hfar using key
  have hr0 : ∀ b, 0 < r b := fun b => (P.zone b).radius_pos.trans (hr b)
  set W : X.Bulk → Net.Disc X.carrier := fun b =>
    (disc (X.bulkPt b)).shrink (r b) (hr0 b) (hrR b).le with hW
  choose n φ hφ using fun b => hK.star _ (hK.bulkPt_mem_union b)
  have hs : ∀ b, Net.IsStar G (W b) (φ b) := fun b => (hφ b).shrink _ _
  choose F hF hexit using fun b => hK.exists_exitAngles b
  choose t ht htG htK using fun b => (hs b).exists_cut (r := (P.zone b).radius)
    ⟨(P.zone b).radius_pos.le, (hr b).le⟩ (hF b)
  refine ⟨W, t, fun b => ⟨⟨(hK.zone_chart b).1, (hK.zone_chart b).2, hr b,
    Net.Disc.carrier_shrink_subset _ _ _, disjoint_left.2 fun x hx hx₀ => ?_,
    (hφ b).cutsCleanly_shrink hG.isClosed (by simp) _ (hrR b), n b, φ b, hs b⟩, ht b,
    fun ρ hρ => (hs b).polar_notMem hρ (polar_mem_disc (r := 0)
      ((hrR b).trans (hK.disc_off b)) le_rfl le_rfl ⟨hρ.1.le, hρ.2⟩ _)
      (htG b ρ ⟨hρ.1.le, hρ.2⟩), ?_⟩⟩
  · exact (hfar b x ⟨hx₀, Net.Disc.carrier_shrink_subset _ _ _ hx⟩).not_ge
      (mem_closedBall.1 hx.2)
  · obtain ⟨hch, hce⟩ := hK.zone_chart b
    have hco : (W b).coord = (P.zone b).coord := by
      show (disc (X.bulkPt b)).coord = _
      unfold Net.Disc.coord; rw [hch]
    rw [hco, show (W b).centre = (P.zone b).centre from hce]
    exact hexit b _ (htK b)

/-- In the disc of a bulk insertion it is the one point of the division. -/
theorem inter_subset_singleton (hK : IsDrawnAlong P G V E disc K) {b : X.Bulk} {S : Set X.carrier}
    (hS : S ⊆ (disc (X.bulkPt b)).carrier) : (V ∪ E) ∩ S ⊆ {X.bulkPt b} := fun q hq => by
  by_contra hne
  exact disjoint_left.1 (hK.apart q hq.1 _ (hK.bulkPt_mem_union b) hne)
    ((disc q).openPart_subset_carrier (hK.mem_openPart hq.1)) (hS hq.2)

omit [RightRigidCategory C] in
/-- A disc off a disc outside which two divided nets are equal suits both, or neither. -/
theorem _root_.DefectTQFT.FRS.disc_conditions_of_disjoint {W U : Net.Disc X.carrier} {p : X.carrier}
    (hsame : ∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E'))
    (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hd : Disjoint U.carrier W.carrier) (hone : (V ∪ E) ∩ U.carrier ⊆ {p})
    (hcut : Net.CutsCleanly ∅ G U) (hstar : ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G U φ) :
    ((V' ∪ E') ∩ U.carrier ⊆ {p} ∧ Net.CutsCleanly ∅ G' U ∧
      ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G' U φ) ∧
    ∀ x ∈ U.carrier, x ∈ G ↔ x ∈ G' := by
  have hiff : ∀ x ∉ W.carrier, x ∈ G ↔ x ∈ G' := fun x hx =>
    (hGG' x fun h => hx (W.openPart_subset_carrier h)).self_of_nhds
  have heq : ∀ {S : Set X.carrier}, Disjoint S W.carrier → G ∩ S = G' ∩ S := fun {S} hS =>
    Set.ext fun x => and_congr_left fun hx => hiff x (disjoint_left.1 hS hx)
  obtain ⟨m, φ, hφ⟩ := hstar
  exact ⟨⟨fun q hq => hone ⟨hq.1.imp (hsame q (disjoint_left.1 hd hq.2)).1.2
      (hsame q (disjoint_left.1 hd hq.2)).2.2, hq.2⟩,
    hcut.congr W.isClosed_carrier.isOpen_compl
      (U.rim_subset_carrier.trans fun x hx => disjoint_left.1 hd hx) (heq disjoint_compl_left),
    m, φ, hφ.congr_carrier (heq hd)⟩, fun x hx => hiff x (disjoint_left.1 hd hx)⟩

/-- **Matched drawings.** Two divided nets equal outside a disc are drawn with given discs at the
bulk insertions, each inside the disc or off it, with the same discs outside it, and with small
discs inside it that avoid given closed sets. -/
theorem exists_matched (hex : CanExchange Z P) (hdraw : CanDraw P) (hG : Net.IsNet G)
    (hG' : Net.IsNet G') (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D)
    (hKc : ∃ M, IsCarried D K M) (hK' : IsDrawnAlong P G' V' E' disc' K')
    (hK'r : K'.IsInRegion D) (hK'c : ∃ M, IsCarried D K' M) (W : Net.Disc X.carrier)
    (hoff : Disjoint (V ∪ E) W.rim) (hoff' : Disjoint (V' ∪ E') W.rim)
    (hsame : ∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E'))
    (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') {C C' : Set X.carrier}
    (hC : IsClosed C) (hC' : IsClosed C') (hCd : Disjoint (V ∪ E) C)
    (hC'd : Disjoint (V' ∪ E') C') (U : X.Bulk → Net.Disc X.carrier) (t : X.Bulk → ℝ → ℝ)
    (hU : ∀ b, (U b).chart = (P.zone b).chart ∧ (U b).centre = (P.zone b).centre ∧
      (P.zone b).radius < (U b).radius ∧ (U b).carrier ⊆ (𝓡∂ 2).interior X.carrier ∧
      (∀ x ∈ (U b).carrier, P.push x = x) ∧
      ((U b).carrier ⊆ W.openPart ∨ Disjoint (U b).carrier W.carrier))
    (hUapart : ∀ b b', b ≠ b' → Disjoint (U b).carrier (U b').carrier)
    (hUG : ∀ b, (V ∪ E) ∩ (U b).carrier ⊆ {X.bulkPt b} ∧ Net.CutsCleanly ∅ G (U b) ∧
      ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G (U b) φ)
    (hUG' : ∀ b, (V' ∪ E') ∩ (U b).carrier ⊆ {X.bulkPt b} ∧ Net.CutsCleanly ∅ G' (U b) ∧
      ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G' (U b) φ)
    (ht : ∀ b, ContDiffOn ℝ ∞ (t b) (Icc 0 (U b).radius) ∧
      (∀ ρ ∈ Ioc 0 (U b).radius,
        (U b).coord.symm (Net.polar (U b).centre ρ (t b ρ)) ∉ G ∧
        (U b).coord.symm (Net.polar (U b).centre ρ (t b ρ)) ∉ G') ∧
      (U b).coord.symm (Net.polar (U b).centre (P.zone b).radius (t b (P.zone b).radius)) ∉
        K.trace) :
    ∃ (d₀ : X.carrier → Net.Disc X.carrier) (K₀ : Network X)
      (d₁ : X.carrier → Net.Disc X.carrier) (K₁ : Network X),
      (IsDrawnAlong P G V E d₀ K₀ ∧ K₀.IsInRegion D ∧ (∃ M, IsCarried D K₀ M) ∧
        HaveEqualVectors Z.map Z.unit D K K₀) ∧
      (IsDrawnAlong P G' V' E' d₁ K₁ ∧ K₁.IsInRegion D ∧ (∃ M, IsCarried D K₁ M) ∧
        HaveEqualVectors Z.map Z.unit D K₁ K') ∧
      (∀ b, d₀ (X.bulkPt b) = U b ∧ d₁ (X.bulkPt b) = U b) ∧
      (∀ q ∉ W.carrier, d₁ q = d₀ q) ∧
      (∀ q ∈ V ∪ E, (q ∈ W.carrier → (d₀ q).carrier ⊆ W.openPart ∧
          (q ∉ range X.bulkPt → Disjoint (d₀ q).carrier C)) ∧
        (q ∉ W.carrier → Disjoint (d₀ q).carrier W.carrier)) ∧
      (∀ q ∈ V' ∪ E', (q ∈ W.carrier → (d₁ q).carrier ⊆ W.openPart ∧
          (q ∉ range X.bulkPt → Disjoint (d₁ q).carrier C')) ∧
        (q ∉ W.carrier → Disjoint (d₁ q).carrier W.carrier)) ∧
      ∀ b, ∀ ρ ∈ Icc (P.zone b).radius (U b).radius,
        P.push ((U b).coord.symm (Net.polar (U b).centre ρ (t b ρ))) ∉ K₀.trace ∧
        P.push ((U b).coord.symm (Net.polar (U b).centre ρ (t b ρ))) ∉ K₁.trace := by
  classical
  have hins : ∀ q ∈ V ∪ E, q ∈ W.carrier → q ∈ W.openPart := fun q hq h =>
    (W.openPart_union_rim.symm ▸ h : q ∈ W.openPart ∪ W.rim).resolve_right
      (disjoint_left.1 hoff hq)
  have hins' : ∀ q ∈ V' ∪ E', q ∈ W.carrier → q ∈ W.openPart := fun q hq h =>
    (W.openPart_union_rim.symm ▸ h : q ∈ W.openPart ∪ W.rim).resolve_right
      (disjoint_left.1 hoff' hq)
  have hiff' : ∀ q ∉ W.carrier, q ∈ V' ∪ E' → q ∈ V ∪ E := fun q h hq =>
    hq.imp (hsame q h).1.2 (hsame q h).2.2
  have hsameG : ∀ {S : Set X.carrier}, Disjoint S W.carrier → G ∩ S = G' ∩ S := fun {S} hS => by
    ext x
    refine and_congr_left fun hx => (hGG' x fun h => ?_).self_of_nhds
    exact disjoint_left.1 hS hx (W.openPart_subset_carrier h)
  -- the two drawings
  obtain ⟨disc₀, K₀, hK₀, hK₀r, hK₀c, hO, hU₀, hcut₀⟩ := hdraw hK hKr hKc hG hK.division
    (fun q => if q ∈ W.carrier then W.openPart \ C else W.carrierᶜ)
    (fun q hq => by
      split_ifs with h
      exacts [(W.isOpen_openPart.sdiff hC).mem_nhds ⟨hins q hq h, disjoint_left.1 hCd hq⟩,
        W.isClosed_carrier.isOpen_compl.mem_nhds h])
    U t (fun b => ⟨(hU b).1, (hU b).2.1, (hU b).2.2.1, (hU b).2.2.2.1, (hUG b).1,
      (hU b).2.2.2.2.1, (hUG b).2⟩) hUapart
    fun b => ⟨(ht b).1, fun ρ hρ => ((ht b).2.1 ρ hρ).1, (ht b).2.2⟩
  obtain ⟨disc₁, K₁, hK₁, hK₁r, hK₁c, hO', hU₁, hcut₁⟩ := hdraw hK hKr hKc hG' hK'.division
    (fun q => if q ∈ W.carrier then W.openPart \ C' else (disc₀ q).openPart)
    (fun q hq => by
      split_ifs with h
      exacts [(W.isOpen_openPart.sdiff hC').mem_nhds ⟨hins' q hq h, disjoint_left.1 hC'd hq⟩,
        (disc₀ q).isOpen_openPart.mem_nhds (hK₀.mem_openPart (hiff' q h hq))])
    U t (fun b => ⟨(hU b).1, (hU b).2.1, (hU b).2.2.1, (hU b).2.2.2.1, (hUG' b).1,
      (hU b).2.2.2.2.1, (hUG' b).2⟩) hUapart
    fun b => ⟨(ht b).1, fun ρ hρ => ((ht b).2.1 ρ hρ).2, (ht b).2.2⟩
  -- the second with the discs of the first outside
  have hUside : ∀ b, (X.bulkPt b ∈ W.carrier → (U b).carrier ⊆ W.openPart) ∧
      (X.bulkPt b ∉ W.carrier → Disjoint (U b).carrier W.carrier) := fun b => by
    have hmem : X.bulkPt b ∈ (U b).carrier := by
      rw [← hU₀ b]
      exact (disc₀ _).openPart_subset_carrier (hK₀.mem_openPart (hK₀.bulkPt_mem_union b))
    exact ⟨fun h => (hU b).2.2.2.2.2.resolve_right fun h' => disjoint_left.1 h' hmem h,
      fun h => (hU b).2.2.2.2.2.resolve_left fun h' => h (W.openPart_subset_carrier (h' hmem))⟩
  have hin₀ : ∀ q ∈ V ∪ E, (q ∈ W.carrier → (disc₀ q).carrier ⊆ W.openPart ∧
      (q ∉ range X.bulkPt → Disjoint (disc₀ q).carrier C)) ∧
      (q ∉ W.carrier → Disjoint (disc₀ q).carrier W.carrier) := fun q hq => by
    by_cases hb : q ∈ range X.bulkPt
    · obtain ⟨b, rfl⟩ := hb
      rw [hU₀]
      exact ⟨fun h => ⟨(hUside b).1 h, fun h' => absurd (mem_range_self b) h'⟩, (hUside b).2⟩
    · have h' := hO q hq hb
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, if_true, if_false] at h'
      · exact ⟨h'.trans sdiff_subset, fun _ => disjoint_left.2 fun x hx => (h' hx).2⟩
      · exact disjoint_left.2 fun x hx => h' hx
  set d : X.carrier → Net.Disc X.carrier := fun q =>
    if q ∈ W.carrier then disc₁ q else disc₀ q with hd
  have hdout : ∀ q ∉ W.carrier, d q = disc₀ q := fun q h => if_neg h
  have hdin : ∀ q ∈ W.carrier, d q = disc₁ q := fun q h => if_pos h
  have hdb : ∀ b, d (X.bulkPt b) = U b := fun b => by
    by_cases h : X.bulkPt b ∈ W.carrier
    · rw [hdin _ h, hU₁]
    · rw [hdout _ h, hU₀]
  have hin₁ : ∀ q ∈ V' ∪ E', (q ∈ W.carrier → (d q).carrier ⊆ W.openPart ∧
      (q ∉ range X.bulkPt → Disjoint (d q).carrier C')) ∧
      (q ∉ W.carrier → Disjoint (d q).carrier W.carrier) := fun q hq => by
    refine ⟨fun h => ?_, fun h => hdout q h ▸ (hin₀ q (hiff' q h hq)).2 h⟩
    by_cases hb : q ∈ range X.bulkPt
    · obtain ⟨b, rfl⟩ := hb
      exact ⟨hdb b ▸ (hUside b).1 h, fun h' => absurd (mem_range_self b) h'⟩
    · have h' := hO' q hq hb
      rw [if_pos h] at h'
      rw [hdin q h]
      exact ⟨h'.trans sdiff_subset, fun _ => disjoint_left.2 fun x hx => (h' hx).2⟩
  have hK₁' : IsDrawnAlong P G' V' E' d K₁ := by
    refine hK₁.resize_outside hK₀ hGG' (fun q hq h => hiff' q h hq) (fun q hq h => ?_)
      (fun q hq h => ⟨(hin₀ q (hiff' q h hq)).2 h, ?_⟩) fun b _ => (hU₀ b).trans (hU₁ b).symm
    · exact hdin q h ▸ ((hin₁ q hq).1 h).1
    · by_cases hb : q ∈ range X.bulkPt
      · obtain ⟨b, rfl⟩ := hb
        exact Or.inr ((hU₀ b).trans (hU₁ b).symm)
      have h' := hO' q hq hb
      rw [if_neg h] at h'
      exact Or.inl h'
  exact ⟨disc₀, K₀, d, K₁,
    ⟨hK₀, hK₀r, hK₀c, hK.haveEqualVectors_of_division hex hdraw hG hKr hKc hK₀ hK₀r hK₀c⟩,
    ⟨hK₁', hK₁r, hK₁c,
      hK₁'.haveEqualVectors_of_division hex hdraw hG' hK₁r hK₁c hK' hK'r hK'c⟩,
    fun b => ⟨hU₀ b, hdb b⟩, hdout, hin₀, hin₁, fun b ρ hρ => ⟨hcut₀ b ρ hρ, hcut₁ b ρ hρ⟩⟩

/-- **The second of two matched drawings is made equal to the first outside the disc**, changed in
the common discs outside only, if there each inner point of the net is connected to a point of the
division. -/
theorem exists_agreeOn_outside (hK : IsDrawnAlong P G V E disc K)
    (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M) (hK' : IsDrawnAlong P G' V' E' disc' K')
    (hK'r : K'.IsInRegion D) (hK'c : ∃ M, IsCarried D K' M) {W : Net.Disc X.carrier}
    (hsame : ∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E'))
    (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hreach : ∀ x ∈ G, x ∉ W.openPart → x ∈ (𝓡∂ 2).interior X.carrier →
      ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ W.openPart ∧
        (S ∩ (V ∪ E)).Nonempty)
    (hdd : ∀ q ∉ W.carrier, disc' q = disc q)
    (h₀ : ∀ q ∈ V ∪ E, (q ∈ W.carrier → (disc q).openPart ⊆ W.openPart) ∧
      (q ∉ W.carrier → Disjoint (disc q).carrier W.carrier))
    (h₁ : ∀ q ∈ V' ∪ E', q ∈ W.carrier → (disc' q).openPart ⊆ W.openPart) :
    ∃ H, IsDrawnAlong P G' V' E' disc' H ∧ H.IsInRegion D ∧ (∃ M, IsCarried D H M) ∧
      (CanExchange Z P → Net.IsNet G' → HaveEqualVectors Z.map Z.unit D H K') ∧
      Network.AgreeOn D.height H K (P.reach W.openPart)ᶜ ∧
      Network.AgreeOn D.height H K'
        (P.reach (⋃ q ∈ (V ∪ E) \ W.carrier, (disc q).openPart))ᶜ :=
  hK.exists_agreeOn_compl (Z := Z) hKr hKc hK' hK'r hK'c
    (hK.division.finite.union hK.division.finite').sdiff
    (fun q hq => (em (q ∈ W.carrier)).imp
      (fun h => (h₀ q hq).1 h) fun h => ⟨hq, h⟩)
    (fun q hq => (em (q ∈ W.carrier)).imp
      (fun h => h₁ q hq h)
      fun h => ⟨hq.imp (hsame q h).1.2 (hsame q h).2.2, h⟩)
    (fun q hq => hq.1.imp (fun h => ⟨h, (hsame q hq.2).1.1 h⟩)
      fun h => ⟨h, (hsame q hq.2).2.1 h⟩)
    (fun q hq => hdd q hq.2) hGG'
    (fun q hq x hx => hGG' x fun h => disjoint_left.1 ((h₀ q hq.1).2 hq.2)
      ((disc q).rim_subset_carrier hx) (W.openPart_subset_carrier h))
    (fun b hb => Set.ext fun x => and_congr_left fun hx => (hGG' x fun h =>
      disjoint_left.1 ((h₀ _ hb.1).2 hb.2) hx (W.openPart_subset_carrier h)).self_of_nhds)
    fun x hxG hxW hxi hxd => by
      obtain ⟨S, hS, hSp, hxS, hSG, q, hqS, hq⟩ := hreach x hxG hxW hxi
      have hqW : q ∉ W.carrier := fun h =>
        (hSG hqS).2 ((h₀ q hq).1 h (hK.mem_openPart hq))
      set O : Set X.carrier := ⋃ q ∈ (V ∪ E) \ W.carrier, (disc q).openPart with hOdef
      obtain ⟨p, hp, hpK⟩ := Net.exists_mem_connectedComponentIn_sdiff hS hSp
        (O := O) (K := ⋃ q ∈ (V ∪ E) \ W.carrier, (disc q).carrier)
        (isOpen_biUnion fun q _ => (disc q).isOpen_openPart)
        ((hK.division.finite.union hK.division.finite').sdiff.isClosed_biUnion fun q _ =>
          (disc q).isClosed_carrier)
        (iUnion₂_mono fun q _ => (disc q).openPart_subset_carrier)
        ⟨hxS, fun h => by obtain ⟨q', hq', h'⟩ := mem_iUnion₂.1 h; exact hxd q' hq' h'⟩
        ⟨hqS, mem_biUnion (show q ∈ (V ∪ E) \ W.carrier from ⟨hq, hqW⟩) (hK.mem_openPart hq)⟩
      obtain ⟨q', hq', hpq⟩ := mem_iUnion₂.1 hpK
      refine ⟨connectedComponentIn (S \ O) x, isPreconnected_connectedComponentIn,
        mem_connectedComponentIn ⟨hxS, fun h => by
          obtain ⟨q', hq', h'⟩ := mem_iUnion₂.1 h; exact hxd q' hq' h'⟩,
        fun z hz => hSG (connectedComponentIn_subset _ _ hz).1,
        fun z hz q'' hq'' h => (connectedComponentIn_subset _ _ hz).2 (mem_biUnion hq'' h),
        q', hq', p, hp, ?_⟩
      refine ((disc q').openPart_union_rim.symm ▸ hpq :
        p ∈ (disc q').openPart ∪ (disc q').rim).resolve_left fun h => ?_
      exact (connectedComponentIn_subset _ _ hp).2 (mem_biUnion hq' h)

/-- **Drawings of divided nets which differ in one disc only may be made to agree outside it**, if
the disc misses the zones, its rim the points of the divisions, and outside each inner point of
the net is connected to a point of the division. -/
theorem exists_agreeing_drawings (hex : CanExchange Z P) (hdraw : CanDraw P) (hG : Net.IsNet G)
    (hG' : Net.IsNet G') (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D)
    (hKc : ∃ M, IsCarried D K M) (hK' : IsDrawnAlong P G' V' E' disc' K') (hK'r : K'.IsInRegion D)
    (hK'c : ∃ M, IsCarried D K' M) (W : Net.Disc X.carrier)
    (hzone : ∀ b, Disjoint (P.zone b).carrier W.carrier)
    (hoff : Disjoint (V ∪ E) W.rim) (hoff' : Disjoint (V' ∪ E') W.rim)
    (hsame : ∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E'))
    (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hreach : ∀ x ∈ G, x ∉ W.openPart → x ∈ (𝓡∂ 2).interior X.carrier →
      ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ W.openPart ∧
        (S ∩ (V ∪ E)).Nonempty) :
    ∃ (d₀ d₁ : X.carrier → Net.Disc X.carrier) (K₀ H : Network X),
      IsDrawnAlong P G V E d₀ K₀ ∧ IsDrawnAlong P G' V' E' d₁ H ∧
      HaveEqualVectors Z.map Z.unit D K K₀ ∧ HaveEqualVectors Z.map Z.unit D H K' ∧
      Network.AgreeOn D.height K₀ H (P.reach W.openPart)ᶜ ∧
      (∀ b, Disjoint (d₀ (X.bulkPt b)).carrier W.carrier ∧
        Disjoint (d₁ (X.bulkPt b)).carrier W.carrier) ∧
      (∀ q ∈ V ∪ E, (d₀ q).carrier ⊆ W.openPart ∨ Disjoint (d₀ q).carrier W.carrier) ∧
      ∀ q ∈ V' ∪ E', (d₁ q).carrier ⊆ W.openPart ∨ Disjoint (d₁ q).carrier W.carrier := by
  -- discs and cuts at the bulk insertions
  obtain ⟨U, t, hU⟩ := hK.exists_bulkDiscs hG W.isCompact_carrier hzone
  have hUW : ∀ b, Disjoint (U b).carrier W.carrier := fun b => (hU b).1.2.2.2.2.1
  have hUsub : ∀ b, (U b).carrier ⊆ (disc (X.bulkPt b)).carrier := fun b => (hU b).1.2.2.2.1
  have hUG : ∀ b, (V ∪ E) ∩ (U b).carrier ⊆ {X.bulkPt b} := fun b =>
    hK.inter_subset_singleton (hUsub b)
  have hUG' := fun b => disc_conditions_of_disjoint hsame hGG' (hUW b) (hUG b)
    (hU b).1.2.2.2.2.2.1 (hU b).1.2.2.2.2.2.2
  have hUint : ∀ b, (U b).carrier ⊆ (𝓡∂ 2).interior X.carrier := fun b =>
    (hUsub b).trans (hK.inner _ (hK.bulkPt_mem_union b) (X.bulkPt_interior b))
  -- matched drawings, then the second is made equal to the first outside
  obtain ⟨d₀, K₀, d₁, K₁, ⟨hK₀, hK₀r, hK₀c, hv⟩, ⟨hK₁, hK₁r, hK₁c, hv'⟩, hbd, hdd, h₀, h₁, -⟩ :=
    hK.exists_matched hex hdraw hG hG' hKr hKc hK' hK'r hK'c W hoff hoff' hsame hGG'
      isClosed_empty isClosed_empty (disjoint_empty _) (disjoint_empty _) U t
      (fun b => ⟨(hU b).1.1, (hU b).1.2.1, (hU b).1.2.2.1, hUint b,
        fun x hx => hK.zone_rest b x (hUsub b hx), Or.inr (hUW b)⟩)
      (fun b b' hne => (hK.apart _ (hK.bulkPt_mem_union b) _ (hK.bulkPt_mem_union b')
        fun e => hne (X.bulkPt_injective e)).mono (hUsub b) (hUsub b'))
      (fun b => ⟨hUG b, (hU b).1.2.2.2.2.2⟩) (fun b => (hUG' b).1)
      fun b => ⟨(hU b).2.1, fun ρ hρ => ⟨(hU b).2.2.1 ρ hρ, fun h => (hU b).2.2.1 ρ hρ
        (((hUG' b).2 _ (by
          rw [(U b).carrier_eq_image]
          exact mem_image_of_mem _ (polar_mem_disc (r := 0) (radius_lt_centre_of_interior
            (hUint b ((U b).openPart_subset_carrier (U b).centrePt_mem_openPart)))
            le_rfl le_rfl ⟨hρ.1.le, hρ.2⟩ _))).2 h)⟩, (hU b).2.2.2⟩
  obtain ⟨H, hH, -, -, hv₁, hag, -⟩ := hK₀.exists_agreeOn_outside (Z := Z) hK₀r hK₀c hK₁ hK₁r hK₁c
    hsame hGG' hreach hdd
    (fun q hq => ⟨fun h => (d₀ q).openPart_subset_carrier.trans ((h₀ q hq).1 h).1, (h₀ q hq).2⟩)
    fun q hq h => (d₁ q).openPart_subset_carrier.trans ((h₁ q hq).1 h).1
  exact ⟨d₀, d₁, K₀, H, hK₀, hH, hv, (hv₁ hex hG').trans hv', hag.symm,
    fun b => ⟨(hbd b).1 ▸ hUW b, (hbd b).2 ▸ hUW b⟩,
    fun q hq => (em (q ∈ W.carrier)).imp (fun h => ((h₀ q hq).1 h).1) (h₀ q hq).2,
    fun q hq => (em (q ∈ W.carrier)).imp (fun h => ((h₁ q hq).1 h).1) (h₁ q hq).2⟩

/-- **Divided nets which differ in an interior disc only have equal vectors**, if the disc misses
the zones and is cut cleanly, each point of either net in it is linked to the rim, the rim is
linked alike, and outside each point of the net is connected to a point of the division. -/
theorem haveEqualVectors_of_local (hdisc : IsDiscInvariant Z.map Z.unit D)
    (hex : CanExchange Z P) (hdraw : CanDraw P) (hG : Net.IsNet G) (hG' : Net.IsNet G')
    (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M)
    (hK' : IsDrawnAlong P G' V' E' disc' K') (hK'r : K'.IsInRegion D)
    (hK'c : ∃ M, IsCarried D K' M) (W : Net.Disc X.carrier)
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hzone : ∀ b, Disjoint (P.zone b).carrier W.carrier)
    (hoff : Disjoint (V ∪ E) W.rim) (hoff' : Disjoint (V' ∪ E') W.rim)
    (hsame : ∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E'))
    (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hreach : ∀ x ∈ G, x ∉ W.openPart → x ∈ (𝓡∂ 2).interior X.carrier →
      ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ W.openPart ∧
        (S ∩ (V ∪ E)).Nonempty)
    (hcut : Net.CutsCleanly ∅ G W) (hcut' : Net.CutsCleanly ∅ G' W)
    (hlink : ∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p)
    (hlink' : ∀ x ∈ G' ∩ W.carrier, ∃ p ∈ G' ∩ W.rim, Net.Linked G' W x p)
    (hiff : ∀ a ∈ G ∩ W.rim, ∀ b ∈ G ∩ W.rim, Net.Linked G W a b ↔ Net.Linked G' W a b) :
    HaveEqualVectors Z.map Z.unit D K K' := by
  obtain ⟨d₀, d₁, K₀, H, hK₀, hH, hv, hv', hag, hb, hs, hs'⟩ :=
    hK.exists_agreeing_drawings hex hdraw hG hG' hKr hKc hK' hK'r hK'c W hzone hoff hoff' hsame
      hGG' hreach
  refine (hv.trans ?_).trans hv'
  exact hK₀.haveEqualVectors_of_agree hdisc (hv.carried_iff.1 hKc) hH (hv'.carried_iff.2 hK'c) W hW
    (fun b => (hb b).1) (fun b => (hb b).2) hs hs' hag
    (fun x hx hxG => (hGG' x fun h => (mem_ball.1 h.2).ne (mem_sphere.1 hx.2)).self_of_nhds.1 hxG)
    hcut hcut' hlink hlink' hiff

end FRS.IsDrawnAlong

end DefectTQFT

end
