/-
Moves of divided nets in half discs on the boundary keep the vectors of their drawings.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Moves
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfPart

/-!
# Moves on the boundary

Given the invariance in half discs, drawn networks may be changed by moves in half discs centred
on the boundary: over such a disc a drawn network is nice.

## Main definitions

* `DefectTQFT.FRS.IsHalfDiscInvariant Z P`: networks nice over a half disc, equal outside and
  linked alike, have equal vectors.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.isHalfDiscPart`: drawn networks are nice over half discs.
* `DefectTQFT.FRS.canMoveOnBoundary`: the boundary move from the invariance in half discs.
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

/-- Two carried networks nice over one half disc centred on the boundary, which agree outside the
region over it and link its circle alike, have equal vectors. -/
def IsHalfDiscInvariant (Z : RTTheory k θ d) (P : Model D) : Prop :=
  ∀ W : Net.Disc X.carrier, W.centre 0 = 0 → markSet X ∩ W.carrier ⊆ {W.centrePt} →
    ∀ N N' : Network X, IsHalfDiscPart P N W → IsHalfDiscPart P N' W →
      Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ →
      (∀ a ∈ P.push ⁻¹' N.trace ∩ W.rim, ∀ b ∈ P.push ⁻¹' N.trace ∩ W.rim,
        Net.Linked (P.push ⁻¹' N.trace) W a b ↔ Net.Linked (P.push ⁻¹' N'.trace) W a b) →
      ∀ M M', IsCarried D N M → IsCarried D N' M' →
        fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M'

variable {Z : RTTheory k θ d} {P : Model D} {G V E G' V' E' : Set X.carrier}
  {disc disc' : X.carrier → Net.Disc X.carrier} {K H : Network X}

/-- Planarity near a set passes to its subsets. -/
theorem Network.IsPlanarNearBoundary.mono {N : Network X} {S T : Set X.carrier}
    (h : N.IsPlanarNearBoundary P T) (hST : S ⊆ T) : N.IsPlanarNearBoundary P S :=
  ⟨fun c q hq hm => h.coupon c q hq (P.reach_mono hST hm),
    fun r s hs hm => h.slice r s hs (P.reach_mono hST hm),
    fun r s hs hm => h.framing r s hs (P.reach_mono hST hm),
    fun r s hs hm hd => h.inner r s hs (P.reach_mono hST hm) hd,
    fun r s hs hm hd => h.line r s hs (P.reach_mono hST hm) hd,
    fun r s hs hm hd => h.outer r s hs (P.reach_mono hST hm) hd⟩

/-- The fixed part avoids the region over a set off the zones. -/
theorem Model.disjoint_fixedPart_reach (P : Model D) {S : Set X.carrier}
    (hS : ∀ b, Disjoint (P.zone b).carrier S) : Disjoint P.fixedPart (P.reach S) := by
  rw [disjoint_left]
  rintro x (h | h) hx
  · exact absurd (P.le_depth_of_mem_reach hx) (not_le.2 h)
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    have hz := (P.zone b).openPart_subset_carrier hb
    rw [← P.push_zone b x hz] at hx
    exact disjoint_left.1 (hS b) hz (P.push_mem_reach_iff.1 hx)

namespace IsDrawnAlong

/-- The ribbon of a boundary field starts at its insertion. -/
theorem strand_leg_zero (hK : IsDrawnAlong P G V E disc K) {b : X.Bdry}
    {r : Fin K.graph.ribbons} (hr : K.IsBoundaryLeg b r) : K.strand r 0 = (X.bdryPt b, 0) := by
  obtain ⟨r₀, hr₀, e⟩ := hK.leg b
  obtain ⟨c, hc, hget⟩ := hr
  obtain ⟨c₀, hc₀, hget₀⟩ := hr₀
  obtain ⟨f, -, hf⟩ := hK.field b
  rw [(hf c).1 hc] at hget
  rw [(hf c₀).1 hc₀, hget] at hget₀
  obtain rfl := (Prod.mk.inj (Option.some.inj hget₀)).1
  exact e

/-- A drawn network is nice over a half disc off the zones which contains or misses each open
small disc and which it cuts cleanly, linked to the circle. -/
theorem isHalfDiscPart_of_cuts (hK : IsDrawnAlong P G V E disc K) {W : Net.Disc X.carrier}
    (hzone : ∀ b, Disjoint (P.zone b).carrier W.carrier)
    (hsep : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ W.openPart ∨ Disjoint (disc q).openPart W.carrier)
    (hcut : Net.CutsCleanly (markSet X) (P.push ⁻¹' K.trace) W)
    (hlink : ∀ x ∈ P.push ⁻¹' K.trace ∩ W.carrier,
      ∃ p ∈ P.push ⁻¹' K.trace ∩ W.rim, Net.Linked (P.push ⁻¹' K.trace) W x p) :
    IsHalfDiscPart P K W := by
  have hfix := P.disjoint_fixedPart_reach hzone
  refine ⟨⟨(⋃ b, (P.zone b).carrier)ᶜ,
      (isClosed_iUnion_of_finite fun b => (P.zone b).isClosed_carrier).isOpen_compl,
      fun x hx h => ?_, hK.planar.mono (compl_subset_compl.2
        (iUnion_mono fun b => (P.zone b).openPart_subset_carrier)),
      fun x hx _ => hK.covered x hx⟩,
    fun b hb => ?_, fun c => ?_, hcut, hlink,
    fun r hr s hs => ⟨hK.module_line r hr s hs, hK.module_forward r hr s hs⟩,
    fun b r hr => ⟨?_, (hK.leg_line b r hr).1,
      fun s hs => ⟨hK.leg_depth b r hr s hs, (hK.leg_line b r hr).2 s hs⟩⟩,
    fun b _ => ?_, fun c b hc _ => ?_⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hzone b) hb hx
  · by_contra hfree
    have : K.graph.IsFree b := ⟨K.annular_eq b.1, fun c top hc => hfree ⟨c, top, hc⟩⟩
    exact disjoint_left.1 hfix (hK.free_end b this) hb
  · by_cases hc : K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones
    · exact Or.inr ((hfix.mono_left subset_union_right).mono_left hc)
    · obtain ⟨q, hq, hsub⟩ := hK.coupon_in_disc c hc
      exact (hsep q hq).imp (fun h => hsub.trans (P.reach_mono h))
        fun h => (P.disjoint_reach h).mono_left hsub
  · rw [hK.strand_leg_zero hr, (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)]
    norm_num
  · obtain ⟨c, hc, hiff⟩ := hK.field b
    exact ⟨c, (hiff c).2 rfl, hc⟩
  · obtain ⟨c', hc', hiff⟩ := hK.field b
    exact (hiff c).1 hc ▸ hc'

/-- **A drawn network is nice over a half disc** which contains or misses each small disc, avoids
the zones, and in which the net is linked to the circle. -/
theorem isHalfDiscPart (hK : IsDrawnAlong P G V E disc K) {W : Net.Disc X.carrier}
    (hzone : ∀ b, Disjoint (P.zone b).carrier W.carrier)
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hcut : Net.CutsCleanly (markSet X) G W)
    (hlink : ∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p) :
    IsHalfDiscPart P K W := by
  refine hK.isHalfDiscPart_of_cuts hzone (fun q hq => (hsep q hq).imp
      (fun h => (disc q).openPart_subset_carrier.trans h)
      fun h => h.mono_left (disc q).openPart_subset_carrier)
    (hK.cutsCleanly_preimage hsep hcut) fun x hx => ?_
  obtain ⟨h1, -⟩ := hK.linked_iff W (fun b => disjoint_left.1 (hzone b)
    (P.zone_centre b ▸ (P.zone b).openPart_subset_carrier (P.zone b).centrePt_mem_openPart))
    hsep hlink
  obtain ⟨p, hp, hxp⟩ := h1 x hx
  exact ⟨p, ⟨(hK.eventually_trace_iff_of_rim hsep hp.2).self_of_nhds.2 hp.1, hp.2⟩, hxp⟩

/-- The small disc of a point on the boundary is off the zones. -/
theorem disjoint_zone_disc (hK : IsDrawnAlong P G V E disc K) {q : X.carrier} (hq : q ∈ V ∪ E)
    {b : X.Bulk} (hb : X.bulkPt b ≠ q) : Disjoint (P.zone b).carrier (disc q).carrier :=
  (hK.apart _ (hK.bulkPt_mem_union b) q hq hb).mono_left
    ((hK.zone_subset b).trans (disc _).openPart_subset_carrier)

/-- **The content of the small disc of a point on the boundary** is nice over it. -/
theorem isHalfDiscPart_disc (hK : IsDrawnAlong P G V E disc K) {q : X.carrier} (hq : q ∈ V ∪ E)
    (hb : ∀ b, X.bulkPt b ≠ q) : IsHalfDiscPart P K (disc q) := by
  have hzone := fun b => hK.disjoint_zone_disc hq (hb b)
  refine hK.isHalfDiscPart_of_cuts hzone (fun q' hq' => ?_) ?_ fun x hx => ?_
  · rcases eq_or_ne q' q with rfl | h
    · exact Or.inl Subset.rfl
    · exact Or.inr ((hK.apart q' hq' q hq h).mono_left (disc q').openPart_subset_carrier)
  · refine Net.CutsCleanly.congr ⟨(hK.cuts q hq).finite, fun p hp hpM => ?_, (hK.cuts q hq).crossing⟩
      (U := interior {y | P.push y ∈ K.trace ↔ y ∈ G}) isOpen_interior
      (fun _ hx => mem_interior_iff_mem_nhds.2 (hK.trace_near q hq _ hx))
      (Set.ext fun _ => and_congr_left fun hy => (interior_subset hy).symm)
    obtain rfl : p = q := hK.marks_centre q hq ⟨hpM, (disc q).rim_subset_carrier hp.2⟩
    exact (mem_ball.1 (hK.mem_openPart hq).2).ne (mem_sphere.1 hp.2.2)
  obtain ⟨p, hpr, -, hpT⟩ := hK.exists_mem_rim_trace hq
  refine ⟨p, ⟨hpT, hpr⟩, ?_⟩
  have hz : Disjoint (disc q).carrier P.zones := disjoint_iUnion_right.2 fun b =>
    (hzone b).symm.mono_right (P.zone b).openPart_subset_carrier
  have hconn := hK.isPreconnected_preimage_disc hq
  rw [hz.sdiff_eq_left] at hconn
  exact hconn.subset_connectedComponentIn hx Subset.rfl ⟨hpT, (disc q).rim_subset_carrier hpr⟩

/-- **Drawings which agree outside the region over a half disc have equal vectors**, given the
invariance in half discs, if their nets cut it cleanly and link its circle alike. -/
theorem haveEqualVectors_of_agree_half (hhalf : IsHalfDiscInvariant Z P)
    (hK : IsDrawnAlong P G V E disc K) (hKc : ∃ M, IsCarried D K M)
    (hH : IsDrawnAlong P G' V' E' disc' H) (hHc : ∃ M, IsCarried D H M)
    (W : Net.Disc X.carrier) (hW : W.centre 0 = 0) (hM : markSet X ∩ W.carrier ⊆ {W.centrePt})
    (hzone : ∀ b, Disjoint (P.zone b).carrier W.carrier)
    (hs : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hs' : ∀ q ∈ V' ∪ E', (disc' q).carrier ⊆ W.openPart ∨ Disjoint (disc' q).carrier W.carrier)
    (hag : Network.AgreeOn D.height K H (P.reach W.openPart)ᶜ)
    (hrim : ∀ x ∈ W.rim, x ∈ G → x ∈ G')
    (hcut : Net.CutsCleanly (markSet X) G W) (hcut' : Net.CutsCleanly (markSet X) G' W)
    (hlink : ∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p)
    (hlink' : ∀ x ∈ G' ∩ W.carrier, ∃ p ∈ G' ∩ W.rim, Net.Linked G' W x p)
    (hiff : ∀ a ∈ G ∩ W.rim, ∀ b ∈ G ∩ W.rim, Net.Linked G W a b ↔ Net.Linked G' W a b) :
    HaveEqualVectors Z.map Z.unit D K H := by
  refine ⟨iff_of_true hKc hHc, fun M M' hM₀ hM₁ =>
    hhalf W hW hM K H (hK.isHalfDiscPart hzone hs hcut hlink)
      (hH.isHalfDiscPart hzone hs' hcut' hlink') hag ?_ M M' hM₀ hM₁⟩
  have hbulk : ∀ b, X.bulkPt b ∉ W.carrier := fun b => disjoint_left.1 (hzone b)
    (P.zone_centre b ▸ (P.zone b).openPart_subset_carrier (P.zone b).centrePt_mem_openPart)
  have hto : ∀ a ∈ P.push ⁻¹' K.trace ∩ W.rim, a ∈ G ∩ W.rim ∧ a ∈ G' ∩ W.rim := fun a ha => by
    have haG := (hK.eventually_trace_iff_of_rim hs ha.2).self_of_nhds.1 ha.1
    exact ⟨⟨haG, ha.2⟩, hrim a ha.2 haG, ha.2⟩
  intro a ha b hb
  rw [(hK.linked_iff W hbulk hs hlink).2 a (hto a ha).1 b (hto b hb).1,
    (hH.linked_iff W hbulk hs' hlink').2 a (hto a ha).2 b (hto b hb).2]
  exact hiff a (hto a ha).1 b (hto b hb).1

end IsDrawnAlong

/-- **The move on the boundary**, given the invariance in half discs. -/
theorem canMoveOnBoundary (hhalf : IsHalfDiscInvariant Z P) (hex : CanExchange Z P)
    (hdraw : CanDraw P) : CanMoveOnBoundary Z P := by
  intro G V E G' V' E' disc disc' K K' hG hG' hK hKr hKc hK' hK'r hK'c W hW hM hzone hoff hoff'
    hsame hGG' hreach hcut hcut' hlink hlink' hiff
  obtain ⟨d₀, d₁, K₀, H, hK₀, hH, hv, hv', hag, -, hs, hs'⟩ :=
    hK.exists_agreeing_drawings hex hdraw hG hG' hKr hKc hK' hK'r hK'c W hzone hoff hoff' hsame
      hGG' fun x hx hxW _ => hreach x hx hxW
  refine (hv.trans ?_).trans hv'
  exact hK₀.haveEqualVectors_of_agree_half hhalf (hv.carried_iff.1 hKc) hH
    (hv'.carried_iff.2 hK'c) W hW hM hzone hs hs' hag
    (fun x hx hxG => (hGG' x fun h => (mem_ball.1 h.2).ne (mem_sphere.1 hx.2)).self_of_nhds.1 hxG)
    hcut hcut' hlink hlink' hiff

end DefectTQFT.FRS

end
