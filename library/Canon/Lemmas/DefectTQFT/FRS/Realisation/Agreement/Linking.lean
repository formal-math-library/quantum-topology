/-
Linking in a drawn network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Local
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic

/-!
# Drawn networks link as their nets

Inside each small disc both the net and the network are connected and outside they are equal.  So
in a disc which contains or misses each small disc, the network links as the net does.

## Main results

* `DefectTQFT.Net.mem_connectedComponentIn_of_cells`: two sets equal outside cells in which the
  second is connected.
* `DefectTQFT.FRS.IsDrawnAlong.linked_iff`: linking in a disc without bulk insertions.
* `DefectTQFT.FRS.IsDrawnAlong.isPreconnected_outside_zones`: connectedness outside the zones.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

/-- Let two sets agree outside finitely many disjoint cells, the second be compact and connected
in each cell and the first reach the frontier of each.  Points outside the cells joined in the
first are joined in the second. -/
theorem Net.mem_connectedComponentIn_of_cells {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {A B : Set X} {s : Set ι} (hs : s.Finite) {O K : ι → Set X} (hO : ∀ i ∈ s, IsOpen (O i))
    (hOK : ∀ i ∈ s, O i ⊆ K i) (hK : ∀ i ∈ s, IsClosed (K i))
    (hKK : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j)) (hA : IsClosed A) (hB : IsCompact B)
    (hAB : ∀ x ∉ ⋃ i ∈ s, O i, x ∈ A ↔ x ∈ B) (hBK : ∀ i ∈ s, IsPreconnected (B ∩ K i))
    (hne : ∀ i ∈ s, ∃ x ∈ A, x ∈ K i ∧ x ∉ O i) {a b : X} (ha : a ∉ ⋃ i ∈ s, O i)
    (hb : b ∉ ⋃ i ∈ s, O i) (hab : b ∈ connectedComponentIn A a) :
    b ∈ connectedComponentIn B a := by
  have haA : a ∈ A := connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩
  have haB : a ∈ B := (hAB a ha).1 haA
  have hbB : b ∈ B := (hAB b hb).1 (connectedComponentIn_subset A a hab)
  by_contra hne'
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  obtain ⟨Z, hZ, haZ, hbZ⟩ : ∃ Z : Set B, IsClopen Z ∧ ⟨a, haB⟩ ∈ Z ∧ ⟨b, hbB⟩ ∉ Z := by
    by_contra h
    push Not at h
    refine hne' ?_
    rw [connectedComponentIn_eq_image haB]
    refine ⟨⟨b, hbB⟩, ?_, rfl⟩
    rw [connectedComponent_eq_iInter_isClopen]
    exact mem_iInter.2 fun Z => h _ Z.2.1 Z.2.2
  -- the parts of the first set beside the two parts of the second
  set part : Set B → Set X := fun Y => ((↑) '' Y) \ (⋃ i ∈ s, O i) ∪
    ⋃ i ∈ {i ∈ s | B ∩ K i ⊆ (↑) '' Y}, A ∩ K i with hpart
  have hclosed : ∀ {Y : Set B}, IsClosed Y → IsClosed (part Y) := fun hY =>
    ((hY.isCompact.image continuous_subtype_val).isClosed.sdiff (isOpen_biUnion hO)).union
      ((hs.subset (sep_subset _ _)).isClosed_biUnion fun i hi => hA.inter (hK i hi.1))
  have hout : ∀ i ∈ s, ∀ x ∈ K i, x ∉ O i → x ∉ ⋃ j ∈ s, O j := fun i hi x hx hxO h => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    rcases eq_or_ne j i with rfl | e
    exacts [hxO hxj, disjoint_left.1 (hKK j hj i hi e) (hOK j hj hxj) hx]
  have hYY : ∀ x, x ∈ ((↑) : B → X) '' Z → x ∈ ((↑) : B → X) '' Zᶜ → False := by
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    exact hy' (Subtype.ext e ▸ hy)
  have hcover : ∀ x ∈ A, x ∈ part Z ∨ x ∈ part Zᶜ := fun x hx => by
    by_cases hxO : x ∈ ⋃ i ∈ s, O i
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxO
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hBK i hi) ((↑) '' Z) ((↑) '' Zᶜ)
        (hZ.1.isCompact.image continuous_subtype_val).isClosed
        (hZ.compl.1.isCompact.image continuous_subtype_val).isClosed
        (fun y hy => by
          by_cases h : (⟨y, hy.1⟩ : B) ∈ Z
          exacts [Or.inl ⟨_, h, rfl⟩, Or.inr ⟨_, h, rfl⟩])
        (eq_empty_of_forall_notMem fun y hy => hYY y hy.2.1 hy.2.2) with h | h
      · exact Or.inl (Or.inr (mem_biUnion (show i ∈ {i ∈ s | _} from ⟨hi, h⟩)
          ⟨hx, hOK i hi hxi⟩))
      · exact Or.inr (Or.inr (mem_biUnion (show i ∈ {i ∈ s | _} from ⟨hi, h⟩)
          ⟨hx, hOK i hi hxi⟩))
    · by_cases h : (⟨x, (hAB x hxO).1 hx⟩ : B) ∈ Z
      exacts [Or.inl (Or.inl ⟨⟨_, h, rfl⟩, hxO⟩), Or.inr (Or.inl ⟨⟨_, h, rfl⟩, hxO⟩)]
  have hcell : ∀ {Y Y' : Set B}, (∀ x, x ∈ ((↑) : B → X) '' Y → x ∈ ((↑) : B → X) '' Y' → False) →
      ∀ x ∈ part Y, ∀ i ∈ s, B ∩ K i ⊆ (↑) '' Y' → x ∉ A ∩ K i := by
    rintro Y Y' hd x (⟨hxY, hxO⟩ | hx) i hi hsub ⟨hxA, hxK⟩
    · exact hd x hxY (hsub ⟨(hAB x hxO).1 hxA, hxK⟩)
    · obtain ⟨j, ⟨hj, hjY⟩, -, hxj⟩ := mem_iUnion₂.1 hx
      rcases eq_or_ne j i with rfl | e
      · obtain ⟨y, hyA, hyK, hyO⟩ := hne j hj
        have hy : y ∈ B ∩ K j := ⟨(hAB y (hout j hj y hyK hyO)).1 hyA, hyK⟩
        exact hd y (hjY hy) (hsub hy)
      · exact disjoint_left.1 (hKK j hj i hi e) hxj hxK
  have hdisj : ∀ x ∈ part Z, x ∉ part Zᶜ := fun x hx hx' => by
    rcases hx' with ⟨hxY, hxO⟩ | hx'
    · rcases hx with ⟨hxY', -⟩ | hx
      · exact hYY x hxY' hxY
      · obtain ⟨i, ⟨hi, hiY⟩, hxi⟩ := mem_iUnion₂.1 hx
        exact hcell (fun y h h' => hYY y h' h) x (Or.inl ⟨hxY, hxO⟩) i hi hiY hxi
    · obtain ⟨i, ⟨hi, hiY⟩, hxi⟩ := mem_iUnion₂.1 hx'
      exact hcell hYY x hx i hi hiY hxi
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    (part Z) (part Zᶜ) (hclosed hZ.1) (hclosed hZ.compl.1)
    ((connectedComponentIn_subset A a).trans hcover)
    (eq_empty_of_forall_notMem fun x hx => hdisj x hx.2.1 hx.2.2) with h | h
  · exact hdisj b (h hab) (Or.inl ⟨⟨_, hbZ, rfl⟩, hb⟩)
  · exact hdisj a (Or.inl ⟨⟨_, haZ, rfl⟩, ha⟩) (h (mem_connectedComponentIn haA))

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}

namespace IsDrawnAlong

variable (hK : IsDrawnAlong P G V E disc K)
include hK

/-- In a small disc, outside the zones, the points of the network are connected. -/
theorem isPreconnected_preimage_disc {q : X.carrier} (hq : q ∈ V ∪ E) :
    IsPreconnected (P.push ⁻¹' K.trace ∩ ((disc q).carrier \ P.zones)) := by
  rw [← P.isClosedEmbedding_push.isInducing.isPreconnected_image, image_preimage_inter]
  exact hK.connected q hq

/-- In a disc which contains or misses each small disc, outside the open small discs inside it
the network is the pushed net. -/
theorem preimage_trace_iff {W : Net.Disc X.carrier}
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    {x : X.carrier} (hx : x ∈ W.carrier)
    (hxO : x ∉ ⋃ q ∈ {q ∈ V ∪ E | (disc q).carrier ⊆ W.openPart}, (disc q).openPart) :
    x ∈ P.push ⁻¹' K.trace ↔ x ∈ G := by
  refine hK.trace_eq x fun h => ?_
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 h
  rcases hsep q hq with hs | hs
  · exact hxO (mem_biUnion (show q ∈ {q ∈ V ∪ E | _} from ⟨hq, hs⟩) hxq)
  · exact disjoint_left.1 hs ((disc q).openPart_subset_carrier hxq) hx

/-- Each small disc has a point of the net and of the network on its rim. -/
theorem exists_mem_rim_trace {q : X.carrier} (hq : q ∈ V ∪ E) :
    ∃ p ∈ (disc q).rim, p ∈ G ∧ P.push p ∈ K.trace := by
  obtain ⟨n, θ, hstar⟩ := hK.star q hq
  obtain ⟨p, hp, hpr⟩ := hstar.exists_mem_rim
  exact ⟨p, hpr, hp.1, ((hK.trace_near q hq p hpr).self_of_nhds).2 hp.1⟩

/-- The net is closed: outside the small discs it is the network, inside it is a star. -/
theorem isClosed_net : IsClosed G := by
  have he : G = P.push ⁻¹' K.trace \ (⋃ q ∈ V ∪ E, (disc q).openPart) ∪
      ⋃ q ∈ V ∪ E, G ∩ (disc q).carrier := by
    ext x
    refine ⟨fun hx => ?_, fun h => ?_⟩
    · by_cases hO : x ∈ ⋃ q ∈ V ∪ E, (disc q).openPart
      · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hO
        exact Or.inr (mem_biUnion hq ⟨hx, (disc q).openPart_subset_carrier hxq⟩)
      · exact Or.inl ⟨(hK.trace_eq x hO).2 hx, hO⟩
    · rcases h with h | h
      · exact (hK.trace_eq x h.2).1 h.1
      · obtain ⟨q, -, hx, -⟩ := mem_iUnion₂.1 h
        exact hx
  rw [he]
  refine ((K.isClosed_trace.preimage P.continuous_push).sdiff
    (isOpen_biUnion fun q _ => (disc q).isOpen_openPart)).union
    ((hK.division.finite.union hK.division.finite').isClosed_biUnion fun q hq => ?_)
  obtain ⟨n, θ, hstar⟩ := hK.star q hq
  rw [hstar.inter_carrier_eq]
  exact (((isCompact_closedBall _ _).of_isClosed_subset (Net.isClosed_rays hstar.continuous)
    (Net.rays_subset_closedBall _ _ (disc q).radius_pos.le)).image_of_continuousOn
    ((disc q).continuousOn_coord_symm.mono (subset_inter
      (Net.rays_subset_closedBall _ _ (disc q).radius_pos.le) hstar.rays_subset_upper))).isClosed

/-- **A drawn network links as its net** in a disc without bulk insertions which contains or
misses each small disc. -/
theorem linked_iff (W : Net.Disc X.carrier)
    (hbulk : ∀ b, X.bulkPt b ∉ W.carrier)
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hlink : ∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p) :
    (∀ x ∈ P.push ⁻¹' K.trace ∩ W.carrier,
      ∃ p ∈ G ∩ W.rim, Net.Linked (P.push ⁻¹' K.trace) W x p) ∧
    ∀ a ∈ G ∩ W.rim, ∀ b ∈ G ∩ W.rim,
      (Net.Linked (P.push ⁻¹' K.trace) W a b ↔ Net.Linked G W a b) := by
  set s := {q ∈ V ∪ E | (disc q).carrier ⊆ W.openPart} with hs
  have hsfin : s.Finite := (hK.division.finite.union hK.division.finite').subset (sep_subset _ _)
  have hFc : IsClosed (P.push ⁻¹' K.trace) := K.isClosed_trace.preimage P.continuous_push
  have hAB : ∀ x ∉ ⋃ q ∈ s, (disc q).openPart,
      x ∈ G ∩ W.carrier ↔ x ∈ P.push ⁻¹' K.trace ∩ W.carrier := fun x hx =>
    and_congr_left fun hxW => (hK.preimage_trace_iff hsep hxW hx).symm
  have hsub : ∀ q ∈ s, (disc q).carrier ⊆ W.carrier := fun q hq =>
    hq.2.trans W.openPart_subset_carrier
  have hFK : ∀ q ∈ s, IsPreconnected (P.push ⁻¹' K.trace ∩ W.carrier ∩ (disc q).carrier) := by
    intro q hq
    rw [inter_assoc, inter_eq_right.2 (hsub q hq)]
    have hz : Disjoint (disc q).carrier P.zones := disjoint_iUnion_right.2 fun b => by
      refine (hK.apart q hq.1 _ (hK.bulkPt_mem_union b) fun e => hbulk b ?_).mono_right
        ((P.zone b).openPart_subset_carrier.trans
          ((hK.zone_subset b).trans (disc _).openPart_subset_carrier))
      exact hsub q hq ((disc q).openPart_subset_carrier (e ▸ hK.mem_openPart hq.1))
    have := hK.isPreconnected_preimage_disc hq.1
    rwa [hz.sdiff_eq_left] at this
  have hGK : ∀ q ∈ s, IsPreconnected (G ∩ W.carrier ∩ (disc q).carrier) := fun q hq => by
    rw [inter_assoc, inter_eq_right.2 (hsub q hq)]
    obtain ⟨n, θ, hstar⟩ := hK.star q hq.1
    exact hstar.isConnected_inter_carrier.isPreconnected
  have hne : ∀ q ∈ s, ∃ x, (x ∈ G ∩ W.carrier ∧ x ∈ P.push ⁻¹' K.trace ∩ W.carrier) ∧
      x ∈ (disc q).carrier ∧ x ∉ (disc q).openPart := fun q hq => by
    obtain ⟨p, hpr, hpG, hpF⟩ := hK.exists_mem_rim_trace hq.1
    have hpc := (disc q).rim_subset_carrier hpr
    exact ⟨p, ⟨⟨hpG, hsub q hq hpc⟩, ⟨hpF, hsub q hq hpc⟩⟩, hpc,
      fun h => (Metric.mem_ball.1 h.2).ne (Metric.mem_sphere.1 hpr.2)⟩
  have hWout : ∀ p ∈ W.rim, p ∉ ⋃ q ∈ s, (disc q).openPart := fun p hp h => by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 h
    exact (Metric.mem_ball.1 (hq.2 ((disc q).openPart_subset_carrier hpq)).2).ne
      (Metric.mem_sphere.1 hp.2)
  have hkey : ∀ {a b : X.carrier}, a ∉ ⋃ q ∈ s, (disc q).openPart →
      b ∉ ⋃ q ∈ s, (disc q).openPart → Net.Linked G W a b →
      Net.Linked (P.push ⁻¹' K.trace) W a b := fun ha hb hab =>
    Net.mem_connectedComponentIn_of_cells hsfin (fun q _ => (disc q).isOpen_openPart)
      (fun q _ => (disc q).openPart_subset_carrier) (fun q _ => (disc q).isClosed_carrier)
      (fun q hq q' hq' e => hK.apart q hq.1 q' hq'.1 e) (hK.isClosed_net.inter W.isClosed_carrier)
      (W.isCompact_carrier.inter_left hFc) hAB hFK
      (fun q hq => (hne q hq).imp fun x hx => ⟨hx.1.1, hx.2⟩) ha hb hab
  refine ⟨fun x hx => ?_, fun a ha b hb => ⟨fun hab => ?_, hkey (hWout a ha.2) (hWout b hb.2)⟩⟩
  · by_cases hxO : x ∈ ⋃ q ∈ s, (disc q).openPart
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hxO
      obtain ⟨y, ⟨hyA, hyB⟩, hyK, hyO⟩ := hne q hq
      obtain ⟨p, hp, hyp⟩ := hlink y hyA
      have hxy : Net.Linked (P.push ⁻¹' K.trace) W x y :=
        (hFK q hq).subset_connectedComponentIn ⟨hx, (disc q).openPart_subset_carrier hxq⟩
          inter_subset_left ⟨hyB, hyK⟩
      refine ⟨p, hp, hxy.trans (hkey (fun h => ?_) (hWout p hp.2) hyp)⟩
      obtain ⟨q', hq', hy'⟩ := mem_iUnion₂.1 h
      rcases eq_or_ne q' q with rfl | e
      exacts [hyO hy', disjoint_left.1 (hK.apart q' hq'.1 q hq.1 e)
        ((disc q').openPart_subset_carrier hy') hyK]
    · obtain ⟨p, hp, hxp⟩ := hlink x ((hAB x hxO).2 hx)
      exact ⟨p, hp, hkey hxO (hWout p hp.2) hxp⟩
  · exact Net.mem_connectedComponentIn_of_cells hsfin (fun q _ => (disc q).isOpen_openPart)
      (fun q _ => (disc q).openPart_subset_carrier) (fun q _ => (disc q).isClosed_carrier)
      (fun q hq q' hq' e => hK.apart q hq.1 q' hq'.1 e) (hFc.inter W.isClosed_carrier)
      (W.isCompact_carrier.inter_left hK.isClosed_net) (fun x hx => (hAB x hx).symm) hGK
      (fun q hq => (hne q hq).imp fun x hx => ⟨hx.1.2, hx.2⟩) (hWout a ha.2) (hWout b hb.2) hab

/-- **Outside the zones and an open set off the discs** the network is connected in a disc
where the net is. -/
theorem isPreconnected_outside_zones_sdiff (W : Net.Disc X.carrier) {O : Set X.carrier}
    (hO : IsOpen O) (hoff : ∀ q ∈ V ∪ E, Disjoint (disc q).carrier O)
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hconn : IsPreconnected ((G ∩ W.carrier) \ O)) :
    IsPreconnected (((P.push ⁻¹' K.trace ∩ W.carrier) \ P.zones) \ O) := by
  set s := {q ∈ V ∪ E | (disc q).carrier ⊆ W.openPart} with hs
  have hsfin : s.Finite := (hK.division.finite.union hK.division.finite').subset (sep_subset _ _)
  have hFc : IsClosed (P.push ⁻¹' K.trace) := K.isClosed_trace.preimage P.continuous_push
  set B := ((P.push ⁻¹' K.trace ∩ W.carrier) \ P.zones) \ O with hB
  have hAB : ∀ x ∉ ⋃ q ∈ s, (disc q).openPart, x ∈ (G ∩ W.carrier) \ O ↔ x ∈ B := fun x hx => by
    refine ⟨fun ⟨h, ho⟩ => ⟨⟨⟨(hK.preimage_trace_iff hsep h.2 hx).2 h.1, h.2⟩, fun hz => ?_⟩, ho⟩,
      fun ⟨h, ho⟩ => ⟨⟨(hK.preimage_trace_iff hsep h.1.2 hx).1 h.1.1, h.1.2⟩, ho⟩⟩
    obtain ⟨b, hz⟩ := mem_iUnion.1 hz
    have hzd := hK.zone_subset b ((P.zone b).openPart_subset_carrier hz)
    rcases hsep _ (hK.bulkPt_mem_union b) with h' | h'
    · exact hx (mem_biUnion (show X.bulkPt b ∈ s from ⟨hK.bulkPt_mem_union b, h'⟩) hzd)
    · exact disjoint_left.1 h' ((disc _).openPart_subset_carrier hzd) h.2
  have hBK : ∀ q ∈ s, IsPreconnected (B ∩ (disc q).carrier) := fun q hq => by
    suffices B ∩ (disc q).carrier = P.push ⁻¹' K.trace ∩ ((disc q).carrier \ P.zones) by
      rw [this]
      exact hK.isPreconnected_preimage_disc hq.1
    ext x
    exact ⟨fun h => ⟨h.1.1.1.1, h.2, h.1.1.2⟩,
      fun h => ⟨⟨⟨⟨h.1, W.openPart_subset_carrier (hq.2 h.2.1)⟩, h.2.2⟩,
        disjoint_left.1 (hoff q hq.1) h.2.1⟩, h.2.1⟩⟩
  have hne : ∀ q ∈ s, ∃ x ∈ (G ∩ W.carrier) \ O,
      x ∈ (disc q).carrier ∧ x ∉ (disc q).openPart := by
    intro q hq
    obtain ⟨p, hpr, hpG, -⟩ := hK.exists_mem_rim_trace hq.1
    have hpc := (disc q).rim_subset_carrier hpr
    exact ⟨p, ⟨⟨hpG, W.openPart_subset_carrier (hq.2 hpc)⟩,
      disjoint_left.1 (hoff q hq.1) hpc⟩, hpc,
      fun h => (Metric.mem_ball.1 h.2).ne (Metric.mem_sphere.1 hpr.2)⟩
  -- every point is joined to one outside the cells
  have hex : ∀ x ∈ B, ∃ y ∈ connectedComponentIn B x,
      y ∉ ⋃ q ∈ s, (disc q).openPart := fun x hx => by
    by_cases hxO : x ∈ ⋃ q ∈ s, (disc q).openPart
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hxO
      obtain ⟨y, hyA, hyK, hyO⟩ := hne q hq
      have hyout : y ∉ ⋃ q ∈ s, (disc q).openPart := fun h => by
        obtain ⟨q', hq', hy'⟩ := mem_iUnion₂.1 h
        rcases eq_or_ne q' q with rfl | e
        exacts [hyO hy', disjoint_left.1 (hK.apart q' hq'.1 q hq.1 e)
          ((disc q').openPart_subset_carrier hy') hyK]
      exact ⟨y, (hBK q hq).subset_connectedComponentIn ⟨hx, (disc q).openPart_subset_carrier hxq⟩
        inter_subset_left ⟨(hAB y hyout).1 hyA, hyK⟩, hyout⟩
    · exact ⟨x, mem_connectedComponentIn hx, hxO⟩
  refine isPreconnected_of_forall_pair fun x hx x' hx' =>
    ⟨connectedComponentIn B x, connectedComponentIn_subset B x, mem_connectedComponentIn hx, ?_,
      isPreconnected_connectedComponentIn⟩
  obtain ⟨y, hy, hyO⟩ := hex x hx
  obtain ⟨y', hy', hyO'⟩ := hex x' hx'
  have hmem : ∀ {z}, z ∈ B → z ∉ ⋃ q ∈ s, (disc q).openPart →
      z ∈ (G ∩ W.carrier) \ O := fun hz hzO =>
    (hAB _ hzO).2 hz
  have hyy : y' ∈ connectedComponentIn B y :=
    Net.mem_connectedComponentIn_of_cells hsfin (fun q _ => (disc q).isOpen_openPart)
      (fun q _ => (disc q).openPart_subset_carrier) (fun q _ => (disc q).isClosed_carrier)
      (fun q hq q' hq' e => hK.apart q hq.1 q' hq'.1 e)
      ((hK.isClosed_net.inter W.isClosed_carrier).sdiff hO)
      (((W.isCompact_carrier.inter_left hFc).diff
        (isOpen_iUnion fun b => (P.zone b).isOpen_openPart)).diff hO) hAB hBK hne hyO hyO'
      (hconn.subset_connectedComponentIn (hmem (connectedComponentIn_subset B x hy) hyO)
        Subset.rfl (hmem (connectedComponentIn_subset B x' hy') hyO'))
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq hyy, ← connectedComponentIn_eq hy']
  exact mem_connectedComponentIn hx'

/-- **Outside the zones** the network is connected in a disc where the net is. -/
theorem isPreconnected_outside_zones (W : Net.Disc X.carrier)
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hconn : IsPreconnected (G ∩ W.carrier)) :
    IsPreconnected ((P.push ⁻¹' K.trace ∩ W.carrier) \ P.zones) := by
  simpa using hK.isPreconnected_outside_zones_sdiff W (O := ∅) isOpen_empty
    (fun _ _ => disjoint_empty _) hsep (by simpa using hconn)

/-- **Around a bulk insertion** the network outside its zone is connected where the net is. -/
theorem isPreconnected_outside_zone (W : Net.Disc X.carrier) (b : X.Bulk)
    (hb : ∀ b', X.bulkPt b' ∈ W.carrier → b' = b)
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hconn : IsPreconnected (G ∩ W.carrier)) :
    IsPreconnected ((P.push ⁻¹' K.trace ∩ W.carrier) \ (P.zone b).openPart) := by
  suffices (P.push ⁻¹' K.trace ∩ W.carrier) \ (P.zone b).openPart =
      (P.push ⁻¹' K.trace ∩ W.carrier) \ P.zones by
    rw [this]
    exact hK.isPreconnected_outside_zones W hsep hconn
  ext x
  refine ⟨fun h => ⟨h.1, fun hz => ?_⟩, fun h => ⟨h.1, fun hz => h.2 (mem_iUnion.2 ⟨b, hz⟩)⟩⟩
  obtain ⟨b', hb'⟩ := mem_iUnion.1 hz
  have hd := hK.zone_subset b' ((P.zone b').openPart_subset_carrier hb')
  rcases hsep _ (hK.bulkPt_mem_union b') with h' | h'
  · obtain rfl := hb b' (W.openPart_subset_carrier (h' ((disc _).openPart_subset_carrier
      (hK.mem_openPart (hK.bulkPt_mem_union b')))))
    exact h.2 hb'
  · exact disjoint_left.1 h' ((disc _).openPart_subset_carrier hd) h.1.2

end IsDrawnAlong

end FRS

end DefectTQFT

end
