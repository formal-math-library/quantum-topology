/-
Drawn networks in pushed discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Linking
import Canon.Lemmas.DefectTQFT.FRS.Realisation.PushedDisc

/-!
# Drawn networks as disc parts

Over an interior disc which contains or misses each small disc and has no bulk insertion, a drawn
network is planar, free of ends and linked to the circle in the pushed disc.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.isDiscPart`: the disc part.
* `DefectTQFT.FRS.IsDrawnAlong.isDiscPart_disc`: for the small disc of an inner point.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Linking is carried along injective embeddings. -/
theorem Net.linked_image {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {f : X → X} (hf : Continuous f) {T : Set X} {W W' : Net.Disc X}
    (hcarr : W'.carrier = f '' W.carrier) {a b : X} (h : Net.Linked (f ⁻¹' T) W a b) :
    Net.Linked T W' (f a) (f b) := by
  have hsub : f '' connectedComponentIn (f ⁻¹' T ∩ W.carrier) a ⊆ T ∩ W'.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hz
    exact ⟨h1, hcarr.symm ▸ mem_image_of_mem f h2⟩
  exact (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, h⟩)))
    hsub (mem_image_of_mem f h)

/-- Linking in the image of a disc under an embedding is linking in the disc. -/
theorem Net.linked_image_iff {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {f : X → X} (hf : Topology.IsEmbedding f) {T : Set X}
    {W W' : Net.Disc X} (hcarr : W'.carrier = f '' W.carrier) {a b : X} :
    Net.Linked T W' (f a) (f b) ↔ Net.Linked (f ⁻¹' T) W a b := by
  refine ⟨fun h => ?_, Net.linked_image hf.continuous hcarr⟩
  set C := connectedComponentIn (T ∩ W'.carrier) (f a) with hC
  have hrange : C ⊆ range f := fun x hx => by
    have := (connectedComponentIn_subset _ _ hx).2
    rw [hcarr] at this
    exact image_subset_range f _ this
  have hpre : IsPreconnected (f ⁻¹' C) := by
    rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset hrange]
    exact isPreconnected_connectedComponentIn
  have hsub : f ⁻¹' C ⊆ f ⁻¹' T ∩ W.carrier := fun x hx => by
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hx
    rw [hcarr, hf.injective.mem_set_image] at h2
    exact ⟨h1, h2⟩
  exact hpre.subset_connectedComponentIn
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨f b, h⟩)) hsub h

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}

namespace IsDrawnAlong

variable (hK : IsDrawnAlong P G V E disc K)
include hK

/-- Deep points away from the bulk discs are pushed points outside the zones. -/
theorem mem_reach_rest_of_one_lt {x : X.carrier} (h : 1 < P.depth x)
    (hb : ∀ b, x ∉ (disc (X.bulkPt b)).carrier) : x ∈ P.reach P.zonesᶜ :=
  P.mem_reach_compl_zones (by linarith) fun hz => by
    obtain ⟨b, hz⟩ := mem_iUnion.1 hz
    exact hb b ((disc _).openPart_subset_carrier
      (hK.zone_subset b ((P.zone b).openPart_subset_carrier hz)))

/-- A coupon at a deep point away from the bulk discs is that of an inner point or reaches the
line. -/
theorem exists_coupon_disc {c : Fin K.graph.coupons} {p : ℝ × ℝ}
    (hp : p ∈ RibbonGraphB.unitSquare) (h : 1 < P.depth (K.plaque c p))
    (hb : ∀ b, K.plaque c p ∉ (disc (X.bulkPt b)).carrier) :
    ∃ q ∈ V ∪ E, K.plaque c p ∈ P.push '' (disc q).openPart ∧
      K.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach (disc q).openPart ∧
        ((K.IsFanOrEdge c ∧ ∀ p' ∈ RibbonGraphB.unitSquare, 1 < P.depth (K.plaque c p')) ∨
          ∃ y ∈ (disc q).openPart, y ∈ (𝓡∂ 2).boundary X.carrier) := by
  have hnz : ¬ K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones := fun hz => by
    obtain ⟨b, hz⟩ := mem_iUnion.1 (hz (mem_image_of_mem _ hp))
    exact hb b ((disc _).openPart_subset_carrier
      (hK.zone_subset b ((P.zone b).openPart_subset_carrier hz)))
  obtain ⟨q, hq, hsub⟩ := hK.coupon_in_disc c hnz
  have hpq : K.plaque c p ∈ P.push '' (disc q).openPart := by
    rcases hsub (mem_image_of_mem _ hp) with h' | ⟨-, h', -⟩
    exacts [h', absurd h' (not_lt.2 h.le)]
  refine ⟨q, hq, hpq, hsub, ?_⟩
  rcases hK.planar.coupon c p hp (hK.mem_reach_rest_of_one_lt h hb) with h' | ⟨-, x₀, hx₀, hcr, -⟩
  · exact Or.inl h'
  obtain ⟨p', hp', hd⟩ : ∃ p' ∈ RibbonGraphB.unitSquare, P.depth (K.plaque c p') = 1 := by
    exact ⟨(x₀, 0), ⟨Ioo_subset_Icc_self hx₀, left_mem_Icc.2 zero_le_one⟩,
      ((hcr _ ⟨Ioo_subset_Icc_self hx₀, left_mem_Icc.2 zero_le_one⟩).1).2 rfl⟩
  refine Or.inr ⟨P.proj (K.plaque c p'),
    P.proj_mem_of_mem_reach (hsub (mem_image_of_mem _ hp')) hd.le, P.proj_mem_boundary hd.le⟩

/-- **A drawn network in a pushed interior disc.** -/
theorem isDiscPart {W W' : Net.Disc X.carrier} (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hcentre : W'.centre = W.centre) (hcarr : W'.carrier = P.push '' W.carrier)
    (hopen : W'.openPart = P.push '' W.openPart) (hrim : W'.rim = P.push '' W.rim)
    (hsrc : W'.chart.source ⊆ P.push '' (W.chart.source ∩ (𝓡∂ 2).interior X.carrier))
    (hcoord : ∀ x ∈ W.chart.source ∩ (𝓡∂ 2).interior X.carrier,
      P.push x ∈ W'.chart.source ∧ W'.coord (P.push x) = W.coord x)
    (hsep : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ W.openPart ∨ Disjoint (disc q).openPart W.carrier)
    (hbulk : ∀ b, Disjoint (disc (X.bulkPt b)).carrier W.carrier)
    (hcut : Net.CutsCleanly ∅ G W)
    (hnear : ∀ x ∈ W.rim, ∀ᶠ y in 𝓝 x, P.push y ∈ K.trace ↔ y ∈ G)
    (hlink : ∀ x ∈ P.push ⁻¹' K.trace ∩ W.carrier,
      ∃ p ∈ P.push ⁻¹' K.trace ∩ W.rim, Net.Linked (P.push ⁻¹' K.trace) W x p) :
    IsDiscPart K W' := by
  have hdeep : ∀ x ∈ W'.carrier, 1 < P.depth x ∧ ∀ b, x ∉ (disc (X.bulkPt b)).carrier := by
    rw [hcarr]
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨P.one_lt_depth_push (hW hy), fun b hb => disjoint_left.1 (hbulk b) ?_ hy⟩
    rwa [← P.injective_push (hK.zone_rest b _ hb)]
  -- the coupons of the disc lie in it
  have hcoupon : ∀ c, ∀ p ∈ RibbonGraphB.unitSquare, K.plaque c p ∈ W'.carrier →
      K.plaque c '' RibbonGraphB.unitSquare ⊆ W'.openPart ∧
        ∀ p' ∈ RibbonGraphB.unitSquare, 1 < P.depth (K.plaque c p') := by
    intro c p hp hpW
    obtain ⟨hd, hb⟩ := hdeep _ hpW
    obtain ⟨q, hq, ⟨y, hy, hey⟩, hsub, hcases⟩ := hK.exists_coupon_disc hp hd hb
    have hyW : y ∈ W.carrier := by
      obtain ⟨z, hz, hez⟩ := hcarr ▸ hpW
      exact P.injective_push (hey.trans hez.symm) ▸ hz
    have hqW : (disc q).openPart ⊆ W.openPart :=
      (hsep q hq).resolve_right fun h => disjoint_left.1 h hy hyW
    have hfan : ∀ p' ∈ RibbonGraphB.unitSquare, 1 < P.depth (K.plaque c p') := by
      rcases hcases with h | ⟨z, hz, hzb⟩
      · exact h.2
      · exact absurd (hW (W.openPart_subset_carrier (hqW hz)))
          (by rw [← ModelWithCorners.compl_boundary]; exact fun hi => hi hzb)
    refine ⟨?_, hfan⟩
    rintro _ ⟨p', hp', rfl⟩
    rcases hsub (mem_image_of_mem _ hp') with ⟨z, hz, hez⟩ | ⟨-, h1, -⟩
    · exact hopen.symm ▸ ⟨z, hqW hz, hez⟩
    · exact absurd h1 (not_lt.2 (hfan p' hp').le)
  refine ⟨?_, fun b hb => ?_, fun c => ?_, ?_, fun x hx => ?_⟩
  · -- planar near the disc
    set Z : Set X.carrier := (⋃ b, (disc (X.bulkPt b)).carrier) ∪
      ⋃ c ∈ {c | ∃ p ∈ RibbonGraphB.unitSquare, P.depth (K.plaque c p) ≤ 1},
        K.plaque c '' RibbonGraphB.unitSquare
    have hZ : IsClosed Z := (isClosed_iUnion_of_finite fun b => (disc _).isClosed_carrier).union
      ((Set.toFinite _).isClosed_biUnion fun c _ => (K.isCompact_image_plaque c).isClosed)
    refine ⟨{x | 1 < P.depth x} \ Z, (isOpen_lt continuous_const P.continuous_depth).sdiff hZ,
      fun x hx => ⟨(hdeep x hx).1, ?_⟩, ?_⟩
    · rintro (h | h)
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        exact (hdeep x hx).2 b hb
      · obtain ⟨c, ⟨p', hp', hd⟩, p, hp, rfl⟩ := mem_iUnion₂.1 h
        exact absurd ((hcoupon c p hp hx).2 p' hp') (not_lt.2 hd)
    have hU : ∀ x, 1 < P.depth x → x ∉ Z → x ∈ P.reach P.zonesᶜ := fun x h1 h2 =>
      hK.mem_reach_rest_of_one_lt h1 fun b hb => h2 (Or.inl (mem_iUnion.2 ⟨b, hb⟩))
    refine ⟨fun c p hp hpU => ?_, fun c p hp hpU => ?_,
      fun r s hs h => hK.planar.slice r s hs (hU _ h.1 h.2),
      fun r s hs h => hK.planar.framing r s hs (hU _ h.1 h.2),
      fun r s hs h => hK.planar.inner r s hs (hU _ h.1 h.2) h.1⟩
    · have hall : ∀ p' ∈ RibbonGraphB.unitSquare, 1 < P.depth (K.plaque c p') := fun p' hp' =>
        not_le.1 fun h => hpU.2 (Or.inr (mem_biUnion (show c ∈ {c | _} from ⟨p', hp', h⟩)
          (mem_image_of_mem _ hp)))
      obtain ⟨q, hq, -, hsub, -⟩ :=
        hK.exists_coupon_disc hp hpU.1 fun b hb => hpU.2 (Or.inl (mem_iUnion.2 ⟨b, hb⟩))
      rintro _ ⟨p', hp', rfl⟩
      refine ⟨hall p' hp', ?_⟩
      rintro (h | h)
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        rcases eq_or_ne q (X.bulkPt b) with rfl | hne
        · rcases hsub (mem_image_of_mem _ hp) with ⟨z, hz, hez⟩ | ⟨-, h1, -⟩
          · rw [hK.zone_rest b z ((disc _).openPart_subset_carrier hz)] at hez
            exact hpU.2 (Or.inl (mem_iUnion.2 ⟨b, hez ▸ (disc _).openPart_subset_carrier hz⟩))
          · exact absurd h1 (not_lt.2 (hall p hp).le)
        · refine disjoint_left.1 (P.disjoint_reach
            (hK.apart q hq _ (hK.bulkPt_mem_union b) hne))
            (P.reach_mono (disc q).openPart_subset_carrier (hsub (mem_image_of_mem _ hp'))) ?_
          rw [← hK.zone_rest b _ hb]
          exact P.push_mem_reach_iff.2 hb
      · obtain ⟨c', ⟨p₀, hp₀, hd⟩, p₁, hp₁, he⟩ := mem_iUnion₂.1 h
        obtain ⟨rfl, -⟩ := K.plaque_injective c' c p₁ hp₁ p' hp' he
        exact absurd (hall p₀ hp₀) (not_lt.2 hd)
    · rcases hK.planar.coupon c p hp (hU _ hpU.1 hpU.2) with h | ⟨-, x₀, hx₀, hcr, -⟩
      · exact h.1
      · exact absurd hpU.2 fun h => h (Or.inr (mem_biUnion (show c ∈ {c | _} from
          ⟨(x₀, 0), ⟨Ioo_subset_Icc_self hx₀, left_mem_Icc.2 zero_le_one⟩,
            (((hcr _ ⟨Ioo_subset_Icc_self hx₀, left_mem_Icc.2 zero_le_one⟩).1).2 rfl).le⟩)
          (mem_image_of_mem _ hp)))
  · -- no free end
    have hfree : ¬ K.graph.IsFree b := fun hf => by
      obtain ⟨hd, hbk⟩ := hdeep _ hb
      rcases hK.free_end b hf with h | h
      · have h : P.depth _ < 1 / 2 := h
        linarith
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
        exact hbk b' ((disc _).openPart_subset_carrier
          (hK.zone_subset b' ((P.zone b').openPart_subset_carrier hb')))
    simp only [RibbonGraphB.IsFree, K.annular_eq, true_and, not_forall, not_not] at hfree
    exact hfree
  · by_cases h : Disjoint (K.plaque c '' RibbonGraphB.unitSquare) W'.carrier
    · exact Or.inr h
    · obtain ⟨_, ⟨p, hp, rfl⟩, hpW⟩ := not_disjoint_iff.1 h
      exact Or.inl (hcoupon c p hp hpW).1
  · refine P.cutsCleanly_pushed hcut hW hcentre hrim hsrc hcoord hnear fun x hx => ?_
    have hxc := W.rim_subset_carrier hx.2
    have hx' : P.push x ∈ W'.carrier := hcarr.symm ▸ mem_image_of_mem _ hxc
    rintro (⟨b, hb⟩ | ⟨b, hb⟩)
    · exact (hdeep _ hx').2 b (hb ▸ (disc _).openPart_subset_carrier
        (hK.mem_openPart (hK.bulkPt_mem_union b)))
    · have := (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
      rw [hb] at this
      linarith [(hdeep _ hx').1]
  · obtain ⟨hxT, hxW⟩ := hx
    rw [hcarr] at hxW
    obtain ⟨y, hy, rfl⟩ := hxW
    obtain ⟨p, ⟨hpT, hpr⟩, hl⟩ := hlink y ⟨hxT, hy⟩
    exact ⟨P.push p, ⟨hpT, hrim.symm ▸ mem_image_of_mem _ hpr⟩,
      Net.linked_image P.continuous_push hcarr hl⟩

/-- **The content of the small disc of an inner point** is a disc part of the pushed disc. -/
theorem isDiscPart_disc {q : X.carrier} (hq : q ∈ V ∪ E) (hi : q ∈ (𝓡∂ 2).interior X.carrier)
    (hb : ∀ b, X.bulkPt b ≠ q) {W' : Net.Disc X.carrier}
    (hcentre : W'.centre = (disc q).centre) (hcarr : W'.carrier = P.push '' (disc q).carrier)
    (hopen : W'.openPart = P.push '' (disc q).openPart)
    (hrim : W'.rim = P.push '' (disc q).rim)
    (hsrc : W'.chart.source ⊆ P.push '' ((disc q).chart.source ∩ (𝓡∂ 2).interior X.carrier))
    (hcoord : ∀ x ∈ (disc q).chart.source ∩ (𝓡∂ 2).interior X.carrier,
      P.push x ∈ W'.chart.source ∧ W'.coord (P.push x) = (disc q).coord x) :
    IsDiscPart K W' := by
  refine hK.isDiscPart (hK.inner q hq hi) hcentre hcarr hopen hrim hsrc hcoord (fun q' hq' => ?_)
    (fun b => hK.apart _ (hK.bulkPt_mem_union b) q hq (hb b)) (hK.cuts q hq) (hK.trace_near q hq)
    fun x hx => ?_
  · rcases eq_or_ne q' q with rfl | h
    · exact Or.inl Subset.rfl
    · exact Or.inr ((hK.apart q' hq' q hq h).mono_left (disc q').openPart_subset_carrier)
  obtain ⟨p, hpr, -, hpT⟩ := hK.exists_mem_rim_trace hq
  refine ⟨p, ⟨hpT, hpr⟩, ?_⟩
  have hz : Disjoint (disc q).carrier P.zones := disjoint_iUnion_right.2 fun b =>
    ((hK.apart _ (hK.bulkPt_mem_union b) q hq (hb b)).symm).mono_right
      ((P.zone b).openPart_subset_carrier.trans
        ((hK.zone_subset b).trans (disc _).openPart_subset_carrier))
  have hconn := hK.isPreconnected_preimage_disc hq
  rw [hz.sdiff_eq_left] at hconn
  exact hconn.subset_connectedComponentIn hx Subset.rfl ⟨hpT, (disc q).rim_subset_carrier hpr⟩

end IsDrawnAlong

end DefectTQFT.FRS

end
