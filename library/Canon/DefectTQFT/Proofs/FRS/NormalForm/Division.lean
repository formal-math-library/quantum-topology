/-
The division of the net of a normal network.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LinkParts
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Drawn

/-!
# The division of the net

The pulled centres of the insertions and of the outer coupons which are no edges are the vertices,
those of the edges the edges.  Between them the net consists of the links, and every circle of
the boundary has a vertex.

## Main definitions

* `DefectTQFT.FRS.Network.RayData.PulledDiscs.vertexSet`,
  `DefectTQFT.FRS.Network.RayData.PulledDiscs.edgeSet`: the dividing points.

## Main results

* `DefectTQFT.FRS.Network.IsNormal.isDivision`: they divide the net.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {P : Model D} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} {r : X.Bulk → ℝ} {R : RayData N U}
  {size : N.Centre W → ℝ} {hS : R.IsSizing P size}

namespace RayData.PulledDiscs

variable (Z : R.PulledDiscs hS)

/-- The pulled centres of insertions and of outer coupons which are no edges. -/
def vertexSet : Set X.carrier :=
  {p | ∃ i, (∀ c, i = Sum.inl c → N.kind c.1 ≠ .edge) ∧ (Z.disc i).centrePt = p}

/-- The pulled centres of the outer edges. -/
def edgeSet : Set X.carrier :=
  {p | ∃ c, N.kind c.1 = .edge ∧ (Z.disc (Sum.inl c)).centrePt = p}

theorem mem_union_iff {p : X.carrier} :
    p ∈ Z.vertexSet ∪ Z.edgeSet ↔ ∃ i, (Z.disc i).centrePt = p := by
  refine ⟨?_, fun ⟨i, e⟩ => ?_⟩
  · rintro (⟨i, -, e⟩ | ⟨c, -, e⟩)
    exacts [⟨i, e⟩, ⟨_, e⟩]
  · by_cases h : ∃ c, i = Sum.inl c ∧ N.kind c.1 = .edge
    · obtain ⟨c, rfl, hc⟩ := h
      exact Or.inr ⟨c, hc, e⟩
    · exact Or.inl ⟨i, fun c hi hc => h ⟨c, hi, hc⟩, e⟩

/-- The centres are pushed to those of the discs of the network. -/
theorem push_eq_iff {i : N.Centre W} {p : X.carrier} :
    P.push p = (centreDisc U i).centrePt ↔ (Z.disc i).centrePt = p :=
  ⟨fun e => P.injective_push ((Z.pulled i).centre.trans e.symm),
    fun e => e ▸ (Z.pulled i).centre⟩

end RayData.PulledDiscs

namespace IsNormal

variable (h : N.IsNormal P W U r) (Z : R.PulledDiscs hS)
include h

theorem centrePt_bulk (b : X.Bulk) : (Z.disc (Sum.inr b)).centrePt = X.bulkPt b := by
  rw [Z.bulk b]
  exact h.insertion.centre b

/-- The centre of a coupon on the line has depth `1`. -/
theorem depth_centrePt {c : {c // N.IsOuterCoupon W c}} (hc : N.IsLineCoupon c.1) :
    P.depth (U c).centrePt = 1 :=
  ((((h.starred.star c).line hc).1 _
    ((U c).openPart_subset_carrier (U c).centrePt_mem_openPart)).2.1).2
      (by rw [(U c).coord_centrePt])

omit h in
theorem mem_component {T : Set X.carrier} (hT : IsPreconnected T)
    (hd : ∀ y ∈ T, P.depth y = 1) {a b : X.carrier} (ha : P.push a ∈ T) (hb : P.push b ∈ T) :
    b ∈ connectedComponentIn ((𝓡∂ 2).boundary X.carrier) a := by
  have hsub : T ⊆ range P.push := fun y hy => by
    rw [P.range_push]
    exact (hd y hy).ge
  have hpre : IsPreconnected (P.push ⁻¹' T) := by
    rw [← P.isClosedEmbedding_push.isEmbedding.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hsub]
    exact hT
  exact hpre.subset_connectedComponentIn ha (fun x hx => P.depth_push_eq_one_iff.1 (hd _ hx)) hb

/-- The line near a coupon lies over the circle of its centre. -/
theorem centrePt_mem_component {c : {c // N.IsOuterCoupon W c}} (hc : N.IsLineCoupon c.1)
    {a : X.carrier} (hd : P.depth (P.push a) = 1)
    (ha : P.push a ∈ N.plaque c.1 '' RibbonGraphB.unitSquare) :
    (Z.disc (Sum.inl c)).centrePt ∈ connectedComponentIn ((𝓡∂ 2).boundary X.carrier) a := by
  set S : Set Net.Plane :=
    closedBall (U c).centre (size (Sum.inl c)) ∩ {z | z 0 = (U c).centre 0}
  have hS' : ∀ z ∈ S, z ∈ (U c).coord.target := fun z hz =>
    (U c).mem_target (closedBall_subset_closedBall (hS.lt_radius (Sum.inl c)).le hz.1)
      (show 0 ≤ z 0 by rw [show z 0 = _ from hz.2]; exact (U c).centre_mem)
  have hconv : Convex ℝ S :=
    (convex_closedBall _ _).inter (convex_hyperplane
      (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).isLinear _)
  have hpre : IsPreconnected ((U c).coord.symm '' S) :=
    hconv.isPreconnected.image _ ((U c).continuousOn_coord_symm.mono fun z hz =>
      ⟨closedBall_subset_closedBall (hS.lt_radius (Sum.inl c)).le hz.1,
        show 0 ≤ z 0 by rw [show z 0 = _ from hz.2]; exact (U c).centre_mem⟩)
  have hmem : ∀ y ∈ (U c).within (size (Sum.inl c)), P.depth y = 1 →
      y ∈ (U c).coord.symm '' S := fun y hy hd' =>
    ⟨(U c).coord y, ⟨hy.2, (((h.starred.star c).line hc).1 y
        ((U c).within_subset_carrier (hS.lt_radius (Sum.inl c)).le hy)).2.1.1 hd'⟩,
      (U c).coord.left_inv (by rw [(U c).coord_source]; exact hy.1)⟩
  refine mem_component hpre ?_ (hmem _ ?_ hd) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hy : (U c).coord.symm z ∈ (U c).carrier :=
      ⟨(U c).coord_source ▸ (U c).coord.map_target (hS' z hz),
        show (U c).coord ((U c).coord.symm z) ∈ closedBall _ _ by
          rw [(U c).coord.right_inv (hS' z hz)]
          exact closedBall_subset_closedBall (hS.lt_radius (Sum.inl c)).le hz.1⟩
    exact (((h.starred.star c).line hc).1 _ hy).2.1.2
      (by rw [(U c).coord.right_inv (hS' z hz)]; exact hz.2)
  · obtain ⟨q, hq, hqe⟩ := ha
    obtain ⟨j, hj, hj'⟩ := h.plaque_mem_core (R := R) c.1
    obtain rfl : j = Sum.inl c := hj' c.2
    rw [← hqe]
    exact ⟨(hj q hq).1.1, mem_closedBall.2 ((hj q hq).2.trans (hS.core_lt _)).le⟩
  · rw [(Z.pulled (Sum.inl c)).centre]
    refine hmem _ ⟨(U c).centrePt_mem_source, ?_⟩ (h.depth_centrePt hc)
    show (U c).coord (U c).centrePt ∈ closedBall _ _
    rw [(U c).coord_centrePt]
    exact mem_closedBall_self (hS.pos _).le

/-- Every circle of the boundary has a vertex. -/
theorem circle {x : X.carrier} (hx : x ∈ (𝓡∂ 2).boundary X.carrier) :
    (connectedComponentIn ((𝓡∂ 2).boundary X.carrier) x ∩ Z.vertexSet).Nonempty := by
  have hd := (P.push_boundary x hx).1
  have hnedge : ∀ c : {c // N.IsOuterCoupon W c}, N.IsLineCoupon c.1 →
      ∀ c', (Sum.inl c : N.Centre W) = Sum.inl c' → N.kind c'.1 ≠ .edge := by
    intro c hc c' e
    obtain rfl := Sum.inl.inj e
    rcases hc with ⟨b, hb⟩ | ⟨z, hz⟩ <;> simp [*]
  rcases h.settled.shifted.1 (P.push x) hd with ⟨l, hl, u, hu, hue⟩ | ⟨c, hc, hq⟩
  swap
  · have hc' : N.IsLineCoupon c := hc.symm
    exact ⟨_, h.centrePt_mem_component Z (c := ⟨c, (h.settled.boundary c hc').2⟩) hc' hd hq,
      _, hnedge _ hc', rfl⟩
  obtain ⟨c, hc, hget⟩ := id hl
  have hc' : N.IsLineCoupon c := hc.symm
  have hdl := h.settled.shifted.2.1 l hl
  have h1 : P.depth (N.strand l 1).1 = 1 := hdl 1 (right_mem_Icc.2 zero_le_one)
  have he := P.eq_push_proj h1
  have hsame := connectedComponentIn_eq (mem_component (T := (fun u => (N.strand l u).1) '' Icc 0 1)
    (isPreconnected_Icc.image _ (N.continuousOn_fst_strand l))
    (by rintro _ ⟨v, hv, rfl⟩; exact hdl v hv) (a := x) ⟨u, hu, hue⟩
    ⟨1, right_mem_Icc.2 zero_le_one, he⟩)
  refine ⟨_, hsame ▸ h.centrePt_mem_component Z (c := ⟨c, (h.settled.boundary c hc').2⟩) hc'
    (he ▸ h1) ?_, _, hnedge _ hc', rfl⟩
  rw [← he]
  exact point_mem_plaque_of_mem_legs (List.mem_of_getElem? hget)

variable (hR : R.Fits r)
include hR

/-- Between the dividing points the net consists of the links. -/
theorem segment {x : X.carrier} (hx : x ∈ R.net P \ (Z.vertexSet ∪ Z.edgeSet))
    (hi : x ∈ (𝓡∂ 2).interior X.carrier) :
    ∃ a ∈ Z.vertexSet, ∃ e ∈ Z.edgeSet,
      closure (connectedComponentIn (R.net P \ (Z.vertexSet ∪ Z.edgeSet)) x) =
        insert a (insert e (connectedComponentIn (R.net P \ (Z.vertexSet ∪ Z.edgeSet)) x)) := by
  set S := R.net P \ (Z.vertexSet ∪ Z.edgeSet)
  have hne : ∀ {z}, z ∈ S → ∀ j, (centreDisc U j).centrePt ≠ P.push z := fun hz j e =>
    hz.2 (Z.mem_union_iff.2 ⟨j, Z.push_eq_iff.1 e.symm⟩)
  set deep : Set (Fin N.graph.ribbons) :=
    {l | ∃ u ∈ Icc (0 : ℝ) 1, hS.Beyond (N.strand l u).1 ∧ 1 < P.depth (N.strand l u).1}
  set part := fun l => P.push ⁻¹' hS.linkSet l
  have hparts : ∀ l ∈ deep, part l ⊆ S ∧ IsPreconnected (part l) ∧
      ∃ a ∈ Z.vertexSet, ∃ e ∈ Z.edgeSet, closure (part l) = insert a (insert e (part l)) := by
    rintro l ⟨u, hu, hb, hd⟩
    obtain ⟨i, e, hnedge, he, hpre, hcl, hmem⟩ := h.exists_linkSet hS hR hu hb hd
    have hsub : hS.linkSet l ⊆ range P.push := fun y hy => by
      rw [P.range_push]; exact (hmem y hy).2.1.le
    refine ⟨fun z hz => ⟨(hmem _ hz).1, fun hV => ?_⟩, ?_, (Z.disc i).centrePt,
      ⟨i, hnedge, rfl⟩, (Z.disc (Sum.inl e)).centrePt, ⟨e, he, rfl⟩, ?_⟩
    · obtain ⟨j, hj⟩ := Z.mem_union_iff.1 hV
      exact (hmem _ hz).2.2 j (Z.push_eq_iff.2 hj).symm
    · show IsPreconnected (P.push ⁻¹' _)
      rw [← P.isClosedEmbedding_push.isEmbedding.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset hsub]
      exact hpre
    · show closure (P.push ⁻¹' _) = _
      rw [P.isClosedEmbedding_push.isEmbedding.isInducing.closure_eq_preimage_closure_image,
        image_preimage_eq_of_subset hsub, hcl]
      ext z
      simp only [mem_preimage, mem_insert_iff, part, Z.push_eq_iff,
        eq_comm (a := (Z.disc i).centrePt), eq_comm (a := (Z.disc (Sum.inl e)).centrePt)]
  obtain ⟨l, u, hu, hb, hd, hxl⟩ := h.exists_mem_linkSet hS hR hx.1 (P.one_lt_depth_push hi)
    (hne hx)
  have hl : l ∈ deep := ⟨u, hu, hb, hd⟩
  obtain ⟨hlS, hlpre, a, ha, e, he, hlcl⟩ := hparts l hl
  suffices hcomp : connectedComponentIn S x = part l by
    exact ⟨a, ha, e, he, hcomp ▸ hlcl⟩
  refine Subset.antisymm ?_ (hlpre.subset_connectedComponentIn hxl hlS)
  set O := (𝓡∂ 2).boundary X.carrier ∪ ⋃ l' ∈ deep \ {l}, closure (part l')
  have hOc : IsClosed O := by
    refine IsClosed.union ?_ ((Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure)
    have hb' : (𝓡∂ 2).boundary X.carrier = {z | P.depth z = 0} :=
      Set.ext fun z => (P.isCollar.1.eq_zero_iff z).symm
    rw [hb']
    exact isClosed_eq P.continuous_depth continuous_const
  have hin : ∀ z ∈ S, z ∈ closure (part l) → z ∈ part l := fun z hz hzc => by
    rw [hlcl] at hzc
    rcases hzc with rfl | rfl | hzc
    exacts [absurd (Or.inl ha) hz.2, absurd (Or.inr he) hz.2, hzc]
  have hcov : ∀ z ∈ S, z ∈ closure (part l) ∨ z ∈ O := fun z hz => by
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint z with hzi | hzb
    · obtain ⟨l', u', hu', hb', hd', hzl⟩ := h.exists_mem_linkSet hS hR hz.1
        (P.one_lt_depth_push hzi) (hne hz)
      by_cases hll : l' = l
      · exact Or.inl (subset_closure (hll ▸ hzl))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨l', ⟨⟨u', hu', hb', hd'⟩, hll⟩,
          subset_closure hzl⟩))
    · exact Or.inr (Or.inl hzb)
  have hdis : ∀ z ∈ S, z ∈ part l → z ∉ O := by
    rintro z hz hzl (hzb | hzo)
    · obtain ⟨u₁, hu₁, hb₁, hd₁⟩ := hl
      obtain ⟨_, _, -, -, -, -, hmem⟩ := h.exists_linkSet hS hR hu₁ hb₁ hd₁
      linarith [(hmem _ hzl).2.1, (P.push_boundary z hzb).1]
    · obtain ⟨l', ⟨hl', hll⟩, hzc⟩ := mem_iUnion₂.1 hzo
      obtain ⟨-, -, a', ha', e', he', hcl'⟩ := hparts l' hl'
      rw [hcl'] at hzc
      rcases hzc with rfl | rfl | hzc
      exacts [hz.2 (Or.inl ha'), hz.2 (Or.inr he'), hll (h.eq_of_mem_linkSet hS hR hzc hzl)]
  intro z hz
  have hzS := connectedComponentIn_subset _ _ hz
  by_contra hcon
  obtain ⟨w, hw, hw₁, hw₂⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := S) (x := x)) _ _ isClosed_closure hOc
    (fun w hw => hcov w (connectedComponentIn_subset _ _ hw))
    ⟨x, mem_connectedComponentIn hx, subset_closure hxl⟩
    ⟨z, hz, (hcov z hzS).resolve_left fun hc => hcon (hin z hzS hc)⟩
  have hwS := connectedComponentIn_subset _ _ hw
  exact hdis w hwS (hin w hwS hw₁) hw₂

/-- **The pulled centres divide the net.** -/
theorem isDivision : IsDivision (markSet X) (R.net P) Z.vertexSet Z.edgeSet := by
  have hG : ∀ i, (Z.disc i).centrePt ∈ R.net P := fun i => (Z.pulled i).star.centrePt_mem
  refine ⟨?_, (finite_range fun i => (Z.disc i).centrePt).subset ?_,
    (finite_range fun i => (Z.disc i).centrePt).subset ?_, ?_, ?_, ?_, ?_,
    fun x hx => h.exists_straight Z hR hx.1 fun i e => ?_,
    fun x hx => h.circle Z hx, fun x hx hi => h.segment Z hR hx hi⟩
  · rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Sum.inr b, fun c e => absurd e Sum.inr_ne_inl, h.centrePt_bulk Z b⟩
    obtain ⟨c, hc, -⟩ := h.settled.boundaryField b
    have hc' : N.IsLineCoupon c := Or.inl ⟨b, hc⟩
    set c₀ : {c // N.IsOuterCoupon W c} := ⟨c, (h.settled.boundary c hc').2⟩
    refine ⟨Sum.inl c₀, fun c' e => ?_, Z.push_eq_iff.1 ?_⟩
    · obtain rfl := Sum.inl.inj e
      show N.kind c ≠ _
      simp [hc]
    · show P.push (X.bdryPt b) = (U c₀).centrePt
      rw [← (h.starred.star c₀).field b hc, ← P.eq_push_proj (h.depth_centrePt hc')]
  · rintro _ ⟨i, -, rfl⟩; exact mem_range_self i
  · rintro _ ⟨c, -, rfl⟩; exact mem_range_self (f := fun i => (Z.disc i).centrePt) (Sum.inl c)
  · rintro _ ⟨i, -, rfl⟩; exact hG i
  · rintro _ ⟨c, -, rfl⟩; exact hG _
  · refine disjoint_left.2 ?_
    rintro _ ⟨i, hi, rfl⟩ ⟨c, hc, e⟩
    exact hi c (h.centrePt_injective Z e).symm hc
  · rintro _ ⟨c, hc, rfl⟩
    have hnl : ¬ N.IsLineCoupon c.1 := by
      rintro (⟨b, hb⟩ | ⟨z, hz⟩) <;> simp [*] at hc
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    have h1 := P.depth_push_eq_one_iff.2 hb
    rw [(Z.pulled (Sum.inl c)).centre] at h1
    linarith [h.one_lt_depth hnl ((U c).openPart_subset_carrier (U c).centrePt_mem_openPart),
      show P.depth (U c).centrePt = 1 from h1]
  · by_contra hcon
    exact hx.2 ⟨i, fun c hi hc => hcon ⟨c, hi, hc⟩, e⟩

end IsNormal

end DefectTQFT.FRS.Network

end
