/-
The ribbons and coupons of a connected spine form a connected graph.
-/
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Homfly.GraphBasis.Proofs.Spine.LocalComplement
import Canon.Homfly.GraphBasis.Proofs.Spine.Push
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Graph

/-!
# The abstract graph of a connected spine

Sets of ribbons and coupons that no attachment leaves hold everything or nothing.  So a spine of
a connected surface with a coupon has no annulus and no ribbon with two free ends, and its
coupons are connected by its inner ribbons; without coupons it is one ribbon.

## Main results

* `SkeinStructure.GraphBasis.forall_or_forall_of_incident`
* `SkeinStructure.GraphBasis.IsSpine.isConnectedGraph`
-/

open Set Function Filter Manifold Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}

/-- Two closed sets of space that share no point of the drawing and cover it: when the graph is
connected one of them has none of the points of the drawing in the cube. -/
theorem subset_or_subset_of_isPreconnected (T : CobordismGraph W)
    (hT : IsPreconnected T.support) {F F' : Set (ℝ × ℝ × ℝ)} (hF : IsClosed F) (hF' : IsClosed F')
    (hcov : T.diagram.support ∩ openCube ⊆ F ∪ F')
    (hdis : ∀ z ∈ T.diagram.support ∩ openCube, z ∈ F → z ∉ F') :
    T.diagram.support ∩ openCube ⊆ F ∨ T.diagram.support ∩ openCube ⊆ F' := by
  by_contra hne
  simp only [not_or, Set.not_subset] at hne
  obtain ⟨⟨z, hz, hzF⟩, z', hz', hzF'⟩ := hne
  have hN : T.nhd.Nonempty := ⟨z, T.support_subset_nhd hz⟩
  obtain ⟨ε, hε, hst⟩ := T.exists_isStraightBelow_outCollar
  let O : Set (ℝ × ℝ × ℝ) → Set W.carrier := fun A => T.chart hN '' ((T.nhd ∩ openCube) \ A)
  have hO : ∀ A, IsClosed A → IsOpen (O A) := fun A hA =>
    isOpen_chart_image T hN ((T.isOpen_nhd.inter isOpen_openCube).sdiff hA) fun w hw => hw.1.1
  have hOd : ∀ x ∈ T.support, x ∈ O F → x ∉ O F' := by
    rintro _ hx ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    obtain rfl := T.injOn_chart hN hw'.1.1 hw.1.1 e
    have hD := (chart_mem_support_iff T hN hw.1.1 hw.1.2).1 hx
    exact hw'.2 ((hcov ⟨hD, hw.1.2⟩).resolve_left hw.2)
  let line : S.surface.carrier → ℝ → W.carrier := fun p t => W.outCollar (halfLineMk t, p)
  have hline : ∀ p ∈ MarkedPoint.pt '' S.marks, ∀ t ∈ Ioo 0 ε,
      line p t ∈ T.support ∧ line p t ∈ O F ∪ O F' := by
    intro p hp t ht
    have hm : line p t ∈ T.support := (hst.1 (halfLineMk t, p) (by
      rw [halfLineCoord_mk_of_nonneg ht.1.le]; exact ht.2)).2 hp
    refine ⟨hm, ?_⟩
    rcases hm with (hm | ⟨y, -, -⟩) | ⟨y, -, hy⟩
    · obtain ⟨h, w, hw, e⟩ := mem_iUnion.1 hm
      by_cases hwF : w ∈ F
      · exact Or.inr ⟨w, ⟨⟨T.support_subset_nhd hw, hw.2⟩, hdis w hw hwF⟩, e⟩
      · exact Or.inl ⟨w, ⟨⟨T.support_subset_nhd hw, hw.2⟩, hwF⟩, e⟩
    · exact isEmptyElim y
    · have := congrArg (fun q => halfLineCoord q.1) (W.injective_outCollar hy)
      simp only [halfLineCoord_mk_of_nonneg ht.1.le, halfLineCoord_mk_of_nonneg le_rfl] at this
      exact absurd this ht.1.ne
  let Q : Set (ℝ × ℝ × ℝ) → Set S.surface.carrier := fun A =>
    {p | p ∈ MarkedPoint.pt '' S.marks ∧ ∃ t ∈ Ioo 0 ε, line p t ∈ O A}
  have hQ : ∀ p, p ∈ Q F → p ∉ Q F' := by
    rintro p ⟨hp, t, ht, htO⟩ ⟨-, t', ht', htO'⟩
    obtain ⟨x, ⟨t'', ht'', rfl⟩, hxO, hxO'⟩ := (isPreconnected_Ioo.image (line p)
      (W.isOpenEmbedding_outCollar.continuous.comp (continuous_halfLineMk.prodMk
        continuous_const)).continuousOn) _ _ (hO F hF) (hO F' hF')
      (image_subset_iff.2 fun s hs => (hline p hp s hs).2) ⟨_, ⟨t, ht, rfl⟩, htO⟩
      ⟨_, ⟨t', ht', rfl⟩, htO'⟩
    exact hOd _ (hline p hp t'' ht'').1 hxO hxO'
  have hQcov : ∀ p ∈ MarkedPoint.pt '' S.marks, p ∈ Q F ∪ Q F' := fun p hp =>
    have ht : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
    (hline p hp _ ht).2.imp (fun h => ⟨hp, _, ht, h⟩) fun h => ⟨hp, _, ht, h⟩
  let band : Set S.surface.carrier → Set W.carrier := fun A =>
    W.outCollar '' {q | halfLineCoord q.1 < ε ∧ q.2 ∈ Aᶜ}
  have hband : ∀ A, A ⊆ MarkedPoint.pt '' S.marks → IsOpen (band A) := fun A hA =>
    W.isOpenEmbedding_outCollar.isOpenMap _ ((isOpen_lt
      (continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
        (((S.finite_marks.image _).subset hA).isClosed.isOpen_compl.preimage continuous_snd))
  -- a point of the band over marks of one side is on that side
  have hside : ∀ A B, (∀ p ∈ MarkedPoint.pt '' S.marks, p ∈ Q A ∪ Q B) →
      ∀ q, W.outCollar q ∈ T.support → halfLineCoord q.1 < ε → q.2 ∈ (Q B)ᶜ →
        q.2 ∈ Q A := fun A B hAB q hq hqε hqB =>
    (hAB _ ((hst.1 q hqε).1 hq)).resolve_right hqB
  obtain ⟨x, hxG, hxU, hxU'⟩ := hT (O F ∪ band (Q F')) (O F' ∪ band (Q F))
    ((hO F hF).union (hband _ fun p hp => hp.1)) ((hO F' hF').union (hband _ fun p hp => hp.1))
    (by
      intro x hx
      rcases hx with (hx | ⟨y, -, -⟩) | ⟨p, hp, rfl⟩
      · obtain ⟨h, w, hw, rfl⟩ := mem_iUnion.1 hx
        by_cases hwF : w ∈ F
        · exact Or.inr (Or.inl ⟨w, ⟨⟨T.support_subset_nhd hw, hw.2⟩, hdis w hw hwF⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨w, ⟨⟨T.support_subset_nhd hw, hw.2⟩, hwF⟩, rfl⟩)
      · exact isEmptyElim y
      · have hz0 : halfLineCoord (halfLineMk 0) < ε := by
          rwa [halfLineCoord_mk_of_nonneg le_rfl]
        by_cases hpQ : p ∈ Q F
        · exact Or.inl (Or.inr ⟨(halfLineMk 0, p), ⟨hz0, hQ p hpQ⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨(halfLineMk 0, p), ⟨hz0, hpQ⟩, rfl⟩))
    ⟨_, (chart_mem_support_iff T hN (T.support_subset_nhd hz) hz.2).2 hz.1,
      Or.inl ⟨z, ⟨⟨T.support_subset_nhd hz, hz.2⟩, hzF⟩, rfl⟩⟩
    ⟨_, (chart_mem_support_iff T hN (T.support_subset_nhd hz') hz'.2).2 hz'.1,
      Or.inl ⟨z', ⟨⟨T.support_subset_nhd hz', hz'.2⟩, hzF'⟩, rfl⟩⟩
  rcases hxU with hxU | ⟨q, ⟨hqε, hqQ⟩, rfl⟩ <;> rcases hxU' with hxU' | ⟨q', ⟨hqε', hqQ'⟩, e⟩
  · exact hOd x hxG hxU hxU'
  · subst e
    obtain ⟨u, p⟩ := q'
    have hu : 0 < halfLineCoord u := by
      refine (halfLineCoord_nonneg u).lt_of_ne fun h0 => ?_
      obtain ⟨w, hw, e⟩ := hxU
      refine T.chart_ne_outEnd hN hw.1.1 p (e.trans (congrArg W.outCollar (Prod.ext ?_ rfl)))
      show u = halfLineMk 0
      rw [h0, halfLineMk_coord]
    have hm := hxG
    rw [← halfLineMk_coord u] at hm hxU
    exact hQ p ⟨(hst.1 (halfLineMk (halfLineCoord u), p) (by simpa using hqε')).1 hm, _,
      ⟨hu, hqε'⟩, hxU⟩ (hside F' F (fun p hp => (hQcov p hp).symm) _ hm
        (by simpa using hqε') hqQ')
  · obtain ⟨u, p⟩ := q
    have hu : 0 < halfLineCoord u := by
      refine (halfLineCoord_nonneg u).lt_of_ne fun h0 => ?_
      obtain ⟨w, hw, e⟩ := hxU'
      refine T.chart_ne_outEnd hN hw.1.1 p (e.trans (congrArg W.outCollar (Prod.ext ?_ rfl)))
      show u = halfLineMk 0
      rw [h0, halfLineMk_coord]
    have hm := hxG
    rw [← halfLineMk_coord u] at hm hxU'
    exact hQ p (hside F F' hQcov _ hm (by simpa using hqε) hqQ)
      ⟨(hst.1 (halfLineMk (halfLineCoord u), p) (by simpa using hqε)).1 hm, _,
        ⟨hu, hqε⟩, hxU'⟩
  · obtain rfl := W.injective_outCollar e
    exact hQ _ (hside F F' hQcov _ hxG hqε hqQ)
      (hside F' F (fun p hp => (hQcov p hp).symm) _ hxG hqε hqQ')

/-- **Sets of pieces that no attachment leaves** hold all pieces of a connected graph or none. -/
theorem forall_or_forall_of_incident (T : CobordismGraph W) (hT : IsPreconnected T.support)
    (R : Fin T.diagram.graph.ribbons → Prop) (Q : Fin T.diagram.graph.coupons → Prop)
    (h : ∀ c top b, b ∈ T.diagram.graph.legs c top → (R b.1 ↔ Q c)) :
    ((∀ r, R r) ∧ ∀ c, Q c) ∨ ((∀ r, ¬R r) ∧ ∀ c, ¬Q c) := by
  classical
  let piece : (Fin T.diagram.graph.ribbons → Prop) → (Fin T.diagram.graph.coupons → Prop) →
      Set (ℝ × ℝ × ℝ) := fun R Q => (⋃ r : {r // R r}, T.diagram.strand r.1 '' Icc 0 1) ∪
    ⋃ c : {c // Q c}, T.diagram.plaque c.1 '' unitSquare
  have hcl : ∀ R Q, IsClosed (piece R Q) := fun R Q =>
    (isClosed_iUnion_of_finite fun r : {r // R r} =>
      (isCompact_Icc.image (T.diagram.strand_contDiff r.1).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun c : {c // Q c} => ((isCompact_Icc.prod isCompact_Icc).image
        (T.diagram.plaque_contDiff c.1).continuous).isClosed)
  have hfwd : ∀ (r : Fin T.diagram.graph.ribbons) (c : Fin T.diagram.graph.coupons),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        T.diagram.strand r s = T.diagram.plaque c q → (R r ↔ Q c) := fun r c s hs q hq e => by
    obtain ⟨x, top, hx, -⟩ := T.diagram.strand_plaque r c s q hs hq e
    exact h c top (r, x) hx
  have hin : ∀ R' Q' z, z ∈ piece R' Q' →
      (∃ r, R' r ∧ ∃ s ∈ Icc (0 : ℝ) 1, T.diagram.strand r s = z) ∨
        ∃ c, Q' c ∧ ∃ q ∈ unitSquare, T.diagram.plaque c q = z := by
    intro R' Q' z hz
    rcases hz with hz | hz
    · obtain ⟨⟨r, hr⟩, hz⟩ := mem_iUnion.1 hz
      exact Or.inl ⟨r, hr, hz⟩
    · obtain ⟨⟨c, hc⟩, hz⟩ := mem_iUnion.1 hz
      exact Or.inr ⟨c, hc, hz⟩
  have hdis : ∀ z, z ∈ piece R Q → z ∉ piece (fun r => ¬R r) (fun c => ¬Q c) := by
    intro z hz hz'
    rcases hin _ _ _ hz with ⟨r, hr, s, hs, e⟩ | ⟨c, hc, q, hq, e⟩ <;>
      rcases hin _ _ _ hz' with ⟨r', hr', s', hs', e'⟩ | ⟨c', hc', q', hq', e'⟩
    · exact hr' ((T.diagram.strand_injective r r' s s' hs hs' (e.trans e'.symm)).1 ▸ hr)
    · exact hc' ((hfwd r c' s hs q' hq' (e.trans e'.symm)).1 hr)
    · exact hr' ((hfwd r' c s' hs' q hq (e'.trans e.symm)).2 hc)
    · exact hc' ((T.diagram.plaque_injective c c' q q' hq hq' (e.trans e'.symm)).1 ▸ hc)
  have hcov : T.diagram.support ∩ openCube ⊆
      piece R Q ∪ piece (fun r => ¬R r) (fun c => ¬Q c) := by
    rintro z ⟨hz | hz, -⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    · by_cases hr : R i
      exacts [Or.inl (Or.inl (mem_iUnion.2 ⟨⟨i, hr⟩, hi⟩)),
        Or.inr (Or.inl (mem_iUnion.2 ⟨⟨i, hr⟩, hi⟩))]
    · by_cases hr : Q i
      exacts [Or.inl (Or.inr (mem_iUnion.2 ⟨⟨i, hr⟩, hi⟩)),
        Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i, hr⟩, hi⟩))]
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hr0 : ∀ r, T.diagram.strand r (1 / 2) ∈ T.diagram.support ∩ openCube := fun r =>
    ⟨Or.inl (mem_iUnion.2 ⟨r, _, hhalf, rfl⟩),
      T.diagram.strand_mem_openCube r _ hhalf fun x _ => by cases x <;> norm_num [level]⟩
  have hq0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare :=
    ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hc0 : ∀ c, T.diagram.plaque c (0, 0) ∈ T.diagram.support ∩ openCube := fun c =>
    ⟨Or.inr (mem_iUnion.2 ⟨c, _, hq0, rfl⟩), T.diagram.plaque_mem_openCube c _ hq0⟩
  rcases subset_or_subset_of_isPreconnected T hT (hcl R Q) (hcl _ _) hcov
    (fun z _ => hdis z) with hsub | hsub
  · refine Or.inl ⟨fun r => ?_, fun c => ?_⟩
    · by_contra hr
      exact hdis _ (hsub (hr0 r)) (Or.inl (mem_iUnion.2 ⟨⟨r, hr⟩, _, hhalf, rfl⟩))
    · by_contra hc
      exact hdis _ (hsub (hc0 c)) (Or.inr (mem_iUnion.2 ⟨⟨c, hc⟩, _, hq0, rfl⟩))
  · exact Or.inr ⟨fun r hr =>
      hdis _ (Or.inl (mem_iUnion.2 ⟨⟨r, hr⟩, _, hhalf, rfl⟩)) (hsub (hr0 r)),
      fun c hc => hdis _ (Or.inr (mem_iUnion.2 ⟨⟨c, hc⟩, _, hq0, rfl⟩)) (hsub (hc0 c))⟩

variable [ConnectedSpace S.surface.carrier] {M : DecoratedCobordism DecoratedSurface.empty S}

/-- A spine of a connected surface has a ribbon or a coupon. -/
theorem IsSpine.nonempty_ribbons_or_coupons (hM : M.graph.IsSpine) :
    0 < M.graph.diagram.graph.ribbons ∨ 0 < M.graph.diagram.graph.coupons := by
  by_contra hne
  simp only [not_or, not_lt, Nat.le_zero] at hne
  obtain ⟨h, -⟩ := IsSpine.exists_homeomorph hM
  have hp : ∀ x, x ∉ M.graph.support := by
    rintro x ((hx | ⟨y, -, -⟩) | ⟨_, ⟨p, hp, rfl⟩, -⟩)
    · obtain ⟨_, z, ⟨hz, -⟩, -⟩ := mem_iUnion.1 hx
      rcases hz with hz | hz <;> obtain ⟨i, -⟩ := mem_iUnion.1 hz
      · exact Fin.elim0 (hne.1 ▸ i)
      · exact Fin.elim0 (hne.2 ▸ i)
    · exact isEmptyElim y
    · obtain ⟨a, ha, -⟩ := M.graph.marks_top p hp
      obtain ⟨b, -, -⟩ := M.graph.diagram.boundary_covered true a ha
      exact Fin.elim0 (hne.1 ▸ b.1)
  obtain ⟨g, hg, -⟩ := exists_push_of_product M.graph.isClosed_support
    (S.finite_marks.image MarkedPoint.pt).isClosed h isOpen_empty fun x hx => absurd hx (hp x)
  obtain ⟨y⟩ := (inferInstance : ConnectedSpace S.surface.carrier).toNonempty
  exact hg (mem_range_self (M.toBordismB.outEnd y))

/-- In a spine of a connected surface with a coupon every ribbon meets a coupon. -/
theorem IsSpine.exists_leg (hM : M.graph.IsSpine)
    (hV : 0 < M.graph.diagram.graph.coupons) (r : Fin M.graph.diagram.graph.ribbons) :
    ∃ c top x, (r, x) ∈ M.graph.diagram.graph.legs c top := by
  by_contra hne
  rcases forall_or_forall_of_incident M.graph (IsSpine.isPreconnected_support hM)
    (· = r) (fun _ => False) (fun c top b hb => iff_of_false (fun e => hne
      ⟨c, top, b.2, by rwa [← e]⟩) not_false) with ⟨-, h⟩ | ⟨h, -⟩
  exacts [h ⟨0, hV⟩, h r rfl]

/-- Without coupons a spine of a connected surface is one ribbon. -/
theorem IsSpine.ribbons_eq_one (hM : M.graph.IsSpine)
    (hV : M.graph.diagram.graph.coupons = 0) : M.graph.diagram.graph.ribbons = 1 := by
  have h0 := (IsSpine.nonempty_ribbons_or_coupons hM).resolve_right (by omega)
  rcases forall_or_forall_of_incident M.graph (IsSpine.isPreconnected_support hM)
    (· = ⟨0, h0⟩) (fun _ => False) (fun c => Fin.elim0 (hV ▸ c)) with ⟨h, -⟩ | ⟨h, -⟩
  · by_contra hne
    simpa using congrArg Fin.val (h ⟨1, by omega⟩)
  · exact absurd rfl (h ⟨0, h0⟩)

/-- **The coupons of a spine of a connected surface are connected by the inner ribbons.** -/
theorem IsSpine.isConnectedGraph (hM : M.graph.IsSpine)
    (src tgt : RibbonEdge M.graph.diagram.graph → Fin M.graph.diagram.graph.coupons)
    (hends : ∀ e, (src e = couponAt e false ∧ tgt e = couponAt e true) ∨
      (src e = couponAt e true ∧ tgt e = couponAt e false)) :
    IsConnectedGraph src tgt := by
  intro Z hne huniv
  by_contra hex
  simp only [not_exists, not_not] at hex
  have hbot : ∀ c, M.graph.diagram.graph.legs c false = [] := IsSpine.legs_bottom hM
  have hsame : ∀ e : RibbonEdge M.graph.diagram.graph,
      couponAt e false ∈ Z ↔ couponAt e true ∈ Z := fun e => by
    rcases hends e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have := hex e <;> rw [h1, h2] at this
    exacts [this, this.symm]
  have hclosed : ∀ c top b, b ∈ M.graph.diagram.graph.legs c top →
      ((∃ c' ∈ Z, ∃ top' x, (b.1, x) ∈ M.graph.diagram.graph.legs c' top') ↔ c ∈ Z) := by
    intro c top b hb
    refine ⟨?_, fun hc => ⟨c, hc, top, b.2, hb⟩⟩
    rintro ⟨c', hc', top', x, hx⟩
    by_cases hbx : b.2 = x
    · subst hbx
      by_contra hc
      exact M.graph.diagram.graph.legs_disjoint c top c' top'
        (fun e => hc (by rwa [show c = c' from congrArg Prod.fst e])) hb hx
    have hann : M.graph.diagram.graph.annular b.1 = false := by
      by_contra ha
      exact M.graph.diagram.graph.annular_not_leg b.1 b.2 c top (by simpa using ha) hb
    have hleg : ∀ y, ∃ c'' top'', (b.1, y) ∈ M.graph.diagram.graph.legs c'' top'' := fun y => by
      by_cases hy : y = x
      · exact ⟨c', top', hy ▸ hx⟩
      · obtain rfl : y = b.2 := by
          cases y <;> cases x <;> revert hbx hy <;> cases b.2 <;> simp
        exact ⟨c, top, hb⟩
    let e : RibbonEdge M.graph.diagram.graph := ⟨b.1, hann, fun y hy => by
      obtain ⟨c'', top'', h⟩ := hleg y
      exact hy.2 c'' top'' h⟩
    have hc : ∀ y c'' top'', (b.1, y) ∈ M.graph.diagram.graph.legs c'' top'' →
        couponAt e y = c'' := fun y c'' top'' h =>
      (couponAt_eq_iff hbot e y c'').2 (by
        cases top''
        · rw [hbot] at h; simp at h
        · exact h)
    have h1 := hc b.2 c top hb
    have h2 := hc x c' top' hx
    rw [← h1]
    rw [← h2] at hc'
    have := hsame e
    cases hb2 : b.2 <;> cases x <;> simp_all
  rcases forall_or_forall_of_incident M.graph (IsSpine.isPreconnected_support hM)
    (fun r => ∃ c' ∈ Z, ∃ top' x, (r, x) ∈ M.graph.diagram.graph.legs c' top') (· ∈ Z)
    hclosed with ⟨-, h⟩ | ⟨-, h⟩
  · exact huniv (eq_univ_of_forall h)
  · obtain ⟨c, hc⟩ := hne
    exact h c hc

end SkeinStructure.GraphBasis

end
