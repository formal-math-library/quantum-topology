/-
Where the rim of a cut crosses a cusp.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimLabels

/-!
# Where the lifted rim crosses a cusp

Between two consecutive marks of the lifted rim lie no places, so a point of the patterned part
there is on a link along the rim from the one to the other.  Hence two consecutive parent faces
that are not adjacent have the rim between them in the cusp part, and are the two sides of an arc
crossing it.  Conversely two sides of one lifted cusp component that cross one lifted surface are
the ends of such an arc, which has no other marks, so they are consecutive there.

## Main results

* `Manifold3.Pattern.LiftedRim.exists_next_of_isPreconnected`: two marks joined without others.
* `Manifold3.Pattern.LiftedRim.arc_subset_cusp_of_label_next`: the rim between them is in cusps.
* `Manifold3.Pattern.LiftedRim.exists_cusp_of_label_next`: consecutive faces that are not adjacent.
* `Manifold3.Pattern.LiftedRim.exists_label_next_of_cusp`: sides of one cusp crossing one surface.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern

namespace Manifold3.Pattern.LiftedRim

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D} {Pos : Type} (Q : LiftedRim c st Pos)
  (hp : Canon.IsUniversalCover p) [T2Space X] (hX : IsTopologicalManifold 3 X)
  (hb : IsClosed (boundary 3 X))

/-- **Two marks joined without others are consecutive.** -/
theorem exists_next_of_isPreconnected {C : Set W} (hC : IsPreconnected C)
    (hCR : C ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X)) {a b : Pos} (ha : Q.pt a ∈ C)
    (hb' : Q.pt b ∈ C) (hma : Q.Marked a) (hmb : Q.Marked b) (hab : a ≠ b)
    (hm : ∀ x, Q.pt x ∈ C → Q.Marked x → x = a ∨ x = b) :
    ∃ y, (Q.root hp hX hb y = a ∧ Q.next y = b) ∨ (Q.root hp hX hb y = b ∧ Q.next y = a) := by
  by_contra hno
  set hk := Q.exists_back_marked hp hX hb
  have hroot : ∀ {x}, Q.Marked x → Q.root hp hX hb x = x := fun h =>
    lastMarked_of_marked Q.next Q.Marked hk h
  let f : Pos → Prop := fun y => Q.root hp hX hb y = a ∨
    ∃ y', Q.root hp hX hb y' = Q.root hp hX hb y ∧ Q.next y' = a
  have hfb : ¬ f b := fun h => h.elim (fun h => hab (h.symm.trans (hroot hmb))) fun ⟨y, h, h'⟩ =>
    hno ⟨y, .inr ⟨h.trans (hroot hmb), h'⟩⟩
  have hfn : ∀ {y}, Q.next y = b → ¬ f y := fun {y} hy h => h.elim
    (fun h => hno ⟨y, .inl ⟨h, hy⟩⟩) fun ⟨y', h, h'⟩ => hab <| by
      rw [eq_of_lastMarked_eq Q.next Q.Marked hk (h'.symm ▸ hma) (hy.symm ▸ hmb) h] at h'
      exact h'.symm.trans hy
  have hf : ∀ x, Q.pt x ∈ C → ∀ y, Q.pt x ∈ Q.arc y → f y = f x := by
    intro x hx y hy
    rcases Q.eq_or_eq x y hy with rfl | rfl
    · rfl
    by_cases hmx : Q.Marked (Q.next y)
    · rcases hm _ hx hmx with h | h
      · exact propext ⟨fun _ => .inl ((hroot hmx).trans h), fun _ => .inr ⟨y, rfl, h⟩⟩
      · rw [h]
        exact propext ⟨fun h' => absurd h' (hfn h), fun h' => absurd h' hfb⟩
    · simp only [f, show Q.root hp hX hb (Q.next y) = Q.root hp hX hb y from
        lastMarked_apply Q.next Q.Marked hk hmx]
  obtain ⟨⟨y, hy⟩, hby⟩ := mem_iUnion.1
    (Q.subset_class f hC hCR hf ha (Q.pt_mem a) (subset_closure hb'))
  exact hfb ((hf b hb' y hby).symm.trans hy ▸ .inl (hroot hma))

omit [T2Space X] in
/-- A place that meets the lifted sides is a lifted side, in one lifted cusp component. -/
theorem _root_.Manifold3.Pattern.Stage.place_subset_sides (st : Stage m p G D) (c : Cut m m')
    {u : F} {z : W} (hz : z ∈ st.place u) (hzs : p z ∈ m.sides) :
    st.place u ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) z := by
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, -, hw⟩
  · rw [hw] at hz ⊢
    obtain rfl : z = w := hz
    exact singleton_subset_iff.2 ⟨hzs, mem_connectedComponentIn (c.sides_subset hzs)⟩
  · rw [hw] at hz ⊢
    rw [connectedComponentIn_eq hz]
    exact subset_inter (connectedComponentIn_subset _ _)
      (connectedComponentIn_mono _ (preimage_mono c.sides_subset))

include hp hX hb in
/-- **Between consecutive faces that are not adjacent the rim is in the cusp part.** -/
theorem arc_subset_cusp_of_label_next {y : Pos} {u u' : F} (hy : Q.label hp hX hb y = .inl u)
    (hy' : Q.label hp hX hb (Q.next y) = .inl u') (hne : u ≠ u') (hnadj : ¬ D.Adj u u') {a : Pos}
    (har : Q.root hp hX hb a = Q.root hp hX hb y) :
    Q.arc a ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) := by
  set hk := Q.exists_back_marked hp hX hb
  rw [label_eq_inl_iff] at hy hy'
  have hplace : ∀ {v v' z}, z ∈ st.place v → z ∈ st.place v' → v = v' := fun h h' =>
    by_contra fun e => (st.disjoint_place _ _ e).notMem_of_mem_left h h'
  have hmy : Q.Marked (Q.next y) := by
    by_contra h
    rw [show Q.root hp hX hb (Q.next y) = Q.root hp hX hb y from
      lastMarked_apply Q.next Q.Marked hk h] at hy'
    exact hne (hplace hy hy')
  rw [show Q.root hp hX hb (Q.next y) = Q.next y from
    lastMarked_of_marked Q.next Q.Marked hk hmy] at hy'
  set r := Q.root hp hX hb y
  -- inside the run there is no patterned point
  have hinner : ∀ a, Q.root hp hX hb a = r → ∀ z ∈ Q.arc a, z ∉ range Q.pt →
      p z ∉ m.patterned := by
    intro a har z hz hzn hpat
    rcases st.trace_cover z ⟨c.rim_subset (Q.arc_subset a hz), hpat⟩ with
      ⟨v, hv⟩ | ⟨v, v', h, -, hl⟩
    · exact hzn (Q.place_mem v ⟨hv, (Q.arc_subset a hz).1⟩)
    have hzd : z ∈ st.link v v' \ (st.place v ∪ st.place v') := ⟨hl, fun hn => hn.elim
      (fun hn => hzn (Q.place_mem v ⟨hn, (Q.arc_subset a hz).1⟩))
      fun hn => hzn (Q.place_mem v' ⟨hn, (Q.arc_subset a hz).1⟩)⟩
    have hS := (st.link_side c hp hb h).resolve_right fun hd =>
      disjoint_left.1 hd hzd (Q.arc_subset a hz).1
    have hR : st.link v v' ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) := fun x hx =>
      ⟨((st.link_subset_closure_diff h).trans (closure_minimal hS
        (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous))) hx,
        closure_minimal sdiff_subset hb (st.link_subset v v' h hx)⟩
    have hf : ∀ x, Q.pt x ∈ st.link v v' \ (st.place v ∪ st.place v') → ∀ a', Q.pt x ∈ Q.arc a' →
        Q.root hp hX hb a' = Q.root hp hX hb x := by
      intro x hx a' ha'
      rcases Q.eq_or_eq x a' ha' with rfl | rfl
      · rfl
      refine (lastMarked_apply Q.next Q.Marked hk fun hm => hm.elim
        (fun ⟨w, hw⟩ => (st.disjoint_link_place v v' w h).notMem_of_mem_left hx hw)
        fun hn => c.notMem_newSides hp (st.link_subset v v' h hx.1) hn).symm
    have hend : ∀ v₀, (st.link v v' ∩ st.place v₀).Nonempty → v₀ = u ∨ v₀ = u' := by
      rintro v₀ ⟨q, hql, hqv⟩
      obtain ⟨x, rfl⟩ := Q.place_mem v₀ ⟨hqv, (hR hql).1⟩
      obtain ⟨⟨b, hbr⟩, hxb⟩ := mem_iUnion.1 (Q.subset_class (Q.root hp hX hb)
        (st.isPreconnected_link_diff v v' h) (sdiff_subset.trans hR) hf hzd hz
        (st.link_subset_closure_diff h hql))
      rw [har] at hbr
      rcases Q.eq_or_eq x b hxb with rfl | rfl
      · refine .inl (hplace hqv ?_)
        rwa [show Q.pt x = Q.pt r by
          rw [← hbr, show Q.root hp hX hb x = x from
            lastMarked_of_marked Q.next Q.Marked hk (.inl ⟨v₀, hqv⟩)]]
      · refine .inr (hplace hqv ?_)
        rwa [eq_of_lastMarked_eq Q.next Q.Marked hk (.inl ⟨v₀, hqv⟩) hmy hbr]
    rcases hend v (st.link_meets v v' h) with rfl | rfl <;>
      rcases hend v' (st.link_comm v v' ▸ st.link_meets v' v h.symm) with rfl | rfl
    exacts [h.ne rfl, hnadj h, hnadj h.symm, h.ne rfl]
  -- so the run is in the cusp part
  have hcusp : ∀ a, Q.root hp hX hb a = r → Q.arc a ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) := by
    intro a har z hz
    have hout : ∀ {w}, w ∈ Q.arc a → p w ∉ m.cusp → p w ∈ m.patterned := fun hw hn =>
      subset_closure ⟨(Q.arc_subset a hw).2, hn⟩
    refine ⟨(Q.arc_subset a hz).1, by_contra fun hc => ?_⟩
    obtain ⟨x, rfl⟩ : z ∈ range Q.pt := by_contra fun h => hinner a har z hz h (hout hz hc)
    have hfix : Q.next a ≠ a := fun e => by
      have h₁ : a = r := ((sameCycle_lastMarked Q.next Q.Marked hk a).symm.eq_of_left e).trans har
      have h₂ : r = y := (sameCycle_lastMarked Q.next Q.Marked hk y).eq_of_left
        (show Function.IsFixedPt Q.next r by rw [← h₁]; exact e)
      rw [← h₂, ← h₁, e, h₁] at hy'
      exact hne (hplace hy hy')
    obtain ⟨x', hx', hxx, hall⟩ : ∃ x', Q.pt x' ∈ Q.arc a ∧ x' ≠ x ∧
        ∀ q, Q.pt q ∈ Q.arc a → q = x ∨ q = x' := by
      rcases Q.eq_or_eq x a hz with rfl | rfl
      · exact ⟨_, Q.pt_next_mem x, hfix, fun q hq => Q.eq_or_eq q x hq⟩
      · exact ⟨a, Q.pt_mem a, hfix.symm, fun q hq => (Q.eq_or_eq q a hq).symm⟩
    have hclosed : IsClosed (p ⁻¹' m.cusp) :=
      c.isClosed_cusp.preimage hp.isCoveringMap.continuous
    have := hp.simplyConnectedSpace
    have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
    obtain ⟨w, hw, ⟨hwc, hwx'⟩, hwx⟩ := Q.isPreconnected_arc a
      ((p ⁻¹' m.cusp)ᶜ \ {Q.pt x'}) {Q.pt x}ᶜ (hclosed.isOpen_compl.sdiff isClosed_singleton)
      isClosed_singleton.isOpen_compl
      (fun w _ => (em (w = Q.pt x)).imp
        (fun (e : w = Q.pt x) => by
          rw [e]
          exact ⟨hc, fun e' => hxx (Q.injective e').symm⟩) id)
      ⟨_, hz, hc, fun e' => hxx (Q.injective e').symm⟩
      ⟨_, hx', fun e' => hxx (Q.injective e')⟩
    refine hinner a har w hw ?_ (hout hw hwc)
    rintro ⟨q, rfl⟩
    rcases hall q hw with rfl | rfl
    exacts [hwx rfl, hwx' rfl]
  exact hcusp a har

include hp hX hb in
/-- **Consecutive faces that are not adjacent are sides of one lifted cusp component.** -/
theorem exists_cusp_of_label_next {y : Pos} {u u' : F} (hy : Q.label hp hX hb y = .inl u)
    (hy' : Q.label hp hX hb (Q.next y) = .inl u') (hne : u ≠ u') (hnadj : ¬ D.Adj u u') :
    ∃ w, st.place u ∪ st.place u' ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w := by
  set hk := Q.exists_back_marked hp hX hb
  have hy₀ := hy
  have hy₀' := hy'
  rw [label_eq_inl_iff] at hy hy'
  have hplace : ∀ {v v' z}, z ∈ st.place v → z ∈ st.place v' → v = v' := fun h h' =>
    by_contra fun e => (st.disjoint_place _ _ e).notMem_of_mem_left h h'
  have hmy : Q.Marked (Q.next y) := by
    by_contra h
    rw [show Q.root hp hX hb (Q.next y) = Q.root hp hX hb y from
      lastMarked_apply Q.next Q.Marked hk h] at hy'
    exact hne (hplace hy hy')
  rw [show Q.root hp hX hb (Q.next y) = Q.next y from
    lastMarked_of_marked Q.next Q.Marked hk hmy] at hy'
  set r := Q.root hp hX hb y
  have hcusp : ∀ a, Q.root hp hX hb a = r → Q.arc a ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    fun a har => Q.arc_subset_cusp_of_label_next hp hX hb hy₀ hy₀' hne hnadj har
  -- and crosses it
  have hrr : Q.root hp hX hb r = r :=
    lastMarked_of_marked Q.next Q.Marked hk (marked_lastMarked Q.next Q.Marked hk y)
  set K := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (Q.pt r)
  have walk : ∀ {a}, Relation.ReflTransGen (fun a b => Q.root hp hX hb b = Q.root hp hX hb a ∧
      b = Q.next a) r a → Q.root hp hX hb a = r ∧ Q.pt a ∈ K := by
    intro a ha
    induction ha with
    | refl => exact ⟨hrr, mem_connectedComponentIn (hcusp r hrr (Q.pt_mem r))⟩
    | @tail a b _ hab ih =>
      obtain ⟨hl, rfl⟩ := hab
      refine ⟨hl.trans ih.1, ?_⟩
      show Q.pt (Q.next a) ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq ih.2]
      exact (Q.isPreconnected_arc a).subset_connectedComponentIn (Q.pt_mem a) (hcusp a ih.1)
        (Q.pt_next_mem a)
  obtain ⟨-, hyK⟩ := walk (reflTransGen_lastMarked Q.next Q.Marked hk y)
  have hnK : Q.pt (Q.next y) ∈ K := by
    show _ ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq hyK]
    exact (Q.isPreconnected_arc y).subset_connectedComponentIn (Q.pt_mem y) (hcusp y rfl)
      (Q.pt_next_mem y)
  have hrK : Q.pt r ∈ K := mem_connectedComponentIn (hcusp r hrr (Q.pt_mem r))
  refine ⟨Q.pt r, union_subset (st.place_subset_sides c hy
    (c.rim_frontier ⟨hcusp r hrr (Q.pt_mem r), st.place_subset u hy⟩)) ?_⟩
  rw [connectedComponentIn_eq
    (connectedComponentIn_mono _ (preimage_mono inter_subset_right) hnK)]
  exact st.place_subset_sides c hy'
    (c.rim_frontier ⟨connectedComponentIn_subset (p ⁻¹' _) _ hnK, st.place_subset u' hy'⟩)

include hp hX hb in
/-- **Sides of one lifted cusp component crossing one lifted surface are consecutive there.** -/
theorem exists_label_next_of_cusp [LocallyPathConnectedSpace W] (w₀ : W) {u u' : F} (hne : u ≠ u')
    {w : W}
    (hsub : st.place u ∪ st.place u' ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    {e : Canon.Piece (p w₀) c.C.surface} (hu : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
    (hu' : (st.place u' ∩ hp.pieceSet w₀ e).Nonempty) :
    ∃ y, Q.piece hp w₀ y = e ∧
      ((Q.label hp hX hb y = .inl u ∧ Q.label hp hX hb (Q.next y) = .inl u') ∨
        (Q.label hp hX hb y = .inl u' ∧ Q.label hp hX hb (Q.next y) = .inl u)) := by
  set hk := Q.exists_back_marked hp hX hb
  obtain ⟨z, hzu, hze⟩ := hu
  obtain ⟨z', hzu', hze'⟩ := hu'
  obtain ⟨hzs, hzP⟩ := hsub (.inl hzu)
  obtain ⟨hzs', hzP'⟩ := hsub (.inr hzu')
  have hzz : z' ≠ z := fun h =>
    (st.disjoint_place _ _ hne).notMem_of_mem_left hzu (h ▸ hzu')
  set K := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z
  have hzC : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := ⟨hze.1, c.sides_subset hzs⟩
  have hz'K : z' ∈ K := by
    refine (c.once W p hp z z).subset_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp))
      ⟨mem_connectedComponentIn (F := p ⁻¹' c.C.surface) hze.1,
        mem_connectedComponentIn (F := p ⁻¹' m.cusp) (c.sides_subset hzs)⟩
      (fun x hx => ⟨connectedComponentIn_subset (p ⁻¹' c.C.surface) z hx.1,
        connectedComponentIn_subset (p ⁻¹' m.cusp) z hx.2⟩) ⟨?_, ?_⟩
    · rw [c.C.connectedComponentIn_preimage_surface hp w₀ hze.1, hze.2]
      exact hze'
    · rw [← connectedComponentIn_eq hzP]
      exact hzP'
  have hKR : K ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) :=
    (connectedComponentIn_subset _ _).trans
      (preimage_mono (inter_subset_inter_right _ c.cusp_subset))
  have hzK : z ∈ K := mem_connectedComponentIn hzC
  have htwo : ∀ x ∈ K, p x ∈ m.sides → x = z ∨ x = z' := by
    rcases c.span W p hp z hzC with hd | ⟨α, β, hab, -⟩
    · exact absurd (Or.inl hzs) (disjoint_left.1 hd hzK)
    intro x hx hxs
    have hx' := hab.subset ⟨hx, hxs⟩
    have h₁ := hab.subset ⟨hzK, hzs⟩
    have h₂ := hab.subset ⟨hz'K, hzs'⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hx' h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    exacts [absurd rfl hzz, hx', hx'.symm, absurd rfl hzz]
  obtain ⟨a, rfl⟩ := Q.place_mem u ⟨hzu, hze.1⟩
  obtain ⟨b, rfl⟩ := Q.place_mem u' ⟨hzu', hze'.1⟩
  have hma : Q.Marked a := .inl ⟨u, hzu⟩
  have hmb : Q.Marked b := .inl ⟨u', hzu'⟩
  obtain ⟨y, hy⟩ := Q.exists_next_of_isPreconnected hp hX hb isPreconnected_connectedComponentIn
    hKR hzK hz'K hma hmb (fun h => hzz (h ▸ rfl)) fun x hx hm => by
      refine (htwo _ hx ?_).imp (fun h => Q.injective h) fun h => Q.injective h
      rcases hm with ⟨v, hv⟩ | hn
      · exact c.rim_frontier ⟨connectedComponentIn_subset (p ⁻¹' _) _ hx, st.place_subset v hv⟩
      · refine absurd hzs (hn.2.notMem_of_mem_left ?_)
        exact (isPreconnected_connectedComponentIn.image p
          hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn ⟨_, hx, rfl⟩
            (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨_, hzK, rfl⟩
  have done : ∀ {y a b u u'}, Q.root hp hX hb y = a → Q.next y = b → Q.Marked b →
      Q.pt a ∈ st.place u → Q.pt b ∈ st.place u' →
      Q.label hp hX hb y = .inl u ∧ Q.label hp hX hb (Q.next y) = .inl u' := by
    rintro y a b u u' rfl rfl hm hau hbu
    refine ⟨(Q.label_eq_inl_iff hp hX hb).2 hau, (Q.label_eq_inl_iff hp hX hb).2 ?_⟩
    rwa [show Q.root hp hX hb (Q.next y) = Q.next y from
      lastMarked_of_marked Q.next Q.Marked hk hm]
  rcases hy with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨y, (Q.piece_root hp hX hb w₀ y).symm.trans (h.symm ▸ hze.2),
      .inl (done h h' hmb hzu hzu')⟩
  · exact ⟨y, (Q.piece_root hp hX hb w₀ y).symm.trans (h.symm ▸ hze'.2),
      .inr (done h h' hma hzu' hzu)⟩

end Manifold3.Pattern.LiftedRim

end
