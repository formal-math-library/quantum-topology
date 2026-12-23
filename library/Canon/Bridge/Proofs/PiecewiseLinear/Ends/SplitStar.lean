import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SplitFrontier
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# Discs at a split saddle

Let the part of the link on the other side from an interior vertex be connected of Euler
characteristic zero, and let two sets split the frontier of the flipped set, both reaching the
vertex, while the own side of the link has at most two classes. Then both cut out discs in the
star, each of which caps the frontier piece in the star to a disc; and the old frontier over the
star and the tetrahedra of the second set is a disc with the rim of the first.

* `Canon.TriangleSurface.IsSurface.isDisc_union`: capping.
* `Canon.TriangleSurface.IsInteriorStar.isDisc_split`: the two discs.
* `Canon.TriangleSurface.IsInteriorStar.isDisc_capped`: the capped piece.
* `Canon.TriangleSurface.IsInteriorStar.isDisc_beside`: the disc over the second set.
-/

namespace Canon.TriangleSurface

open Finset

/-- A surface of Euler characteristic zero capped by a disc along some of its boundary is a
disc. -/
theorem IsSurface.isDisc_union {β : Type*} [DecidableEq β] {F D : Finset (Finset β)}
    (hF : IsSurface F) (hc : IsConnected F) (hD : IsDisc D) (hdis : Disjoint F D)
    (hb : boundary D ⊆ boundary F) (he : edges F ∩ edges D ⊆ boundary D)
    (hv : vertices F ∩ vertices D ⊆ vertices (boundary D))
    (hne : (boundary F \ boundary D).Nonempty) (hχ : eulerChar F = 0) :
    IsDisc (F ∪ D) ∧ boundary (F ∪ D) = boundary F \ boundary D := by
  have hdeg : ∀ e, degree (F ∪ D) e = degree F e + degree D e := fun e => by
    rw [degree, degree, degree, filter_union, card_union_of_disjoint
      (disjoint_filter_filter hdis)]
  have hzero : ∀ {T : Finset (Finset β)} {e : Finset β}, e.card = 2 → e ∉ edges T →
      degree T e = 0 :=
    fun {T e} hec hn => card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht het =>
      hn (mem_edges.2 ⟨hec, t, ht, het⟩))
  have hec : ∀ {T : Finset (Finset β)} {e : Finset β}, e ∈ edges T → e.card = 2 :=
    fun he => (mem_edges.1 he).1
  have hcommon : ∀ e ∈ edges F, e ∈ edges D → degree F e = 1 ∧ degree D e = 1 := fun e h1 h2 =>
    have hbD := he (mem_inter.2 ⟨h1, h2⟩)
    ⟨(mem_boundary.1 (hb hbD)).2, (mem_boundary.1 hbD).2⟩
  have hbd : boundary (F ∪ D) = boundary F \ boundary D := by
    ext e
    rw [mem_sdiff, mem_boundary, mem_boundary, mem_boundary, edges_union, mem_union, hdeg]
    constructor
    · rintro ⟨hee, h1⟩
      by_cases hF' : e ∈ edges F
      · by_cases hD' : e ∈ edges D
        · obtain ⟨a, b⟩ := hcommon e hF' hD'
          omega
        · rw [hzero (hec hF') hD', add_zero] at h1
          exact ⟨⟨hF', h1⟩, fun h => hD' h.1⟩
      · have hD' := hee.resolve_left hF'
        rw [hzero (hec hD') hF', zero_add] at h1
        exact absurd (mem_boundary.1 (hb (mem_boundary.2 ⟨hD', h1⟩))).1 hF'
    · rintro ⟨⟨hF', h1⟩, hn⟩
      refine ⟨.inl hF', ?_⟩
      have hD' : e ∉ edges D := fun hD' => hn ⟨hD', (hcommon e hF' hD').2⟩
      rw [hzero (hec hF') hD', add_zero, h1]
  have adjF : ∀ {P : Finset β → Prop} {s t}, Adj F P s t → Adj (F ∪ D) P s t :=
    fun ⟨hs, ht, e, he, h⟩ => ⟨mem_union_left _ hs, mem_union_left _ ht, e,
      edges_mono subset_union_left he, h⟩
  have adjD : ∀ {P : Finset β → Prop} {s t}, Adj D P s t → Adj (F ∪ D) P s t :=
    fun ⟨hs, ht, e, he, h⟩ => ⟨mem_union_right _ hs, mem_union_right _ ht, e,
      edges_mono subset_union_right he, h⟩
  have cross : ∀ e ∈ boundary D, ∃ s ∈ F, ∃ t ∈ D, e ⊆ s ∧ e ⊆ t := fun e h => by
    obtain ⟨-, s, hs, hes⟩ := mem_edges.1 (mem_boundary.1 (hb h)).1
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (mem_boundary.1 h).1
    exact ⟨s, hs, t, ht, hes, het⟩
  have step : ∀ {P : Finset β → Prop} (e : Finset β), e ∈ boundary D → P e →
      ∀ {s t}, s ∈ F → t ∈ D → e ⊆ s → e ⊆ t → Adj (F ∪ D) P s t :=
    fun {P} e h hP {s t} hs ht hes het => ⟨mem_union_left _ hs, mem_union_right _ ht, e,
      edges_mono subset_union_right (mem_boundary.1 h).1, hP, hes, het⟩
  -- triangles at a vertex
  have hstar : ∀ v, ∀ s ∈ F, v ∈ s → ∀ t ∈ D, v ∈ t →
      Relation.ReflTransGen (Adj (F ∪ D) (v ∈ ·)) s t := fun v s hs hvs t ht hvt => by
    obtain ⟨e, he', hve⟩ := mem_vertices.1
      (hv (mem_inter.2 ⟨mem_vertices.2 ⟨s, hs, hvs⟩, mem_vertices.2 ⟨t, ht, hvt⟩⟩))
    obtain ⟨s', hs', t', ht', hes, het⟩ := cross e he'
    exact ((Relation.ReflTransGen.mono (fun _ _ => adjF) _ _
      (hF.star_connected v s hs hvs s' hs' (hes hve))).tail (step e he' hve hs' ht' hes het)).trans
      (Relation.ReflTransGen.mono (fun _ _ => adjD) _ _
        (hD.star_connected v t' ht' (het hve) t ht hvt))
  have hconn : IsConnected (F ∪ D) := by
    refine ⟨hc.1.mono subset_union_left, ?_⟩
    obtain ⟨e, he'⟩ := hD.boundary_nonempty
    obtain ⟨s', hs', t', ht', hes, het⟩ := cross e he'
    have key : ∀ x ∈ F ∪ D, Relation.ReflTransGen (Adj (F ∪ D) fun _ => True) x s' := fun x hx => by
      rcases mem_union.1 hx with hx | hx
      · exact Relation.ReflTransGen.mono (fun _ _ => adjF) _ _ (hc.2 x hx s' hs')
      · exact (Relation.ReflTransGen.mono (fun _ _ => adjD) _ _
          (hD.connected.2 x hx t' ht')).trans
            (reflTransGen_adj_symm (.single (step e he' trivial hs' ht' hes het)))
    exact fun x hx y hy => (key x hx).trans (reflTransGen_adj_symm (key y hy))
  refine ⟨⟨⟨fun t ht => (mem_union.1 ht).elim (hF.card_eq t) (hD.card_eq t),
    fun e hee => ?_, fun v s hs hvs t ht hvt => ?_⟩, hconn, hbd ▸ hne, ?_⟩, hbd⟩
  · rw [hdeg]
    rw [edges_union] at hee
    by_cases hF' : e ∈ edges F
    · by_cases hD' : e ∈ edges D
      · obtain ⟨a, b⟩ := hcommon e hF' hD'
        omega
      · rw [hzero (hec hF') hD', add_zero]
        exact hF.degree_le e hF'
    · rw [hzero (hec (Finset.mem_union.1 hee |>.resolve_left hF')) hF', zero_add]
      exact hD.degree_le e ((mem_union.1 hee).resolve_left hF')
  · rcases mem_union.1 hs with hs | hs <;> rcases mem_union.1 ht with ht | ht
    · exact Relation.ReflTransGen.mono (fun _ _ => adjF) _ _ (hF.star_connected v s hs hvs t ht hvt)
    · exact hstar v s hs hvs t ht hvt
    · exact reflTransGen_adj_symm (hstar v t ht hvt s hs hvs)
    · exact Relation.ReflTransGen.mono (fun _ _ => adjD) _ _ (hD.star_connected v s hs hvs t ht hvt)
  · have hV : vertices F ∩ vertices D = vertices (boundary D) := by
      refine hv.antisymm fun x hx => ?_
      obtain ⟨e, he', hxe⟩ := mem_vertices.1 hx
      obtain ⟨s, hs, t, ht, hes, het⟩ := cross e he'
      exact mem_inter.2 ⟨mem_vertices.2 ⟨s, hs, hes hxe⟩, mem_vertices.2 ⟨t, ht, het hxe⟩⟩
    have hE : edges F ∩ edges D = boundary D := he.antisymm fun e he' =>
      mem_inter.2 ⟨(mem_boundary.1 (hb he')).1, (mem_boundary.1 he').1⟩
    rw [eulerChar_union hdis, hV, hE, hχ, hD.eulerChar_eq, hD.card_vertices_boundary_eq]
    ring

variable {α : Type*} [LinearOrder α]

/-- A frontier with linked mixed tetrahedra is connected. -/
theorem isConnected_frontier_of_mixed_linked {Q : Finset (Finset α)} {A r : Finset α}
    (h4 : ∀ q ∈ Q, q.card = 4) (hr : r ∈ Q) (hm : IsMixed A r)
    (hall : ∀ q ∈ Q, IsMixed A q → Relation.ReflTransGen (Linked Q A) q r) :
    IsConnected (frontier Q A) := by
  obtain ⟨Z, hZ⟩ := card_pos.1 (show 0 < (cells A r).card by
    rcases card_cells (h4 r hr) hm with h | h <;> omega)
  have key : ∀ Y ∈ frontier Q A,
      Relation.ReflTransGen (Adj (frontier Q A) fun _ => True) Y Z := fun Y hY => by
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    exact reflTransGen_adj_of_linked h4 hq (hall q hq (mem_cells hYq).2.2) hYq hZ
  exact ⟨⟨Z, mem_frontier.2 ⟨r, hr, hZ⟩⟩,
    fun Y hY Y' hY' => (key Y hY).trans (reflTransGen_adj_symm (key Y' hY'))⟩

/-- Being joined on the other side is symmetric. -/
theorem oppositeAdj_symm {R : Finset (Finset α)} {A : Finset α} {u a b : α}
    (h : Relation.ReflTransGen (OppositeAdj R A u) a b) :
    Relation.ReflTransGen (OppositeAdj R A u) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h' ih =>
    obtain ⟨x, y, q, hq, hxq, hyq⟩ := h'
    exact Relation.ReflTransGen.head ⟨y, x, q, hq, hyq, hxq⟩ ih

/-- The data of a split saddle at an interior vertex. -/
structure IsSplitSaddle (Q R : Finset (Finset α)) (A A' A₁ A₂ : Finset α) (u : α) : Prop where
  star : IsInteriorStar R u
  card_eq : ∀ q ∈ Q, q.card = 4
  filter_eq : R = Q.filter (u ∈ ·)
  flip : IsFlip A A' u
  split : IsFrontierSplit Q A' A₁ A₂
  notMem : u ∉ A
  exists_opposite : ∃ a, IsOpposite R A u a
  connected : ∀ a b, IsOpposite R A u a → IsOpposite R A u b →
    Relation.ReflTransGen (OppositeAdj R A u) a b
  euler_eq : oppositeEuler R A u = 0
  exists_left : ∃ r ∈ R, IsMixed A₁ r
  exists_right : ∃ r ∈ R, IsMixed A₂ r
  exists_classes : ∃ B : Finset α, B.card ≤ 2 ∧ ∀ b, IsOpposite R A' u b →
    ∃ c ∈ B, IsOpposite R A' u c ∧ Relation.ReflTransGen (OppositeAdj R A' u) b c

namespace IsSplitSaddle

variable {Q R : Finset (Finset α)} {A A' A₁ A₂ : Finset α} {u : α}
  (h : IsSplitSaddle Q R A A' A₁ A₂ u)
include h

/-- The tetrahedra at the vertex are among the tetrahedra. -/
theorem subset : R ⊆ Q := h.filter_eq ▸ filter_subset _ _

/-- The vertex is on the side of the first set and off the second. -/
theorem mem_sides : u ∈ A' ∧ u ∈ A₁ ∧ u ∉ A₂ := by
  have hu' : u ∈ A' := h.flip.mem_self_iff.2 h.notMem
  obtain ⟨r, hr⟩ := h.star.nonempty
  have hru := h.star.mem r hr
  exact ⟨hu', (h.split.mem_iff r (h.subset hr) u hru).2 (.inl hu'),
    fun h2 => h.split.disjoint r (h.subset hr) u hru h2 hu'⟩

/-- The part of the link on the side of the vertex is shared by the two sets. -/
theorem isOpposite_iff {b : α} :
    (IsOpposite R A₁ u b ↔ IsOpposite R A' u b ∧ b ∉ A₂) ∧
      (IsOpposite R A₂ u b ↔ IsOpposite R A' u b ∧ b ∈ A₂) := by
  obtain ⟨hu', hu1, hu2⟩ := h.mem_sides
  unfold IsOpposite
  constructor
  · constructor
    · rintro ⟨hb, hiff⟩
      obtain ⟨⟨q, hq, hbq⟩, -⟩ := singleton_mem_linkSimplices.1 hb
      have := h.split.mem_iff q (h.subset hq) b hbq
      exact ⟨⟨hb, by tauto⟩, by tauto⟩
    · rintro ⟨⟨hb, hiff⟩, hn⟩
      obtain ⟨⟨q, hq, hbq⟩, -⟩ := singleton_mem_linkSimplices.1 hb
      have := h.split.mem_iff q (h.subset hq) b hbq
      exact ⟨hb, by tauto⟩
  · constructor
    · rintro ⟨hb, hiff⟩
      obtain ⟨⟨q, hq, hbq⟩, -⟩ := singleton_mem_linkSimplices.1 hb
      have := h.split.disjoint q (h.subset hq) b hbq
      exact ⟨⟨hb, by tauto⟩, by tauto⟩
    · rintro ⟨⟨hb, -⟩, hb2⟩
      exact ⟨hb, by tauto⟩

/-- The side of a class in the link is constant. -/
theorem mem_iff_of_adj {a b : α} (hab : Relation.ReflTransGen (OppositeAdj R A' u) a b) :
    a ∈ A₂ ↔ b ∈ A₂ := by
  obtain ⟨hu', -, -⟩ := h.mem_sides
  induction hab with
  | refl => rfl
  | @tail c d _ hcd ih =>
    refine ih.trans ?_
    obtain ⟨hc, hd, q, hq, hcq, hdq⟩ := hcd
    constructor <;> intro hin <;> by_contra hn
    · have := h.split.subset_of_mixed q (h.subset hq)
        ⟨⟨c, mem_inter.2 ⟨hcq, hin⟩⟩, ⟨d, mem_sdiff.2 ⟨hdq, hn⟩⟩⟩ hdq
      rcases (h.split.mem_iff q (h.subset hq) d hdq).1 this with h' | h'
      exacts [hd.2.1 h' hu', hn h']
    · have := h.split.subset_of_mixed q (h.subset hq)
        ⟨⟨d, mem_inter.2 ⟨hdq, hin⟩⟩, ⟨c, mem_sdiff.2 ⟨hcq, hn⟩⟩⟩ hcq
      rcases (h.split.mem_iff q (h.subset hq) c hcq).1 this with h' | h'
      exacts [hc.2.1 h' hu', hn h']

/-- Each of the two sets has a connected non-empty part in the link. -/
theorem connected_sides :
    ((∃ b, IsOpposite R A₁ u b) ∧ ∀ a b, IsOpposite R A₁ u a → IsOpposite R A₁ u b →
      Relation.ReflTransGen (OppositeAdj R A₁ u) a b) ∧
    ((∃ b, IsOpposite R A₂ u b) ∧ ∀ a b, IsOpposite R A₂ u a → IsOpposite R A₂ u b →
      Relation.ReflTransGen (OppositeAdj R A₂ u) a b) := by
  obtain ⟨B, hB2, hB⟩ := h.exists_classes
  obtain ⟨r₁, hr₁, hm₁⟩ := h.exists_left
  obtain ⟨r₂, hr₂, hm₂⟩ := h.exists_right
  obtain ⟨b₁, -, hb₁⟩ := (IsInteriorStar.isMixed_iff hr₁ (h.star.mem r₁ hr₁)).1 hm₁
  obtain ⟨b₂, -, hb₂⟩ := (IsInteriorStar.isMixed_iff hr₂ (h.star.mem r₂ hr₂)).1 hm₂
  obtain ⟨hb₁', hb₁2⟩ := h.isOpposite_iff.1.1 hb₁
  obtain ⟨hb₂', hb₂2⟩ := h.isOpposite_iff.2.1 hb₂
  obtain ⟨c₁, hc₁, -, h1⟩ := hB b₁ hb₁'
  obtain ⟨c₂, hc₂, -, h2⟩ := hB b₂ hb₂'
  have hc1 : c₁ ∉ A₂ := fun hc => hb₁2 ((h.mem_iff_of_adj h1).2 hc)
  have hc2 : c₂ ∈ A₂ := (h.mem_iff_of_adj h2).1 hb₂2
  have hBeq : ∀ c ∈ B, c = c₁ ∨ c = c₂ := fun c hc => by
    have : ({c₁, c₂} : Finset α) = B := eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hc₁, hc₂])
      (by rw [card_pair (by rintro rfl; exact hc1 hc2)]; exact hB2)
    simpa [← this] using hc
  have key : ∀ a b, IsOpposite R A' u a → IsOpposite R A' u b → (a ∈ A₂ ↔ b ∈ A₂) →
      Relation.ReflTransGen (OppositeAdj R A' u) a b := fun a b ha hb hiff => by
    obtain ⟨ca, hca, -, hac⟩ := hB a ha
    obtain ⟨cb, hcb, -, hbc⟩ := hB b hb
    have hiff' : ca ∈ A₂ ↔ cb ∈ A₂ :=
      ((h.mem_iff_of_adj hac).symm.trans hiff).trans (h.mem_iff_of_adj hbc)
    have hcab : ca = cb := by
      rcases hBeq ca hca with rfl | rfl <;> rcases hBeq cb hcb with rfl | rfl <;> tauto
    subst hcab
    exact hac.trans (oppositeAdj_symm hbc)
  refine ⟨⟨⟨b₁, hb₁⟩, fun a b ha hb => ?_⟩, ⟨⟨b₂, hb₂⟩, fun a b ha hb => ?_⟩⟩
  · obtain ⟨ha', ha2⟩ := h.isOpposite_iff.1.1 ha
    obtain ⟨hb', hb2⟩ := h.isOpposite_iff.1.1 hb
    have hab := key a b ha' hb' (iff_of_false ha2 hb2)
    clear hb hb' hb2
    induction hab with
    | refl => exact .refl
    | @tail c d hac hcd ih =>
      exact ih.tail ⟨h.isOpposite_iff.1.2 ⟨hcd.1, fun hc => ha2 ((h.mem_iff_of_adj hac).2 hc)⟩,
        h.isOpposite_iff.1.2 ⟨hcd.2.1,
          fun hd => ha2 ((h.mem_iff_of_adj (hac.tail hcd)).2 hd)⟩, hcd.2.2⟩
  · obtain ⟨ha', ha2⟩ := h.isOpposite_iff.2.1 ha
    obtain ⟨hb', hb2⟩ := h.isOpposite_iff.2.1 hb
    have hab := key a b ha' hb' (iff_of_true ha2 hb2)
    clear hb hb' hb2
    induction hab with
    | refl => exact .refl
    | @tail c d hac hcd ih =>
      exact ih.tail ⟨h.isOpposite_iff.2.2 ⟨hcd.1, (h.mem_iff_of_adj hac).1 ha2⟩,
        h.isOpposite_iff.2.2 ⟨hcd.2.1, (h.mem_iff_of_adj (hac.tail hcd)).1 ha2⟩, hcd.2.2⟩

/-- The two sets cut out discs in the star. -/
theorem isDisc_split : IsDisc (frontier R A₁) ∧ IsDisc (frontier R A₂) := by
  obtain ⟨hu', hu1, hu2⟩ := h.mem_sides
  obtain ⟨⟨hne₁, hc₁⟩, ⟨hne₂, hc₂⟩⟩ := h.connected_sides
  have hχ : eulerChar (frontier R A₁) + eulerChar (frontier R A₂) = 2 := by
    rw [← (h.split.mono h.subset).eulerChar_eq h.star.card_eq,
      h.star.eulerChar_frontier_eq]
    have := h.star.oppositeEuler_add h.flip
    rw [h.euler_eq] at this
    linarith
  obtain ⟨a, ha⟩ := h.exists_opposite
  obtain ⟨⟨q, hq, haq⟩, hau⟩ := singleton_mem_linkSimplices.1 ha.1
  have haA : a ∈ A := ha.2.2 h.notMem
  have haA' : a ∈ A' := (h.flip.mem_iff hau).2 haA
  have hbdry : ∀ {B B' : Finset α}, IsFlip B B' u → (∃ b, IsOpposite R B u b) →
      IsOpposite R B' u a → (boundary (frontier R B)).Nonempty := fun hf hne hoa => by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨r, hr, hm⟩ := h.star.exists_isMixed_erase hf hb hoa
    exact ⟨_, (mem_boundary_frontier h.star.card_eq).2
      ⟨r.erase u, (h.star.degree_erase hr).1, hm, (h.star.degree_erase hr).2, rfl⟩⟩
  have hf1 : IsFlip A₁ (A₁.erase u) u := fun w => by
    rcases eq_or_ne w u with rfl | hw <;> simp [*]
  have hf2 : IsFlip A₂ (insert u A₂) u := fun w => by
    rcases eq_or_ne w u with rfl | hw <;> simp [*]
  have hb₁ : (boundary (frontier R A₁)).Nonempty :=
    hbdry hf1 hne₁ ⟨ha.1, iff_of_true (mem_erase.2 ⟨hau,
      (h.split.mem_iff q (h.subset hq) a haq).2 (.inl haA')⟩) (notMem_erase u A₁)⟩
  have hb₂ : (boundary (frontier R A₂)).Nonempty :=
    hbdry hf2 hne₂ ⟨ha.1, iff_of_false
      (fun hin => h.split.disjoint q (h.subset hq) a haq
        ((mem_insert.1 hin).resolve_left hau) haA') (not_not.2 (mem_insert_self u A₂))⟩
  have hs1 := isSurface_frontier (A := A₁) h.star.isThreeManifoldComplex
  have hs2 := isSurface_frontier (A := A₂) h.star.isThreeManifoldComplex
  have hk1 := h.star.isConnected_frontier hne₁ hc₁
  have hk2 := h.star.isConnected_frontier hne₂ hc₂
  have hle1 := eulerChar_le hs1.card_eq hs1.degree_le hk1
  have hle2 := eulerChar_le hs2.card_eq hs2.degree_le hk2
  rw [if_pos hb₁] at hle1
  rw [if_pos hb₂] at hle2
  exact ⟨⟨hs1, hk1, hb₁, by omega⟩, ⟨hs2, hk2, hb₂, by omega⟩⟩

/-- A mixed link triangle of one of the two sets is cut as for the old set. -/
theorem grid_eq_left {q t : Finset α} (hq : q ∈ R) (ht : t ⊆ q) (hut : u ∉ t)
    (hm : IsMixed A₁ t) : grid A t = grid A₁ t ∧ IsMixed A t := by
  obtain ⟨h1, h2⟩ := h.split.inter_eq_of_mixed (h.subset hq) ht hm
  obtain ⟨h3, h4⟩ := h.flip.inter_eq hut
  rw [grid, grid, IsMixed, ← h3, ← h4, h1, h2]
  exact ⟨rfl, hm⟩

/-- The piece in the star capped by the disc of the first set is a disc; its rim is over the link
triangles mixed for the second set. -/
theorem isDisc_capped :
    IsDisc (frontier R A ∪ frontier R A₁) ∧
      boundary (frontier R A ∪ frontier R A₁) =
        ((R.image fun q => q.erase u).filter (IsMixed A₂ ·)).image (grid A) := by
  obtain ⟨hu', hu1, hu2⟩ := h.mem_sides
  obtain ⟨hD₁, hD₂⟩ := h.isDisc_split
  have h4 := h.star.card_eq
  have hF := isSurface_frontier (A := A) h.star.isThreeManifoldComplex
  have hFc := h.star.isConnected_frontier h.exists_opposite h.connected
  have hsideA : ∀ {q}, ∀ Y ∈ cells A q, ∀ p ∈ Y, p.1 ≠ u := fun {q} Y hY p hp he => by
    have := (mem_product.1 ((mem_cells hY).1 hp)).1
    exact h.notMem (he ▸ (mem_inter.1 this).2)
  have hside1 : ∀ {q}, ∀ Y ∈ cells A₁ q, ∀ p ∈ Y, p.2 ≠ u := fun {q} Y hY p hp he => by
    have := (mem_product.1 ((mem_cells hY).1 hp)).2
    exact (mem_sdiff.1 this).2 (he ▸ hu1)
  have hdis : Disjoint (frontier R A) (frontier R A₁) := disjoint_left.2 fun Y hY hY₁ => by
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨r, hr, hYr⟩ := mem_frontier.1 hY₁
    have hu'' : u ∈ coords Y := by rw [(coords_of_mem_cells (h4 q hq) hYq).2.2]; exact h.star.mem q hq
    rcases mem_union.1 hu'' with hc | hc <;> obtain ⟨p, hp, he⟩ := mem_image.1 hc
    exacts [hsideA Y hYq p hp he, hside1 Y hYr p hp he]
  have hcoord : ∀ {X : Finset (α × α)}, X ∈ edges (frontier R A) → X ∈ edges (frontier R A₁) →
      u ∉ coords X := fun {X} hX hX₁ hu'' => by
    obtain ⟨-, Y, hY, hXY⟩ := mem_edges.1 hX
    obtain ⟨-, Y₁, hY₁, hXY₁⟩ := mem_edges.1 hX₁
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨r, hr, hYr⟩ := mem_frontier.1 hY₁
    rcases mem_union.1 hu'' with hc | hc <;> obtain ⟨p, hp, he⟩ := mem_image.1 hc
    exacts [hsideA Y hYq p (hXY hp) he, hside1 Y₁ hYr p (hXY₁ hp) he]
  have hb : boundary (frontier R A₁) ⊆ boundary (frontier R A) := fun X hX => by
    obtain ⟨t, ht, hm, hd, rfl⟩ := (mem_boundary_frontier h4).1 hX
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
    obtain ⟨hg, hmA⟩ := h.grid_eq_left (mem_filter.1 hq).1 (mem_filter.1 hq).2
      (h.star.notMem_of_degree_eq_one ht hd) hm
    exact (mem_boundary_frontier h4).2 ⟨t, ht, hmA, hd, hg.symm⟩
  have he : edges (frontier R A) ∩ edges (frontier R A₁) ⊆ boundary (frontier R A₁) := fun X hX => by
    obtain ⟨hX, hX₁⟩ := mem_inter.1 hX
    have hu'' := hcoord hX hX₁
    rcases (mem_edges_frontier h4).1 hX₁ with ⟨t, ht, hm, ⟨q, hq, htq⟩, rfl⟩ | ⟨q, hq, h2, rfl⟩
    · rw [coords_grid hm] at hu''
      refine (mem_boundary_frontier h4).2 ⟨t, ht, hm,
        le_antisymm (h.star.degree_le_one ht hu'') ?_, rfl⟩
      exact card_pos.2 ⟨q, mem_filter.2 ⟨hq, htq⟩⟩
    · rw [(diagonal_spec (h4 q hq) h2).2.1] at hu''
      exact absurd (h.star.mem q hq) hu''
  have hv : vertices (frontier R A) ∩ vertices (frontier R A₁) ⊆
      vertices (boundary (frontier R A₁)) := fun p hp => by
    obtain ⟨hp, hp₁⟩ := mem_inter.1 hp
    obtain ⟨Y, hY, hpY⟩ := mem_vertices.1 hp
    obtain ⟨Y₁, hY₁, hpY₁⟩ := mem_vertices.1 hp₁
    obtain ⟨q', hq', hYq⟩ := mem_frontier.1 hY
    obtain ⟨q, hq, hYr⟩ := mem_frontier.1 hY₁
    obtain ⟨ha, hb⟩ := mem_product.1 ((mem_cells hYr).1 hpY₁)
    have ha' : p.1 ∈ q.erase u := mem_erase.2 ⟨hsideA Y hYq p hpY, (mem_inter.1 ha).1⟩
    have hb' : p.2 ∈ q.erase u := mem_erase.2 ⟨hside1 Y₁ hYr p hpY₁, (mem_sdiff.1 hb).1⟩
    have hpg : p ∈ grid A₁ (q.erase u) := mem_product.2
      ⟨mem_inter.2 ⟨ha', (mem_inter.1 ha).2⟩, mem_sdiff.2 ⟨hb', (mem_sdiff.1 hb).2⟩⟩
    exact mem_vertices.2 ⟨_, (mem_boundary_frontier h4).2 ⟨q.erase u, (h.star.degree_erase hq).1,
      nonempty_product.1 ⟨p, hpg⟩, (h.star.degree_erase hq).2, rfl⟩, hpg⟩
  have hbd : boundary (frontier R A) \ boundary (frontier R A₁) =
      ((R.image fun q => q.erase u).filter (IsMixed A₂ ·)).image (grid A) := by
    ext X
    simp only [mem_sdiff, mem_boundary_frontier h4, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨t, ht, hm, hd, rfl⟩, hn⟩
      obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
      obtain ⟨hq, htq⟩ := mem_filter.1 hq
      have hut := h.star.notMem_of_degree_eq_one ht hd
      have htq' : q.erase u = t := (eq_of_subset_of_card_le (fun x hx =>
        mem_erase.2 ⟨fun (he : x = u) => hut (he ▸ hx), htq hx⟩)
        (by rw [(h.star.degree_erase hq).1, ht])).symm
      refine ⟨t, ⟨⟨q, hq, htq'⟩, ?_⟩, rfl⟩
      refine (((h.split.isMixed_iff (h.subset hq) htq).1.1
        ((h.flip.isMixed_iff hut).2 hm))).resolve_left fun hm1 => hn ⟨t, ht, hm1, hd, ?_⟩
      exact (h.grid_eq_left hq htq hut hm1).1
    · rintro ⟨t, ⟨⟨q, hq, rfl⟩, hm⟩, rfl⟩
      have hm' := ((h.split.isMixed_iff (h.subset hq) (erase_subset u q)).1.2 (.inr hm))
      have hmA := (h.flip.isMixed_iff (notMem_erase u q)).1 hm'
      refine ⟨⟨_, (h.star.degree_erase hq).1, hmA, (h.star.degree_erase hq).2, rfl⟩, ?_⟩
      rintro ⟨t, ht, hm1, hd, he⟩
      have := congrArg coords he
      rw [coords_grid hmA, coords_grid hm1] at this
      subst this
      exact (h.split.isMixed_iff (h.subset hq) (erase_subset u q)).2 ⟨hm1, hm⟩
  have hne : (boundary (frontier R A) \ boundary (frontier R A₁)).Nonempty := by
    rw [hbd]
    obtain ⟨X, hX⟩ := hD₂.boundary_nonempty
    obtain ⟨t, ht, hm, hd, rfl⟩ := (mem_boundary_frontier h4).1 hX
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
    obtain ⟨hq, htq⟩ := mem_filter.1 hq
    have hut := h.star.notMem_of_degree_eq_one ht hd
    exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_image.2 ⟨q, hq, (eq_of_subset_of_card_le
      (fun x hx => mem_erase.2 ⟨fun (he : x = u) => hut (he ▸ hx), htq hx⟩)
      (by rw [(h.star.degree_erase hq).1, ht])).symm⟩, hm⟩)⟩
  rw [← hbd]
  exact IsSurface.isDisc_union hF hFc hD₁ hdis hb he hv hne
    (h.star.eulerChar_frontier_eq.trans h.euler_eq)

/-- The old frontier over the star and the tetrahedra of the second set is a disc with the rim
of the first. -/
theorem isDisc_beside (hS : IsSurface (frontier Q A)) (hχ : eulerChar (frontier Q A₂) = 2)
    (hclosed : ∀ t : Finset α, t.card = 3 → IsMixed A₂ t → degree Q t ≠ 1)
    (hreach : ∀ q ∈ Q, IsMixed A₂ q →
      ∃ r ∈ R, Relation.ReflTransGen (Linked Q A') q r) :
    IsDisc (frontier (Q.filter fun q => u ∈ q ∨ IsMixed A₂ q) A) ∧
      boundary (frontier (Q.filter fun q => u ∈ q ∨ IsMixed A₂ q) A) =
        boundary (frontier R A₁) := by
  set Q' := Q.filter (fun q => u ∈ q ∨ IsMixed A₂ q) with hQ'
  obtain ⟨hu', hu1, hu2⟩ := h.mem_sides
  obtain ⟨hD₁, -⟩ := h.isDisc_split
  have h4' : ∀ q ∈ Q', q.card = 4 := fun q hq => h.card_eq q (mem_filter.1 hq).1
  have hR' : R = Q'.filter (u ∈ ·) := by
    ext q
    simp only [hQ', h.filter_eq, mem_filter]
    tauto
  have hRQ' : R ⊆ Q' := hR' ▸ filter_subset _ _
  have hsplit := h.split.mono (filter_subset (fun q => u ∈ q ∨ IsMixed A₂ q) Q)
  have hout : ∀ {q t}, q ∈ Q' → t ⊆ q → IsMixed A₁ t → q ∈ R := fun {q t} hq ht hm => by
    refine hR'.ge (mem_filter.2 ⟨hq, (mem_filter.1 hq).2.resolve_right fun h2 => ?_⟩)
    exact (h.split.isMixed_iff (mem_filter.1 hq).1 subset_rfl).2
      ⟨⟨hm.1.mono (inter_subset_inter ht subset_rfl),
        hm.2.mono (sdiff_subset_sdiff ht subset_rfl)⟩, h2⟩
  have hin : ∀ {q t}, q ∈ Q → t ⊆ q → IsMixed A₂ t → q ∈ Q' := fun {q t} hq ht hm =>
    mem_filter.2 ⟨hq, .inr ⟨hm.1.mono (inter_subset_inter ht subset_rfl),
      hm.2.mono (sdiff_subset_sdiff ht subset_rfl)⟩⟩
  have hχE : eulerChar (frontier Q' A) = 1 := by
    have h1 := h.star.eulerChar_frontier_flip h.flip h4' hR'
    have h2 := h.star.oppositeEuler_add h.flip
    rw [h.euler_eq] at h1 h2
    have h3 := hsplit.eulerChar_eq h4'
    have h5 : eulerChar (frontier Q' A₁) = 1 := by
      rw [← hD₁.eulerChar_eq, eulerChar_frontier h4', eulerChar_frontier h.star.card_eq]
      refine congrArg alternatingCount ?_
      ext s
      simp only [mem_filter, mem_simplices]
      exact ⟨fun ⟨⟨hne, q, hq, hsq⟩, hm⟩ => ⟨⟨hne, q, hout hq hsq hm, hsq⟩, hm⟩,
        fun ⟨⟨hne, q, hq, hsq⟩, hm⟩ => ⟨⟨hne, q, hRQ' hq, hsq⟩, hm⟩⟩
    have h6 : eulerChar (frontier Q' A₂) = 2 := by
      rw [← hχ, eulerChar_frontier h4', eulerChar_frontier h.card_eq]
      refine congrArg alternatingCount ?_
      ext s
      simp only [mem_filter, mem_simplices]
      exact ⟨fun ⟨⟨hne, q, hq, hsq⟩, hm⟩ => ⟨⟨hne, q, (mem_filter.1 hq).1, hsq⟩, hm⟩,
        fun ⟨⟨hne, q, hq, hsq⟩, hm⟩ => ⟨⟨hne, q, hin hq hsq hm, hsq⟩, hm⟩⟩
    linarith
  have hbd : boundary (frontier Q' A) = boundary (frontier R A₁) := by
    ext X
    rw [mem_boundary_frontier h4', mem_boundary_frontier h.star.card_eq]
    constructor
    · rintro ⟨t, ht, hm, hd, rfl⟩
      obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q'.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
      obtain ⟨hq, htq⟩ := mem_filter.1 hq
      have hut : u ∉ t := fun hut => by
        have hdR : degree R t = 1 := by
          rw [← hd, degree, degree, hR', filter_filter]
          exact congrArg card (filter_congr fun r _ =>
            ⟨And.right, fun hr => ⟨hr hut, hr⟩⟩)
        exact h.star.degree_ne_one ht hut hdR
      rcases (h.split.isMixed_iff (mem_filter.1 hq).1 htq).1.1
          ((h.flip.isMixed_iff hut).2 hm) with hm1 | hm2
      · refine ⟨t, ht, hm1, ?_, (h.grid_eq_left (hout hq htq hm1) htq hut hm1).1⟩
        rw [← hd, degree, degree]
        exact congrArg card (Subset.antisymm (filter_subset_filter _ hRQ') fun r hr =>
          mem_filter.2 ⟨hout (mem_filter.1 hr).1 (mem_filter.1 hr).2 hm1, (mem_filter.1 hr).2⟩)
      · refine absurd ?_ (hclosed t ht hm2)
        rw [← hd, degree, degree]
        exact congrArg card (Subset.antisymm (fun r hr => mem_filter.2
          ⟨hin (mem_filter.1 hr).1 (mem_filter.1 hr).2 hm2, (mem_filter.1 hr).2⟩)
          (filter_subset_filter _ (filter_subset _ _)))
    · rintro ⟨t, ht, hm1, hd, rfl⟩
      obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
      obtain ⟨hq, htq⟩ := mem_filter.1 hq
      obtain ⟨hg, hmA⟩ := h.grid_eq_left hq htq (h.star.notMem_of_degree_eq_one ht hd) hm1
      refine ⟨t, ht, hmA, ?_, hg.symm⟩
      rw [← hd, degree, degree]
      exact congrArg card (Subset.antisymm (fun r hr => mem_filter.2
        ⟨hout (mem_filter.1 hr).1 (mem_filter.1 hr).2 hm1, (mem_filter.1 hr).2⟩)
        (filter_subset_filter _ hRQ'))
  have hsub : frontier Q' A ⊆ frontier Q A := biUnion_subset_biUnion_of_subset_left _
    (filter_subset _ _)
  have hsubR : frontier R A ⊆ frontier Q' A := biUnion_subset_biUnion_of_subset_left _ hRQ'
  refine ⟨⟨⟨fun Y hY => card_of_mem_frontier hY, fun X hX => ?_, ?_⟩, ?_, ?_, hχE⟩, hbd⟩
  · exact (card_le_card (filter_subset_filter _ hsub)).trans
      (hS.degree_le X (edges_mono hsub hX))
  · intro p Y hY hpY Y' hY' hpY'
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨ha, hb⟩ := mem_product.1 ((mem_cells hYq).1 hpY)
    set c : Finset α := {p.1, p.2}
    have hcq : c ⊆ q := by
      simp [c, insert_subset_iff, (mem_inter.1 ha).1, (mem_sdiff.1 hb).1]
    have hpq : ∀ {Z r}, r ∈ Q → Z ∈ cells A r → p ∈ Z → c ⊆ r := fun {Z r} hr hZ hp => by
      obtain ⟨hx, hy⟩ := mem_product.1 ((mem_cells hZ).1 hp)
      simp [c, insert_subset_iff, (mem_inter.1 hx).1, (mem_sdiff.1 hy).1]
    by_cases hc2 : IsMixed A₂ c
    · have hkeep : ∀ Z, Relation.ReflTransGen (Adj (frontier Q A) (p ∈ ·)) Y Z →
          Z ∈ frontier Q' A ∧ Relation.ReflTransGen (Adj (frontier Q' A) (p ∈ ·)) Y Z := by
        intro Z hZ
        induction hZ with
        | refl => exact ⟨hY, .refl⟩
        | @tail Z Z' _ hzz ih =>
          obtain ⟨-, hZ', e, he, hpe, heZ, heZ'⟩ := hzz
          obtain ⟨r, hr, hZr⟩ := mem_frontier.1 hZ'
          have hmem : Z' ∈ frontier Q' A :=
            mem_frontier.2 ⟨r, hin hr (hpq hr hZr (heZ' hpe)) hc2, hZr⟩
          exact ⟨hmem, ih.2.tail ⟨ih.1, hmem, e,
            mem_edges.2 ⟨(mem_edges.1 he).1, Z, ih.1, heZ⟩, hpe, heZ, heZ'⟩⟩
      exact (hkeep Y' (hS.star_connected p Y (hsub hY) hpY Y' (hsub hY') hpY')).2
    · have hinR : ∀ {Z}, Z ∈ frontier Q' A → p ∈ Z → Z ∈ frontier R A := fun {Z} hZ hp => by
        obtain ⟨r, hr, hZr⟩ := mem_frontier.1 hZ
        refine mem_frontier.2 ⟨r, ?_, hZr⟩
        have hcr := hpq (mem_filter.1 hr).1 hZr hp
        by_cases huc : u ∈ c
        · exact hR'.ge (mem_filter.2 ⟨hr, hcr huc⟩)
        have hmc : IsMixed A c := ⟨⟨p.1, mem_inter.2 ⟨by simp [c], (mem_inter.1 ha).2⟩⟩,
          ⟨p.2, mem_sdiff.2 ⟨by simp [c], (mem_sdiff.1 hb).2⟩⟩⟩
        exact hout hr hcr (((h.split.isMixed_iff (mem_filter.1 hr).1 hcr).1.1
          ((h.flip.isMixed_iff huc).2 hmc)).resolve_right hc2)
      exact Relation.ReflTransGen.mono (fun _ _ ⟨h₁, h₂, e, he, h₃⟩ =>
        ⟨hsubR h₁, hsubR h₂, e, edges_mono hsubR he, h₃⟩) _ _
        ((isSurface_frontier h.star.isThreeManifoldComplex).star_connected p Y (hinR hY hpY) hpY
          Y' (hinR hY' hpY') hpY')
  · obtain ⟨a₀, ha₀⟩ := h.exists_opposite
    obtain ⟨⟨r₀, hr₀, har₀⟩, -⟩ := singleton_mem_linkSimplices.1 ha₀.1
    have hm₀ : IsMixed A r₀ :=
      (IsInteriorStar.isMixed_iff hr₀ (h.star.mem r₀ hr₀)).2 ⟨a₀, har₀, ha₀⟩
    have hinR : ∀ r ∈ R, IsMixed A r → Relation.ReflTransGen (Linked Q' A) r r₀ := fun r hr hm => by
      obtain ⟨a, har, ha⟩ := (IsInteriorStar.isMixed_iff hr (h.star.mem r hr)).1 hm
      exact linked_mono hRQ'
        (h.star.linked_of_opposite (h.connected a a₀ ha ha₀) ha hr har hr₀ har₀)
    refine isConnected_frontier_of_mixed_linked h4' (hRQ' hr₀) hm₀ fun q hq hm => ?_
    by_cases huq : u ∈ q
    · exact hinR q (hR'.ge (mem_filter.2 ⟨hq, huq⟩)) hm
    have hm2 : IsMixed A₂ q := (mem_filter.1 hq).2.resolve_left huq
    obtain ⟨r, hr, hqr⟩ := hreach q (mem_filter.1 hq).1 hm2
    have key : ∀ p, Relation.ReflTransGen (Linked Q A') q p →
        (∃ r ∈ R, IsMixed A r ∧ Relation.ReflTransGen (Linked Q' A) q r) ∨
          u ∉ p ∧ p ∈ Q' ∧ IsMixed A₂ p ∧ Relation.ReflTransGen (Linked Q' A) q p := by
      intro p hp
      induction hp with
      | refl => exact .inr ⟨huq, hq, hm2, .refl⟩
      | @tail p p' hqp hpp ih =>
        rcases ih with h' | ⟨hup, hpQ', hmp, hlp⟩
        · exact .inl h'
        obtain ⟨hp, hp', t, ht, hmt, htp, htp'⟩ := hpp
        have hmt2 : IsMixed A₂ t := ((h.split.isMixed_iff hp htp).1.1 hmt).resolve_left fun h1 =>
          (h.split.isMixed_iff hp subset_rfl).2 ⟨⟨h1.1.mono (inter_subset_inter htp subset_rfl),
            h1.2.mono (sdiff_subset_sdiff htp subset_rfl)⟩, hmp⟩
        have hmtA : IsMixed A t := (h.flip.isMixed_iff fun hut => hup (htp hut)).1 hmt
        have hp'Q : p' ∈ Q' := hin hp' htp' hmt2
        have hstep := hlp.tail ⟨hpQ', hp'Q, t, ht, hmtA, htp, htp'⟩
        by_cases hup' : u ∈ p'
        · exact .inl ⟨p', hR'.ge (mem_filter.2 ⟨hp'Q, hup'⟩),
            ⟨hmtA.1.mono (inter_subset_inter htp' subset_rfl),
              hmtA.2.mono (sdiff_subset_sdiff htp' subset_rfl)⟩, hstep⟩
        · exact .inr ⟨hup', hp'Q, ⟨hmt2.1.mono (inter_subset_inter htp' subset_rfl),
            hmt2.2.mono (sdiff_subset_sdiff htp' subset_rfl)⟩, hstep⟩
    rcases key r hqr with ⟨r', hr', hmr', hl⟩ | ⟨hur, -⟩
    · exact hl.trans (hinR r' hr' hmr')
    · exact absurd (h.star.mem r hr) hur
  · exact hbd ▸ hD₁.boundary_nonempty

end IsSplitSaddle

end Canon.TriangleSurface
