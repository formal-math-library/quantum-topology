import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarLink

/-!
# The frontier at an interior vertex and the change of side of the vertex

The part of a frontier inside the tetrahedra around an interior vertex has the Euler characteristic
of the link part on the other side from the vertex, is connected with it, and has the same boundary
edges whichever side the vertex is on. Moving the vertex to the other side changes the Euler
characteristic of the whole frontier by the difference of the two parts of the link, and keeps the
frontier connected up to the pieces of the new part.

* `Canon.TriangleSurface.IsInteriorStar.isDisc_frontier`: a connected part of Euler characteristic
  one gives a disc.
* `Canon.TriangleSurface.IsInteriorStar.eulerChar_frontier_flip`: the change of the characteristic.
* `Canon.TriangleSurface.IsInteriorStar.exists_linked_flip`: the components after the change.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α] {Q R : Finset (Finset α)} {A A' : Finset α} {u a b : α}
  {q q' t s : Finset α} {Y Y' : Finset (α × α)}

/-- Linked members stay linked in a larger family. -/
theorem linked_mono (hRQ : R ⊆ Q) (h : Relation.ReflTransGen (Linked R A) q q') :
    Relation.ReflTransGen (Linked Q A) q q' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨hRQ h₁, hRQ h₂, h₃⟩) _ _ h

/-- Tetrahedra with cuts in one component of the frontier are linked. -/
theorem linked_of_reflTransGen_adj (h4 : ∀ q ∈ Q, q.card = 4)
    (h : Relation.ReflTransGen (Adj (frontier Q A) fun _ => True) Y Y') (hq : q ∈ Q)
    (hY : Y ∈ cells A q) (hq' : q' ∈ Q) (hY' : Y' ∈ cells A q') :
    Relation.ReflTransGen (Linked Q A) q q' := by
  induction h generalizing q' with
  | refl =>
    rw [← (coords_of_mem_cells (h4 q hq) hY).2.2, (coords_of_mem_cells (h4 q' hq') hY').2.2]
  | @tail Z Z' _ hZ ih =>
    obtain ⟨hZS, -, X, hX, -, hXZ, hXZ'⟩ := hZ
    obtain ⟨r, hr, hZr⟩ := mem_frontier.1 hZS
    have hr' := coords_of_mem_cells (h4 r hr) hZr
    have hq'c := coords_of_mem_cells (h4 q' hq') hY'
    have h₁ := coords_mono hXZ
    have h₂ := coords_mono hXZ'
    rw [hr'.2.2] at h₁
    rw [hq'c.2.2] at h₂
    rcases (mem_edges_frontier h4).1 hX with ⟨w, hw, hm, -, rfl⟩ | ⟨p, hp, h2, rfl⟩
    · rw [coords_grid hm] at h₁ h₂
      exact (ih hr hZr).tail ⟨hr, hq', w, hw, hm, h₁, h₂⟩
    · rw [(diagonal_spec (h4 p hp) h2).2.1] at h₁ h₂
      rw [← eq_of_subset_of_card_le h₂ (by rw [h4 p hp, h4 q' hq'])]
      rw [eq_of_subset_of_card_le h₁ (by rw [h4 p hp, h4 r hr])]
      exact ih hr hZr

/-- The mixed tetrahedra of a connected frontier are linked. -/
theorem linked_of_isConnected (h4 : ∀ q ∈ Q, q.card = 4) (hconn : IsConnected (frontier Q A))
    (hq : q ∈ Q) (hm : IsMixed A q) (hq' : q' ∈ Q) (hm' : IsMixed A q') :
    Relation.ReflTransGen (Linked Q A) q q' := by
  obtain ⟨Y, hY⟩ := card_pos.1 (show 0 < (cells A q).card by
    rcases card_cells (h4 q hq) hm with h | h <;> omega)
  obtain ⟨Y', hY'⟩ := card_pos.1 (show 0 < (cells A q').card by
    rcases card_cells (h4 q' hq') hm' with h | h <;> omega)
  exact linked_of_reflTransGen_adj h4 (hconn.2 Y (mem_frontier.2 ⟨q, hq, hY⟩) Y'
    (mem_frontier.2 ⟨q', hq', hY'⟩)) hq hY hq' hY'

namespace IsInteriorStar

variable (h : IsInteriorStar R u)
include h

/-- The mixed simplices at the vertex count with signs as the other side of the link. -/
theorem alternatingCount_mixed_mem :
    alternatingCount (((simplices R).filter (IsMixed A ·)).filter (u ∈ ·)) =
      oppositeEuler R A u := by
  set G := (linkSimplices R u).filter fun s => ∀ a ∈ s, (a ∈ A ↔ u ∉ A) with hG
  set M := (linkSimplices R u).filter (IsMixed A ·) with hM
  have hset : ((simplices R).filter (IsMixed A ·)).filter (u ∈ ·) = (G ∪ M).image (insert u) := by
    ext s
    simp only [mem_filter, mem_image, mem_union, hG, hM]
    constructor
    · rintro ⟨⟨hs, hm⟩, hus⟩
      obtain ⟨-, q, hq, hsq⟩ := mem_simplices.1 hs
      refine ⟨s.erase u, ?_, insert_erase hus⟩
      obtain ⟨w, hw, hwu⟩ : ∃ w ∈ s, w ≠ u := by
        obtain ⟨x, hx⟩ := hm.1
        obtain ⟨y, hy⟩ := hm.2
        rw [mem_inter] at hx
        rw [mem_sdiff] at hy
        by_contra hall
        push Not at hall
        exact hy.2 (hall y hy.1 ▸ hall x hx.1 ▸ hx.2)
      have hlink : s.erase u ∈ linkSimplices R u := mem_linkSimplices.2
        ⟨⟨w, mem_erase.2 ⟨hwu, hw⟩⟩, ⟨q, hq, (erase_subset u s).trans hsq⟩, notMem_erase u s⟩
      by_cases hmix : IsMixed A (s.erase u)
      · exact .inr ⟨hlink, hmix⟩
      refine .inl ⟨hlink, fun a ha => ?_⟩
      obtain ⟨hau, has⟩ := mem_erase.1 ha
      by_contra hne
      have hsame : ∀ x ∈ s, (x ∈ A ↔ u ∈ A) := fun x hx => by
        rcases eq_or_ne x u with rfl | hxu
        · rfl
        by_contra hxA
        refine hmix ⟨?_, ?_⟩
        · by_cases haA : a ∈ A
          · exact ⟨a, mem_inter.2 ⟨ha, haA⟩⟩
          · exact ⟨x, mem_inter.2 ⟨mem_erase.2 ⟨hxu, hx⟩, by tauto⟩⟩
        · by_cases haA : a ∈ A
          · exact ⟨x, mem_sdiff.2 ⟨mem_erase.2 ⟨hxu, hx⟩, by tauto⟩⟩
          · exact ⟨a, mem_sdiff.2 ⟨ha, haA⟩⟩
      obtain ⟨x, hx⟩ := hm.1
      obtain ⟨y, hy⟩ := hm.2
      rw [mem_inter] at hx
      rw [mem_sdiff] at hy
      exact hy.2 ((hsame y hy.1).2 ((hsame x hx.1).1 hx.2))
    · rintro ⟨s, hs, rfl⟩
      have hlink : s ∈ linkSimplices R u := hs.elim (·.1) (·.1)
      obtain ⟨⟨a, ha⟩, ⟨q, hq, hsq⟩, -⟩ := mem_linkSimplices.1 hlink
      refine ⟨⟨mem_simplices.2 ⟨insert_nonempty u s, q, hq, insert_subset (h.mem q hq) hsq⟩, ?_⟩,
        mem_insert_self u s⟩
      rcases hs with ⟨-, hall⟩ | ⟨-, hm⟩
      · by_cases huA : u ∈ A
        · exact ⟨⟨u, mem_inter.2 ⟨mem_insert_self u s, huA⟩⟩,
            ⟨a, mem_sdiff.2 ⟨mem_insert_of_mem ha, fun h' => (hall a ha).1 h' huA⟩⟩⟩
        · exact ⟨⟨a, mem_inter.2 ⟨mem_insert_of_mem ha, (hall a ha).2 huA⟩⟩,
            ⟨u, mem_sdiff.2 ⟨mem_insert_self u s, huA⟩⟩⟩
      · exact ⟨hm.1.mono (inter_subset_inter (subset_insert u s) subset_rfl),
          hm.2.mono (sdiff_subset_sdiff (subset_insert u s) subset_rfl)⟩
  have hout : ∀ s ∈ G ∪ M, u ∉ s := fun s hs =>
    (mem_linkSimplices.1 ((mem_union.1 hs).elim (fun h' => (mem_filter.1 h').1)
      fun h' => (mem_filter.1 h').1)).2.2
  have hdis : Disjoint G M := disjoint_left.2 fun s hs hs' => by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (mem_filter.1 hs').2
    rw [mem_inter] at hx
    rw [mem_sdiff] at hy
    have := (mem_filter.1 hs).2 x hx.1
    have := (mem_filter.1 hs).2 y hy.1
    tauto
  rw [alternatingCount, hset, sum_image fun s hs s' hs' he => by
      rw [← erase_insert (hout s hs), ← erase_insert (hout s' hs'), he],
    sum_congr rfl (g := fun s => -(-1 : ℤ) ^ s.card) fun s hs => by
      rw [card_insert_of_notMem (hout s hs), pow_succ]; ring,
    sum_neg_distrib, sum_union hdis]
  have hz : ∑ s ∈ M, (-1 : ℤ) ^ s.card = 0 := h.alternatingCount_mixed_linkSimplices
  rw [hz, add_zero]
  rfl

/-- The characteristic of the frontier in the star. -/
theorem eulerChar_frontier_eq : eulerChar (frontier R A) = oppositeEuler R A u := by
  rw [eulerChar_frontier h.card_eq, ← h.alternatingCount_mixed_mem (A := A)]
  simp only [alternatingCount]
  rw [← sum_filter_add_sum_filter_not _ (u ∈ ·), add_eq_left]
  have hset : ((simplices R).filter (IsMixed A ·)).filter (fun s => ¬ u ∈ s) =
      (linkSimplices R u).filter (IsMixed A ·) := filter_comm ..
  rw [hset]
  exact h.alternatingCount_mixed_linkSimplices

/-- A connected other side gives a connected frontier. -/
theorem isConnected_frontier (hne : ∃ a, IsOpposite R A u a)
    (hconn : ∀ a b, IsOpposite R A u a → IsOpposite R A u b →
      Relation.ReflTransGen (OppositeAdj R A u) a b) :
    IsConnected (frontier R A) := by
  refine ⟨?_, fun Y hY Y' hY' => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨⟨q, hq, haq⟩, -⟩ := singleton_mem_linkSimplices.1 ha.1
    obtain ⟨Y, hY⟩ := card_pos.1 (show 0 < (cells A q).card by
      rcases card_cells (h.card_eq q hq)
        ((isMixed_iff hq (h.mem q hq)).2 ⟨a, haq, ha⟩) with h' | h' <;> omega)
    exact ⟨Y, mem_frontier.2 ⟨q, hq, hY⟩⟩
  · obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
    obtain ⟨a, haq, ha⟩ := (isMixed_iff hq (h.mem q hq)).1 (mem_cells hYq).2.2
    obtain ⟨b, hbq, hb⟩ := (isMixed_iff hq' (h.mem q' hq')).1 (mem_cells hYq').2.2
    exact reflTransGen_adj_of_linked h.card_eq hq
      (h.linked_of_opposite (hconn a b ha hb) ha hq haq hq' hbq) hYq hYq'

/-- A link with vertices on both sides has a mixed triangle. -/
theorem exists_isMixed_erase (hA : IsFlip A A' u) (ha : IsOpposite R A u a)
    (hb : IsOpposite R A' u b) : ∃ q ∈ R, IsMixed A (q.erase u) := by
  by_contra hno
  push Not at hno
  have hsame : ∀ q ∈ R, ∀ x ∈ q, x ≠ u → ∀ y ∈ q, y ≠ u → (x ∈ A → y ∈ A) :=
    fun q hq x hx hxu y hy hyu hxA => by_contra fun hyA => hno q hq
      ⟨⟨x, mem_inter.2 ⟨mem_erase.2 ⟨hxu, hx⟩, hxA⟩⟩,
        ⟨y, mem_sdiff.2 ⟨mem_erase.2 ⟨hyu, hy⟩, hyA⟩⟩⟩
  obtain ⟨⟨q, hq, haq⟩, hau⟩ := singleton_mem_linkSimplices.1 ha.1
  obtain ⟨⟨q', hq', hbq⟩, hbu⟩ := singleton_mem_linkSimplices.1 hb.1
  have key : ∀ r, Relation.ReflTransGen (TetAdj R {u}) q r →
      ∀ x ∈ r, x ≠ u → (x ∈ A ↔ a ∈ A) := by
    intro r hr
    induction hr with
    | refl => exact fun x hx hxu => ⟨hsame q hq x hx hxu a haq hau, hsame q hq a haq hau x hx hxu⟩
    | @tail r r' _ hrr ih =>
      obtain ⟨hr, hr', t, ht, hut, htr, htr'⟩ := hrr
      obtain ⟨w, hw, hwu⟩ := exists_mem_ne (s := t) (by omega) u
      exact fun x hx hxu => Iff.trans ⟨hsame r' hr' x hx hxu w (htr' hw) hwu,
        hsame r' hr' w (htr' hw) hwu x hx hxu⟩ (ih w (htr hw) hwu)
  have h1 := key q' (h.star_connected {u} (mem_singleton_self u) (by simp) q hq
    (singleton_subset_iff.2 (h.mem q hq)) q' hq' (singleton_subset_iff.2 (h.mem q' hq'))) b hbq hbu
  have h2 := hb.2
  rw [hA.mem_iff hbu, hA.mem_self_iff] at h2
  have h3 := ha.2
  tauto

/-- A connected other side of characteristic one gives a disc. -/
theorem isDisc_frontier (hA : IsFlip A A' u) (hne : ∃ a, IsOpposite R A u a)
    (hne' : ∃ b, IsOpposite R A' u b)
    (hconn : ∀ a b, IsOpposite R A u a → IsOpposite R A u b →
      Relation.ReflTransGen (OppositeAdj R A u) a b)
    (hχ : oppositeEuler R A u = 1) : IsDisc (frontier R A) := by
  refine ⟨isSurface_frontier h.isThreeManifoldComplex, h.isConnected_frontier hne hconn, ?_,
    h.eulerChar_frontier_eq.trans hχ⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hne'
  obtain ⟨q, hq, hm⟩ := h.exists_isMixed_erase hA ha hb
  exact ⟨grid A (q.erase u), (mem_boundary_frontier h.card_eq).2
    ⟨q.erase u, (h.degree_erase hq).1, hm, (h.degree_erase hq).2, rfl⟩⟩

/-- The change of the characteristic when the vertex changes its side. -/
theorem eulerChar_frontier_flip (hA : IsFlip A A' u) (h4 : ∀ q ∈ Q, q.card = 4)
    (hR : R = Q.filter (u ∈ ·)) :
    eulerChar (frontier Q A') - eulerChar (frontier Q A) =
      oppositeEuler R A' u - oppositeEuler R A u := by
  have hsimp : ∀ {B : Finset α}, ((simplices Q).filter (IsMixed B ·)).filter (u ∈ ·) =
      ((simplices R).filter (IsMixed B ·)).filter (u ∈ ·) := fun {B} => by
    ext s
    simp only [mem_filter, mem_simplices, hR]
    exact ⟨fun ⟨⟨⟨hne, q, hq, hsq⟩, hm⟩, hus⟩ => ⟨⟨⟨hne, q, ⟨hq, hsq hus⟩, hsq⟩, hm⟩, hus⟩,
      fun ⟨⟨⟨hne, q, hq, hsq⟩, hm⟩, hus⟩ => ⟨⟨⟨hne, q, hq.1, hsq⟩, hm⟩, hus⟩⟩
  have hout : ((simplices Q).filter (IsMixed A' ·)).filter (fun s => ¬ u ∈ s) =
      ((simplices Q).filter (IsMixed A ·)).filter fun s => ¬ u ∈ s := by
    ext s
    simp only [mem_filter]
    exact ⟨fun ⟨⟨hs, hm⟩, hus⟩ => ⟨⟨hs, (hA.isMixed_iff hus).1 hm⟩, hus⟩,
      fun ⟨⟨hs, hm⟩, hus⟩ => ⟨⟨hs, (hA.isMixed_iff hus).2 hm⟩, hus⟩⟩
  rw [eulerChar_frontier h4, eulerChar_frontier h4, ← h.alternatingCount_mixed_mem (A := A'),
    ← h.alternatingCount_mixed_mem (A := A)]
  simp only [alternatingCount]
  rw [← sum_filter_add_sum_filter_not ((simplices Q).filter (IsMixed A' ·)) (u ∈ ·),
    ← sum_filter_add_sum_filter_not ((simplices Q).filter (IsMixed A ·)) (u ∈ ·), hsimp, hsimp,
    hout]
  ring

omit h in
/-- After the change every mixed tetrahedron is linked to a mixed one at the vertex, if the
frontier was connected and met the tetrahedra at the vertex. -/
theorem exists_linked_flip (hA : IsFlip A A' u) (h4 : ∀ q ∈ Q, q.card = 4)
    (hR : R = Q.filter (u ∈ ·)) (hconn : IsConnected (frontier Q A)) {r₀ : Finset α}
    (hr₀ : r₀ ∈ R) (hm₀ : IsMixed A r₀) (hq : q ∈ Q) (hm : IsMixed A' q) :
    ∃ r ∈ R, IsMixed A' r ∧ Relation.ReflTransGen (Linked Q A') q r := by
  have hmem : ∀ {p : Finset α}, p ∈ R ↔ p ∈ Q ∧ u ∈ p := fun {p} => by simp [hR]
  by_cases huq : u ∈ q
  · exact ⟨q, hmem.2 ⟨hq, huq⟩, hm, .refl⟩
  have key : ∀ p, Relation.ReflTransGen (Linked Q A) q p →
      (∃ r ∈ R, IsMixed A' r ∧ Relation.ReflTransGen (Linked Q A') q r) ∨
        u ∉ p ∧ Relation.ReflTransGen (Linked Q A') q p := by
    intro p hp
    induction hp with
    | refl => exact .inr ⟨huq, .refl⟩
    | @tail p p' _ hpp ih =>
      rcases ih with h' | ⟨hup, hqp⟩
      · exact .inl h'
      obtain ⟨hp, hp', t, ht, hmt, htp, htp'⟩ := hpp
      have hmt' := (hA.isMixed_iff fun hut => hup (htp hut)).2 hmt
      have hstep := hqp.tail ⟨hp, hp', t, ht, hmt', htp, htp'⟩
      by_cases hup' : u ∈ p'
      · exact .inl ⟨p', hmem.2 ⟨hp', hup'⟩,
          ⟨hmt'.1.mono (inter_subset_inter htp' subset_rfl),
            hmt'.2.mono (sdiff_subset_sdiff htp' subset_rfl)⟩, hstep⟩
      · exact .inr ⟨hup', hstep⟩
  rcases key r₀ (linked_of_isConnected h4 hconn hq ((hA.isMixed_iff huq).1 hm) (hmem.1 hr₀).1 hm₀)
    with h' | ⟨h', -⟩
  · exact h'
  · exact absurd (hmem.1 hr₀).2 h'

/-- After the change the frontier has no more components than the new part of the link. -/
theorem exists_linked_opposite_flip (hA : IsFlip A A' u) (h4 : ∀ q ∈ Q, q.card = 4)
    (hR : R = Q.filter (u ∈ ·)) (hconn : IsConnected (frontier Q A))
    (hne : ∃ a, IsOpposite R A u a) {B : Finset α}
    (hB : ∀ a, IsOpposite R A' u a → ∃ b ∈ B, Relation.ReflTransGen (OppositeAdj R A' u) a b)
    (hq : q ∈ Q) (hm : IsMixed A' q) :
    ∃ b ∈ B, ∀ r ∈ R, b ∈ r → Relation.ReflTransGen (Linked Q A') q r := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨⟨r₀, hr₀, har₀⟩, -⟩ := singleton_mem_linkSimplices.1 ha₀.1
  obtain ⟨r, hr, hmr, hqr⟩ := exists_linked_flip hA h4 hR hconn hr₀
    ((isMixed_iff hr₀ (h.mem r₀ hr₀)).2 ⟨a₀, har₀, ha₀⟩) hq hm
  obtain ⟨a, har, ha⟩ := (isMixed_iff hr (h.mem r hr)).1 hmr
  obtain ⟨b, hb, hab⟩ := hB a ha
  refine ⟨b, hb, fun r' hr' hbr' => hqr.trans (linked_mono ?_
    (h.linked_of_opposite hab ha hr har hr' hbr'))⟩
  exact hR ▸ filter_subset _ _

/-- A connected frontier stays connected when the new part of the link is connected. -/
theorem isConnected_frontier_flip (hA : IsFlip A A' u) (h4 : ∀ q ∈ Q, q.card = 4)
    (hR : R = Q.filter (u ∈ ·)) (hconn : IsConnected (frontier Q A))
    (hne : ∃ a, IsOpposite R A u a) (hne' : ∃ b, IsOpposite R A' u b)
    (hconn' : ∀ a b, IsOpposite R A' u a → IsOpposite R A' u b →
      Relation.ReflTransGen (OppositeAdj R A' u) a b) :
    IsConnected (frontier Q A') := by
  obtain ⟨b, hb⟩ := hne'
  obtain ⟨⟨r, hr, hbr⟩, -⟩ := singleton_mem_linkSimplices.1 hb.1
  have hrQ : r ∈ Q := (mem_filter.1 (hR ▸ hr)).1
  obtain ⟨Z, hZ⟩ := card_pos.1 (show 0 < (cells A' r).card by
    rcases card_cells (h4 r hrQ) ((isMixed_iff hr (h.mem r hr)).2 ⟨b, hbr, hb⟩) with h' | h' <;>
      omega)
  have hall : ∀ Y ∈ frontier Q A',
      Relation.ReflTransGen (Adj (frontier Q A') fun _ => True) Y Z := fun Y hY => by
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨b', hb', hqb⟩ := h.exists_linked_opposite_flip hA h4 hR hconn hne (B := {b})
      (fun a ha => ⟨b, mem_singleton_self b, hconn' a b ha hb⟩) hq (mem_cells hYq).2.2
    rw [mem_singleton.1 hb'] at hqb
    exact reflTransGen_adj_of_linked h4 hq (hqb r hr hbr) hYq hZ
  exact ⟨⟨Z, mem_frontier.2 ⟨r, hrQ, hZ⟩⟩,
    fun Y hY Y' hY' => (hall Y hY).trans (reflTransGen_adj_symm (hall Y' hY'))⟩

/-- When one side of the link gives a disc the other side is connected. -/
theorem oppositeAdj_flip_of_isDisc (hA : IsFlip A A' u) (hdisc : IsDisc (frontier R A))
    (ha : IsOpposite R A' u a) (hb : IsOpposite R A' u b) :
    Relation.ReflTransGen (OppositeAdj R A' u) a b := by
  -- two opposite vertices of one tetrahedron are adjacent
  have step : ∀ {q x y}, q ∈ R → x ∈ q → y ∈ q → IsOpposite R A' u x → IsOpposite R A' u y →
      Relation.ReflTransGen (OppositeAdj R A' u) x y := fun {q x y} hq hx hy hox hoy =>
    .single ⟨hox, hoy, q, hq, hx, hy⟩
  have symm : ∀ {x y}, Relation.ReflTransGen (OppositeAdj R A' u) x y →
      Relation.ReflTransGen (OppositeAdj R A' u) y x := fun {x y} hxy => by
    induction hxy with
    | refl => exact .refl
    | tail _ h' ih =>
      obtain ⟨h1, h2, q, hq, hx, hy⟩ := h'
      exact Relation.ReflTransGen.head ⟨h2, h1, q, hq, hy, hx⟩ ih
  -- a pair of a mixed link triangle has one coordinate on the side of `A'` opposite to the vertex
  let side : α × α → α := fun p => if u ∈ A then p.1 else p.2
  have hside : ∀ p ∈ vertices (boundary (frontier R A)), IsOpposite R A' u (side p) := fun p hp => by
    obtain ⟨X, hX, hpX⟩ := mem_vertices.1 hp
    obtain ⟨t, ht, hm, hd, rfl⟩ := (mem_boundary_frontier h.card_eq).1 hX
    have hut := h.notMem_of_degree_eq_one ht hd
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
    obtain ⟨hq, htq⟩ := mem_filter.1 hq
    simp only [grid, mem_product, mem_inter, mem_sdiff] at hpX
    have hu' := hA.mem_self_iff
    by_cases huA : u ∈ A
    · refine ⟨singleton_mem_linkSimplices.2 ⟨⟨q, hq, ?_⟩, ?_⟩, ?_⟩ <;> simp only [side, huA, if_true]
      · exact htq hpX.1.1
      · exact fun he => hut (he ▸ hpX.1.1)
      · rw [hA.mem_iff fun he => hut (he ▸ hpX.1.1)]
        tauto
    · refine ⟨singleton_mem_linkSimplices.2 ⟨⟨q, hq, ?_⟩, ?_⟩, ?_⟩ <;> simp only [side, huA, if_false]
      · exact htq hpX.2.1
      · exact fun he => hut (he ▸ hpX.2.1)
      · rw [hA.mem_iff fun he => hut (he ▸ hpX.2.1)]
        tauto
  have near : ∀ x, IsOpposite R A' u x → ∃ p ∈ vertices (boundary (frontier R A)),
      Relation.ReflTransGen (OppositeAdj R A' u) x (side p) := by
    intro x hx
    obtain ⟨⟨q, hq, hxq⟩, hxu⟩ := singleton_mem_linkSimplices.1 hx.1
    have hu' := hA.mem_self_iff
    have hxA : x ∈ A ↔ u ∈ A := by
      have := hx.2
      rw [hA.mem_iff hxu] at this
      tauto
    -- at a mixed tetrahedron the path reaches the rim
    have stop : ∀ {r y}, r ∈ R → y ∈ r → y ≠ u → IsOpposite R A' u y →
        IsMixed A (r.erase u) → ∃ p ∈ vertices (boundary (frontier R A)),
          Relation.ReflTransGen (OppositeAdj R A' u) y (side p) := fun {r y} hr hy _ hoy hm => by
      have hXb : grid A (r.erase u) ∈ boundary (frontier R A) := (mem_boundary_frontier h.card_eq).2
        ⟨r.erase u, (h.degree_erase hr).1, hm, (h.degree_erase hr).2, rfl⟩
      obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := id hm
      have hp : (z, w) ∈ vertices (boundary (frontier R A)) :=
        mem_vertices.2 ⟨_, hXb, mem_product.2 ⟨hz, hw⟩⟩
      refine ⟨(z, w), hp, step hr hy ?_ hoy (hside _ hp)⟩
      simp only [side]
      split_ifs
      · exact (mem_erase.1 (mem_inter.1 hz).1).2
      · exact (mem_erase.1 (mem_sdiff.1 hw).1).2
    obtain ⟨Y, hY⟩ := hdisc.connected.1
    obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY
    have key : ∀ r, Relation.ReflTransGen (TetAdj R {u}) q r →
        (∃ p ∈ vertices (boundary (frontier R A)),
          Relation.ReflTransGen (OppositeAdj R A' u) x (side p)) ∨
        r ∈ R ∧ ∀ y ∈ r, y ≠ u → IsOpposite R A' u y ∧
          Relation.ReflTransGen (OppositeAdj R A' u) x y := by
      intro r hr
      -- a tetrahedron with one vertex joined to `x` is mixed or joined to it wholly
      have grow : ∀ {r y}, r ∈ R → y ∈ r → y ≠ u → IsOpposite R A' u y →
          Relation.ReflTransGen (OppositeAdj R A' u) x y →
          (∃ p ∈ vertices (boundary (frontier R A)),
            Relation.ReflTransGen (OppositeAdj R A' u) x (side p)) ∨
          r ∈ R ∧ ∀ y ∈ r, y ≠ u → IsOpposite R A' u y ∧
            Relation.ReflTransGen (OppositeAdj R A' u) x y := fun {r y} hr hy hyu hoy hxy => by
        by_cases hm : IsMixed A (r.erase u)
        · obtain ⟨p, hp, hyp⟩ := stop hr hy hyu hoy hm
          exact .inl ⟨p, hp, hxy.trans hyp⟩
        refine .inr ⟨hr, fun z hz hzu => ?_⟩
        have hsame : z ∈ A ↔ y ∈ A := by
          constructor <;> intro hA₁ <;> by_contra hA₂ <;> refine hm ⟨?_, ?_⟩
          exacts [⟨z, mem_inter.2 ⟨mem_erase.2 ⟨hzu, hz⟩, hA₁⟩⟩,
            ⟨y, mem_sdiff.2 ⟨mem_erase.2 ⟨hyu, hy⟩, hA₂⟩⟩,
            ⟨y, mem_inter.2 ⟨mem_erase.2 ⟨hyu, hy⟩, hA₁⟩⟩,
            ⟨z, mem_sdiff.2 ⟨mem_erase.2 ⟨hzu, hz⟩, hA₂⟩⟩]
        have hoz : IsOpposite R A' u z := ⟨singleton_mem_linkSimplices.2 ⟨⟨r, hr, hz⟩, hzu⟩, by
          rw [hA.mem_iff hzu, hsame, ← hA.mem_iff hyu]
          exact hoy.2⟩
        exact ⟨hoz, hxy.trans (step hr hy hz hoy hoz)⟩
      induction hr with
      | refl => exact grow hq hxq hxu hx .refl
      | @tail r r' _ hrr ih =>
        rcases ih with h' | ⟨-, hall⟩
        · exact .inl h'
        obtain ⟨-, hr', t, ht, -, htr, htr'⟩ := hrr
        obtain ⟨w, hw, hwu⟩ := exists_mem_ne (s := t) (by omega) u
        exact grow hr' (htr' hw) hwu (hall w (htr hw) hwu).1 (hall w (htr hw) hwu).2
    rcases key q' (h.star_connected {u} (mem_singleton_self u) (by simp) q hq
      (singleton_subset_iff.2 (h.mem q hq)) q' hq' (singleton_subset_iff.2 (h.mem q' hq')))
      with h' | ⟨-, hall⟩
    · exact h'
    obtain ⟨c, hcq, hc⟩ := (isMixed_iff hq' (h.mem q' hq')).1 (mem_cells hYq').2.2
    have hcu := (singleton_mem_linkSimplices.1 hc.1).2
    have h1 := (hall c hcq hcu).1.2
    rw [hA.mem_iff hcu, hu'] at h1
    have := hc.2
    tauto
  obtain ⟨p, hp, hap⟩ := near a ha
  obtain ⟨p', hp', hbp⟩ := near b hb
  classical
  set C := (vertices (boundary (frontier R A))).filter
    fun z => Relation.ReflTransGen (OppositeAdj R A' u) (side p) (side z) with hC
  have hall : C = vertices (boundary (frontier R A)) := by
    refine hdisc.eq_vertices_boundary (filter_subset _ _) ?_ ⟨p, mem_filter.2 ⟨hp, .refl⟩⟩
    intro X hX z hz z' hz' hzC
    have hz'v : z' ∈ vertices (boundary (frontier R A)) := mem_vertices.2 ⟨X, hX, hz'⟩
    refine mem_filter.2 ⟨hz'v, (mem_filter.1 hzC).2.trans ?_⟩
    obtain ⟨t, ht, hm, hd, rfl⟩ := (mem_boundary_frontier h.card_eq).1 hX
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
    obtain ⟨hq, htq⟩ := mem_filter.1 hq
    have hmem : ∀ w ∈ grid A t, side w ∈ q := fun w hw => by
      simp only [grid, mem_product, mem_inter, mem_sdiff] at hw
      simp only [side]
      split_ifs
      exacts [htq hw.1.1, htq hw.2.1]
    exact step hq (hmem z hz) (hmem z' hz') (hside _ (mem_filter.1 hzC).1) (hside _ hz'v)
  exact hap.trans (((mem_filter.1 (hall.symm ▸ hp' : p' ∈ C)).2).trans (symm hbp))

end IsInteriorStar

end Canon.TriangleSurface
