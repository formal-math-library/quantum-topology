import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.FrontierDisc

/-!
# The link of an interior vertex cut by a set of vertices

The tetrahedra around an interior vertex are a three-manifold complex whose boundary triangles are
those avoiding the vertex. The mixed simplices of the link have alternating count zero, so the two
parts of the link on the two sides have Euler characteristics adding up to two. Tetrahedra at
joined vertices on the other side from the interior vertex share mixed triangles.

* `Canon.TriangleSurface.IsInteriorStar`: the tetrahedra around an interior vertex.
* `Canon.TriangleSurface.IsFlip`: two sets of vertices differing at one vertex.
* `Canon.TriangleSurface.IsInteriorStar.oppositeEuler_add`: the two characteristics.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α]

/-- The tetrahedra around an interior vertex of a three-manifold complex. -/
structure IsInteriorStar (R : Finset (Finset α)) (u : α) : Prop where
  nonempty : R.Nonempty
  card_eq : ∀ q ∈ R, q.card = 4
  mem : ∀ q ∈ R, u ∈ q
  degree_eq : ∀ t : Finset α, t.card = 3 → u ∈ t → (∃ q ∈ R, t ⊆ q) → degree R t = 2
  star_connected : ∀ c : Finset α, u ∈ c → c.card ≤ 2 → ∀ q ∈ R, c ⊆ q → ∀ q' ∈ R, c ⊆ q' →
    Relation.ReflTransGen (TetAdj R c) q q'
  starCount_eq : ∀ c ∈ simplices R, u ∈ c → c.card ≤ 2 → starCount R c = 1

/-- The simplices of the tetrahedra which avoid the vertex. -/
def linkSimplices (R : Finset (Finset α)) (u : α) : Finset (Finset α) :=
  (simplices R).filter (u ∉ ·)

/-- The link vertices on the other side of `A` from the vertex. -/
def IsOpposite (R : Finset (Finset α)) (A : Finset α) (u a : α) : Prop :=
  ({a} : Finset α) ∈ linkSimplices R u ∧ (a ∈ A ↔ u ∉ A)

/-- An edge of the link joins two vertices on the other side from the vertex. -/
def OppositeAdj (R : Finset (Finset α)) (A : Finset α) (u a b : α) : Prop :=
  IsOpposite R A u a ∧ IsOpposite R A u b ∧ ∃ q ∈ R, a ∈ q ∧ b ∈ q

/-- The Euler characteristic of the part of the link on the other side from the vertex. -/
def oppositeEuler (R : Finset (Finset α)) (A : Finset α) (u : α) : ℤ :=
  -alternatingCount ((linkSimplices R u).filter fun s => ∀ a ∈ s, (a ∈ A ↔ u ∉ A))

variable {R : Finset (Finset α)} {A A' : Finset α} {u a b : α} {q t s : Finset α}

/-- Two sets of vertices differ in the side of the vertex alone. -/
def IsFlip (A A' : Finset α) (u : α) : Prop :=
  ∀ w, w ∈ A' ↔ (w ∈ A ↔ w ≠ u)

/-- A change of side is symmetric. -/
theorem IsFlip.symm (h : IsFlip A A' u) : IsFlip A' A u := fun w => by
  have := h w
  tauto

omit [LinearOrder α] in
/-- The other vertices keep their sides. -/
theorem IsFlip.mem_iff (h : IsFlip A A' u) {w : α} (hw : w ≠ u) : w ∈ A' ↔ w ∈ A := by
  simpa [hw] using h w

omit [LinearOrder α] in
/-- The vertex changes its side. -/
theorem IsFlip.mem_self_iff (h : IsFlip A A' u) : u ∈ A' ↔ u ∉ A := by simpa using h u

/-- A set avoiding the vertex is cut in the same way. -/
theorem IsFlip.inter_eq (h : IsFlip A A' u) (hs : u ∉ s) : s ∩ A' = s ∩ A ∧ s \ A' = s \ A := by
  have key : ∀ w ∈ s, (w ∈ A' ↔ w ∈ A) := fun w hw => h.mem_iff fun he => hs (he ▸ hw)
  constructor <;> ext w <;> simp only [mem_inter, mem_sdiff] <;> grind

/-- A set avoiding the vertex is mixed for both or for neither. -/
theorem IsFlip.isMixed_iff (h : IsFlip A A' u) (hs : u ∉ s) : IsMixed A' s ↔ IsMixed A s := by
  rw [IsMixed, IsMixed, (h.inter_eq hs).1, (h.inter_eq hs).2]

/-- A link simplex. -/
theorem mem_linkSimplices :
    s ∈ linkSimplices R u ↔ s.Nonempty ∧ (∃ q ∈ R, s ⊆ q) ∧ u ∉ s := by
  simp [linkSimplices, mem_simplices, and_assoc]

/-- A link vertex. -/
theorem singleton_mem_linkSimplices :
    ({a} : Finset α) ∈ linkSimplices R u ↔ (∃ q ∈ R, a ∈ q) ∧ a ≠ u := by
  simp [mem_linkSimplices, eq_comm]

namespace IsInteriorStar

variable (h : IsInteriorStar R u)
include h

/-- A triangle at the vertex is in no single tetrahedron. -/
theorem degree_ne_one (ht : t.card = 3) (hut : u ∈ t) : degree R t ≠ 1 := fun hd => by
  obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (R.filter (t ⊆ ·)).card by rw [← degree, hd]; simp)
  have := h.degree_eq t ht hut ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩
  omega

/-- A triangle avoiding the vertex is in at most one tetrahedron. -/
theorem degree_le_one (ht : t.card = 3) (hut : u ∉ t) : degree R t ≤ 1 :=
  card_le_one.2 fun q hq q' hq' => by
    have key : ∀ q ∈ R.filter (t ⊆ ·), q = insert u t := fun q hq => by
      obtain ⟨hqR, htq⟩ := mem_filter.1 hq
      exact (eq_of_subset_of_card_le (insert_subset (h.mem q hqR) htq)
        (by rw [card_insert_of_notMem hut, ht, h.card_eq q hqR])).symm
    rw [key q hq, key q' hq']

/-- The star is a three-manifold complex. -/
theorem isThreeManifoldComplex : IsThreeManifoldComplex R := by
  have hins : ∀ {c q : Finset α}, q ∈ R → c ⊆ q → insert u c ⊆ q := fun hq hcq =>
    insert_subset (h.mem _ hq) hcq
  refine ⟨h.card_eq, fun t ht => ?_, fun c hc hc2 q hq hcq q' hq' hcq' => ?_,
    fun c hc hc2 hb => ?_, fun c hc hc2 hb => ?_⟩
  · by_cases hut : u ∈ t
    · by_cases hd : degree R t = 0
      · omega
      obtain ⟨q, hq⟩ := card_pos.1 (Nat.pos_of_ne_zero hd)
      exact (h.degree_eq t ht hut ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩).le
    · exact (h.degree_le_one ht hut).trans one_le_two
  · by_cases huc : u ∈ c
    · exact h.star_connected c huc hc2 q hq hcq q' hq' hcq'
    rcases eq_or_lt_of_le hc2 with h2 | h1
    · exact .single ⟨hq, hq', insert u c, by rw [card_insert_of_notMem huc, h2],
        subset_insert u c, hins hq hcq, hins hq' hcq'⟩
    · refine Relation.ReflTransGen.mono (fun r r' hr => ?_) _ _
        (h.star_connected (insert u c) (mem_insert_self u c)
          (by rw [card_insert_of_notMem huc]; omega) q hq (hins hq hcq) q' hq' (hins hq' hcq'))
      obtain ⟨hr, hr', t, ht, hct, h₁, h₂⟩ := hr
      exact ⟨hr, hr', t, ht, (subset_insert u c).trans hct, h₁, h₂⟩
  · obtain ⟨t, ht, hct, hd⟩ := hb
    by_cases huc : u ∈ c
    · exact absurd hd (h.degree_ne_one ht (hct huc))
    have hpair : ((simplices R).filter (c ⊆ ·)).filter (u ∈ ·) =
        (((simplices R).filter (c ⊆ ·)).filter fun s => ¬ u ∈ s).image (insert u) := by
      ext s
      simp only [mem_filter, mem_image, mem_simplices]
      constructor
      · rintro ⟨⟨⟨hne, q, hq, hsq⟩, hcs⟩, hus⟩
        have hcs' : c ⊆ s.erase u := fun x hx => mem_erase.2 ⟨fun he => huc (he ▸ hx), hcs hx⟩
        exact ⟨s.erase u, ⟨⟨⟨(mem_simplices.1 hc).1.mono hcs', q, hq,
          (erase_subset u s).trans hsq⟩, hcs'⟩, notMem_erase u s⟩, insert_erase hus⟩
      · rintro ⟨s, ⟨⟨⟨hne, q, hq, hsq⟩, hcs⟩, hus⟩, rfl⟩
        exact ⟨⟨⟨insert_nonempty u s, q, hq, hins hq hsq⟩, hcs.trans (subset_insert u s)⟩,
          mem_insert_self u s⟩
    rw [starCount, alternatingCount, ← sum_filter_add_sum_filter_not _ (u ∈ ·), hpair,
      sum_image, ← sum_add_distrib]
    · exact sum_eq_zero fun s hs => by
        rw [card_insert_of_notMem (mem_filter.1 hs).2, pow_succ]
        ring
    · intro s hs s' hs' he
      rw [← erase_insert (mem_filter.1 hs).2, ← erase_insert (mem_filter.1 hs').2]
      exact congrArg (·.erase u) he
  · by_cases huc : u ∈ c
    · exact h.starCount_eq c hc huc hc2
    obtain ⟨-, q, hq, hcq⟩ := mem_simplices.1 hc
    have hcard : (q.erase u).card = 3 := by rw [card_erase_of_mem (h.mem q hq), h.card_eq q hq]
    refine absurd ⟨q.erase u, hcard, fun x hx => mem_erase.2 ⟨fun he => huc (he ▸ hx), hcq hx⟩,
      le_antisymm (h.degree_le_one hcard (notMem_erase u q)) ?_⟩ hb
    exact card_pos.2 ⟨q, mem_filter.2 ⟨hq, erase_subset u q⟩⟩

/-- A triangle with a single tetrahedron avoids the vertex. -/
theorem notMem_of_degree_eq_one (ht : t.card = 3) (hd : degree R t = 1) : u ∉ t :=
  fun hut => h.degree_ne_one ht hut hd

/-- A link triangle has one tetrahedron. -/
theorem degree_erase (hq : q ∈ R) : (q.erase u).card = 3 ∧ degree R (q.erase u) = 1 := by
  have hcard : (q.erase u).card = 3 := by rw [card_erase_of_mem (h.mem q hq), h.card_eq q hq]
  exact ⟨hcard, le_antisymm (h.degree_le_one hcard (notMem_erase u q))
    (card_pos.2 ⟨q, mem_filter.2 ⟨hq, erase_subset u q⟩⟩)⟩

omit h in
/-- Around a common opposite vertex the tetrahedra are linked. -/
theorem linked_of_tetAdj (ha : IsOpposite R A u a) {q q' : Finset α}
    (hr : TetAdj R {u, a} q q') : Linked R A q q' := by
  obtain ⟨hq, hq', t, ht, hct, h₁, h₂⟩ := hr
  simp only [insert_subset_iff, singleton_subset_iff] at hct
  refine ⟨hq, hq', t, ht, ?_, h₁, h₂⟩
  by_cases huA : u ∈ A
  · exact ⟨⟨u, mem_inter.2 ⟨hct.1, huA⟩⟩, ⟨a, mem_sdiff.2 ⟨hct.2, fun h' => ha.2.1 h' huA⟩⟩⟩
  · exact ⟨⟨a, mem_inter.2 ⟨hct.2, ha.2.2 huA⟩⟩, ⟨u, mem_sdiff.2 ⟨hct.1, huA⟩⟩⟩

omit h in
/-- A tetrahedron at the vertex is mixed when it has a vertex on the other side. -/
theorem isMixed_iff (hq : q ∈ R) (hu : u ∈ q) :
    IsMixed A q ↔ ∃ a ∈ q, IsOpposite R A u a := by
  have key : ∀ a ∈ q, (a ∈ A ↔ u ∉ A) → IsOpposite R A u a := fun a ha hiff => by
    refine ⟨singleton_mem_linkSimplices.2 ⟨⟨q, hq, ha⟩, ?_⟩, hiff⟩
    rintro rfl
    tauto
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [mem_inter] at ha
    rw [mem_sdiff] at hb
    by_cases huA : u ∈ A
    · exact ⟨b, hb.1, key b hb.1 (iff_of_false hb.2 (not_not.2 huA))⟩
    · exact ⟨a, ha.1, key a ha.1 (iff_of_true ha.2 huA)⟩
  · rintro ⟨a, ha, -, hiff⟩
    by_cases huA : u ∈ A
    · exact ⟨⟨u, mem_inter.2 ⟨hu, huA⟩⟩, ⟨a, mem_sdiff.2 ⟨ha, fun h' => hiff.1 h' huA⟩⟩⟩
    · exact ⟨⟨a, mem_inter.2 ⟨ha, hiff.2 huA⟩⟩, ⟨u, mem_sdiff.2 ⟨hu, huA⟩⟩⟩

/-- Joined opposite vertices have linked tetrahedra. -/
theorem linked_of_opposite (hab : Relation.ReflTransGen (OppositeAdj R A u) a b)
    (ha : IsOpposite R A u a) (hq : q ∈ R) (haq : a ∈ q) {q' : Finset α} (hq' : q' ∈ R)
    (hbq' : b ∈ q') : Relation.ReflTransGen (Linked R A) q q' := by
  have around : ∀ {a}, IsOpposite R A u a → ∀ {q q'}, q ∈ R → a ∈ q → q' ∈ R → a ∈ q' →
      Relation.ReflTransGen (Linked R A) q q' := fun {a} ha {q q'} hq haq hq' haq' =>
    Relation.ReflTransGen.mono (fun _ _ hr => linked_of_tetAdj ha hr) _ _
      (h.star_connected {u, a} (mem_insert_self u {a}) card_le_two q hq
        (by simp [insert_subset_iff, h.mem q hq, haq]) q' hq'
        (by simp [insert_subset_iff, h.mem q' hq', haq']))
  induction hab generalizing q' with
  | refl => exact around ha hq haq hq' hbq'
  | @tail c d _ hcd ih =>
    obtain ⟨-, hd, r, hr, hcr, hdr⟩ := hcd
    exact (ih hr hcr).trans (around hd hr hdr hq' hbq')

/-- The alternating count of the simplices of the link is minus two. -/
theorem alternatingCount_linkSimplices : alternatingCount (linkSimplices R u) = -2 := by
  set L := linkSimplices R u with hL
  have h1 := h.starCount_eq {u} (mem_simplices.2 ⟨singleton_nonempty u, by
    obtain ⟨q, hq⟩ := h.nonempty
    exact ⟨q, hq, by simpa using h.mem q hq⟩⟩) (mem_singleton_self u) (by simp)
  have hset : (simplices R).filter ({u} ⊆ ·) = insert {u} (L.image (insert u)) := by
    ext s
    simp only [mem_filter, singleton_subset_iff, mem_insert, mem_image, mem_simplices, hL,
      mem_linkSimplices]
    constructor
    · rintro ⟨⟨-, q, hq, hsq⟩, hus⟩
      rcases (s.erase u).eq_empty_or_nonempty with he | he
      · exact .inl (by rw [← insert_erase hus, he]; rfl)
      · exact .inr ⟨s.erase u, ⟨he, ⟨q, hq, (erase_subset u s).trans hsq⟩, notMem_erase u s⟩,
          insert_erase hus⟩
    · rintro (rfl | ⟨s, ⟨-, ⟨q, hq, hsq⟩, -⟩, rfl⟩)
      · obtain ⟨q, hq⟩ := h.nonempty
        exact ⟨⟨singleton_nonempty u, q, hq, by simpa using h.mem q hq⟩, mem_singleton_self u⟩
      · exact ⟨⟨insert_nonempty u s, q, hq, insert_subset (h.mem q hq) hsq⟩, mem_insert_self u s⟩
  rw [starCount, alternatingCount, hset, sum_insert, sum_image] at h1
  · rw [sum_congr rfl (g := fun s => -(-1 : ℤ) ^ s.card) fun s hs => by
      rw [card_insert_of_notMem (mem_linkSimplices.1 hs).2.2, pow_succ]; ring,
      sum_neg_distrib, card_singleton, pow_one] at h1
    rw [alternatingCount]
    linarith
  · intro s hs s' hs' he
    rw [← erase_insert (mem_linkSimplices.1 (mem_coe.1 hs)).2.2,
      ← erase_insert (mem_linkSimplices.1 (mem_coe.1 hs')).2.2]
    exact congrArg (·.erase u) he
  · intro hm
    obtain ⟨s, hs, he⟩ := mem_image.1 hm
    obtain ⟨⟨a, ha⟩, -, hus⟩ := mem_linkSimplices.1 hs
    have : a ∈ ({u} : Finset α) := he ▸ mem_insert_of_mem ha
    exact hus (mem_singleton.1 this ▸ ha)

/-- Mixed edges and mixed triangles of the link are equally many. -/
theorem alternatingCount_mixed_linkSimplices :
    alternatingCount ((linkSimplices R u).filter (IsMixed A ·)) = 0 := by
  set L := linkSimplices R u with hL
  have hcard : ∀ s ∈ L.filter (IsMixed A ·), s.card = 2 ∨ s.card = 3 := fun s hs => by
    obtain ⟨hs, hm⟩ := mem_filter.1 hs
    obtain ⟨-, ⟨q, hq, hsq⟩, hus⟩ := mem_linkSimplices.1 hs
    have := card_le_card (insert_subset (h.mem q hq) hsq)
    rw [card_insert_of_notMem hus, h.card_eq q hq] at this
    have := card_inter_add_card_sdiff s A
    have := hm.1.card_pos
    have := hm.2.card_pos
    omega
  set M := L.filter (IsMixed A ·)
  set e2 := M.filter (·.card = 2)
  set e3 := M.filter (·.card = 3)
  have hedge : ∀ e ∈ e2, (bipartiteAbove (· ⊆ ·) e3 e).card = 2 := fun e he => by
    obtain ⟨he, hec⟩ := mem_filter.1 he
    obtain ⟨he, hm⟩ := mem_filter.1 he
    obtain ⟨-, ⟨q, hq, heq⟩, hue⟩ := mem_linkSimplices.1 he
    have hd := h.degree_eq (insert u e) (by rw [card_insert_of_notMem hue, hec])
      (mem_insert_self u e) ⟨q, hq, insert_subset (h.mem q hq) heq⟩
    rw [← hd, degree]
    refine card_bij (fun s _ => insert u s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs, hes⟩ := (mem_bipartiteAbove _).1 hs
      obtain ⟨hs, hsc⟩ := mem_filter.1 hs
      obtain ⟨-, ⟨r, hr, hsr⟩, hus⟩ := mem_linkSimplices.1 (mem_filter.1 hs).1
      refine mem_filter.2 ⟨?_, insert_subset_insert u hes⟩
      rwa [eq_of_subset_of_card_le (insert_subset (h.mem r hr) hsr)
        (by rw [card_insert_of_notMem hus, hsc, h.card_eq r hr])]
    · intro s hs s' hs' he'
      have hu' : ∀ x ∈ bipartiteAbove (· ⊆ ·) e3 e, u ∉ x := fun x hx =>
        (mem_linkSimplices.1 (mem_filter.1 (mem_filter.1 ((mem_bipartiteAbove _).1 hx).1).1).1).2.2
      rw [← erase_insert (hu' s hs), ← erase_insert (hu' s' hs'), he']
    · intro r hr
      obtain ⟨hr, her⟩ := mem_filter.1 hr
      have her' : e ⊆ r.erase u := fun x hx =>
        mem_erase.2 ⟨fun he' => hue (he' ▸ hx), her (mem_insert_of_mem hx)⟩
      refine ⟨r.erase u, (mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨mem_filter.2
        ⟨mem_linkSimplices.2 ⟨?_, ⟨r, hr, erase_subset u r⟩, notMem_erase u r⟩,
          hm.1.mono (inter_subset_inter her' subset_rfl),
            hm.2.mono (sdiff_subset_sdiff her' subset_rfl)⟩, (h.degree_erase hr).1⟩, her'⟩,
        insert_erase (h.mem r hr)⟩
      exact card_pos.1 (by rw [(h.degree_erase hr).1]; norm_num)
  have htri : ∀ t ∈ e3, (bipartiteBelow (· ⊆ ·) e2 t).card = 2 := fun t ht => by
    obtain ⟨ht, htc⟩ := mem_filter.1 ht
    obtain ⟨ht, hm⟩ := mem_filter.1 ht
    obtain ⟨-, ⟨q, hq, htq⟩, hut⟩ := mem_linkSimplices.1 ht
    have h2 : ((t ∩ A) ×ˢ (t \ A)).card = 2 := by
      have := card_inter_add_card_sdiff t A
      have := hm.1.card_pos
      have := hm.2.card_pos
      rw [card_product]
      rcases (show (t ∩ A).card = 1 ∨ (t ∩ A).card = 2 by omega) with h' | h' <;> rw [h'] <;> omega
    rw [← h2]
    symm
    refine card_bij (fun p _ => ({p.1, p.2} : Finset α)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, mem_inter, mem_sdiff] at hp
      have hsub : ({p.1, p.2} : Finset α) ⊆ t := by simp [insert_subset_iff, hp.1.1, hp.2.1]
      refine (mem_bipartiteBelow _).2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_linkSimplices.2
        ⟨insert_nonempty _ _, ⟨q, hq, hsub.trans htq⟩, fun hu' => hut (hsub hu')⟩,
        ⟨p.1, by simp [hp.1.2]⟩, ⟨p.2, by simp [hp.2.2]⟩⟩,
        card_pair fun he => hp.2.2 (he ▸ hp.1.2)⟩, hsub⟩
    · intro p hp p' hp' he
      simp only [mem_product, mem_inter, mem_sdiff] at hp hp'
      have h1 : p.1 ∈ ({p'.1, p'.2} : Finset α) := he ▸ by simp
      have h3 : p.2 ∈ ({p'.1, p'.2} : Finset α) := he ▸ by simp
      simp only [mem_insert, mem_singleton] at h1 h3
      exact Prod.ext (by grind) (by grind)
    · intro e he
      obtain ⟨he, het⟩ := (mem_bipartiteBelow _).1 he
      obtain ⟨he, hec⟩ := mem_filter.1 he
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (mem_filter.1 he).2
      rw [mem_inter] at hx
      rw [mem_sdiff] at hy
      exact ⟨(x, y), by simp [het hx.1, hx.2, het hy.1, hy.2],
        eq_of_subset_of_card_le (by simp [insert_subset_iff, hx.1, hy.1])
          (by rw [hec, card_pair fun he' : x = y => hy.2 (he' ▸ hx.2)])⟩
  have h23 : 2 * e2.card = 2 * e3.card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (· ⊆ ·) (s := e2) (t := e3)
    rw [sum_congr rfl hedge, sum_congr rfl htri] at this
    simp only [sum_const, smul_eq_mul] at this
    omega
  rw [alternatingCount, ← sum_filter_add_sum_filter_not M (·.card = 2),
    show M.filter (fun s => ¬ s.card = 2) = e3 from filter_congr fun s hs => by
      rcases hcard s hs with h' | h' <;> omega]
  rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => by rw [(mem_filter.1 hs).2]; norm_num,
    sum_congr (s₁ := e3) rfl (g := fun _ => (-1 : ℤ)) fun s hs => by
      rw [(mem_filter.1 hs).2]; norm_num]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have : e2.card = e3.card := by omega
  change (e2.card : ℤ) + -(e3.card : ℤ) = 0
  omega

omit h in
/-- A link simplex is on the other side for one of two flipped sets, or mixed. -/
theorem alternatingCount_linkSimplices_eq (hA : IsFlip A A' u) :
    alternatingCount (linkSimplices R u) =
      alternatingCount ((linkSimplices R u).filter fun s => ∀ a ∈ s, (a ∈ A ↔ u ∉ A)) +
        alternatingCount ((linkSimplices R u).filter fun s => ∀ a ∈ s, (a ∈ A' ↔ u ∉ A')) +
          alternatingCount ((linkSimplices R u).filter (IsMixed A ·)) := by
  simp only [alternatingCount, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨⟨a, ha⟩, -, hus⟩ := mem_linkSimplices.1 hs
  have hne : ∀ x ∈ s, (x ∈ A' ↔ x ∈ A) := fun x hx => hA.mem_iff fun he => hus (he ▸ hx)
  have hu' := hA.mem_self_iff
  by_cases hm : IsMixed A s
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := id hm
    rw [mem_inter] at hx
    rw [mem_sdiff] at hy
    have h1 : ¬ ∀ w ∈ s, (w ∈ A ↔ u ∉ A) := fun h' => by
      have := h' x hx.1; have := h' y hy.1; tauto
    have h2 : ¬ ∀ w ∈ s, (w ∈ A' ↔ u ∉ A') := fun h' => by
      have := h' x hx.1; have := h' y hy.1; have := hne x hx.1; have := hne y hy.1; tauto
    rw [if_neg h1, if_neg h2, if_pos hm, zero_add, zero_add]
  · have hsame : ∀ w ∈ s, (w ∈ A ↔ a ∈ A) := fun w hw =>
      ⟨fun hwA => by_contra fun haA => hm ⟨⟨w, mem_inter.2 ⟨hw, hwA⟩⟩, ⟨a, mem_sdiff.2 ⟨ha, haA⟩⟩⟩,
        fun haA => by_contra fun hwA => hm ⟨⟨a, mem_inter.2 ⟨ha, haA⟩⟩, ⟨w, mem_sdiff.2 ⟨hw, hwA⟩⟩⟩⟩
    by_cases h1 : a ∈ A ↔ u ∉ A
    · have h1' : ∀ w ∈ s, (w ∈ A ↔ u ∉ A) := fun w hw => (hsame w hw).trans h1
      have h2 : ¬ ∀ w ∈ s, (w ∈ A' ↔ u ∉ A') := fun h' => by
        have := h' a ha; have := hne a ha; tauto
      rw [if_pos h1', if_neg h2, if_neg hm, add_zero, add_zero]
    · have h1' : ¬ ∀ w ∈ s, (w ∈ A ↔ u ∉ A) := fun h' => h1 (h' a ha)
      have h2 : ∀ w ∈ s, (w ∈ A' ↔ u ∉ A') := fun w hw => by
        have := hne w hw; have := hsame w hw; tauto
      rw [if_neg h1', if_pos h2, if_neg hm, zero_add, add_zero]

/-- The two parts of the link have characteristics adding up to two. -/
theorem oppositeEuler_add (hA : IsFlip A A' u) :
    oppositeEuler R A u + oppositeEuler R A' u = 2 := by
  have key := alternatingCount_linkSimplices_eq (R := R) hA
  rw [h.alternatingCount_linkSimplices, h.alternatingCount_mixed_linkSimplices] at key
  simp only [oppositeEuler]
  linarith

end IsInteriorStar

end Canon.TriangleSurface
