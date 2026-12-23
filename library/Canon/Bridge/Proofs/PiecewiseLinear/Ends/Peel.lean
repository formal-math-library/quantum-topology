/-
Subcomplexes of a disc of triangles which can be peeled.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.FrontierDisc
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds

/-!
# Peeling a subcomplex of a disc

A connected proper subcomplex of a disc of triangles has Euler characteristic at most one, and at
most zero when it contains the rim.  So when the vertices of the disc are cut in two connected
sides, the side away from a rim vertex has characteristic one and meets the rim in nothing or in
an arc.  Such a subcomplex is reduced to a vertex by removing free pairs: first an inner edge with
its triangle, then an end of the tree with its edge, an end on the rim only along the rim.

## Main definitions and results

* `Canon.TriangleSurface.IsPeelable`: connected proper subcomplexes of characteristic one whose
  part on the rim is empty or an arc.
* `Canon.TriangleSurface.IsPeelable.exists_move`: the free pair.
* `Canon.TriangleSurface.neg_one_le_alternatingCount`: the bound for connected proper subcomplexes.
* `Canon.TriangleSurface.isPeelable_side`: a side of a cut.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {D C : Finset (Finset α)}

/-- A subcomplex of the simplices which misses a triangle. -/
structure IsProperSubcomplex (D C : Finset (Finset α)) : Prop where
  subset : C ⊆ simplices D
  downClosed : ∀ s ∈ C, ∀ t ⊆ s, t.Nonempty → t ∈ C
  exists_notMem : ∃ t ∈ D, t ∉ C

/-- Any two vertices are joined by edges. -/
def IsEdgeConnected (C : Finset (Finset α)) : Prop :=
  ∀ a b, ({a} : Finset α) ∈ C → ({b} : Finset α) ∈ C →
    Relation.ReflTransGen (EdgeLinked (C.filter (·.card = 2))) a b

open Classical in
/-- A connected proper subcomplex of characteristic one meeting the rim in nothing or in an
arc. -/
structure IsPeelable (D C : Finset (Finset α)) : Prop extends IsProperSubcomplex D C where
  connected : IsEdgeConnected C
  count_eq : alternatingCount C = -1
  rim : (∀ a ∈ vertices (boundary D), ({a} : Finset α) ∉ C) ∨
    ((vertices (boundary D)).filter fun a => ({a} : Finset α) ∈ C).card =
      ((boundary D).filter (· ∈ C)).card + 1

/-- The vertices of a family of sets which are members. -/
def singles (C : Finset (Finset α)) : Finset α := (vertices C).filter fun a => ({a} : Finset α) ∈ C

/-- Membership among the vertices which are members. -/
theorem mem_singles {a : α} : a ∈ singles C ↔ ({a} : Finset α) ∈ C := by
  simp only [singles, mem_filter, mem_vertices, and_iff_right_iff_imp]
  exact fun h => ⟨{a}, h, mem_singleton_self a⟩

namespace IsProperSubcomplex

variable (hT : IsDisc D) (h : IsProperSubcomplex D C)
include h

include hT in
/-- The members have at most three elements. -/
theorem card_le {s : Finset α} (hs : s ∈ C) : s.card ≤ 3 := by
  obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 (h.subset hs)
  exact hT.card_eq t ht ▸ card_le_card hst

include hT in
/-- A member with three elements is a triangle of the disc. -/
theorem mem_of_card_eq {s : Finset α} (hs : s ∈ C) (h3 : s.card = 3) : s ∈ D := by
  obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 (h.subset hs)
  rwa [eq_of_subset_of_card_le hst (by rw [h3, hT.card_eq t ht])]

/-- An end of a member edge is a member. -/
theorem singleton_mem {e : Finset α} (he : e ∈ C) {a : α} (ha : a ∈ e) : ({a} : Finset α) ∈ C :=
  h.downClosed e he {a} (singleton_subset_iff.2 ha) (singleton_nonempty a)

include hT in
/-- With a triangle there is an inner edge with a single member above it. -/
theorem exists_free_edge (h3 : ∃ t ∈ C, t.card = 3) :
    ∃ e ∈ C, e.card = 2 ∧ e ∉ boundary D ∧
      ∃ σ ∈ C, σ.card = 3 ∧ e ⊆ σ ∧ ∀ t ∈ C, e ⊆ t → t = e ∨ t = σ := by
  obtain ⟨t₀, ht₀, ht₀3⟩ := h3
  obtain ⟨s₀, hs₀, hs₀C⟩ := h.exists_notMem
  have key : ∀ t, Relation.ReflTransGen (Adj D fun _ => True) t₀ t →
      t ∈ C ∨ ∃ a b, a ∈ C ∧ b ∉ C ∧ Adj D (fun _ => True) a b := by
    intro t ht
    induction ht with
    | refl => exact .inl ht₀
    | @tail a b _ hab ih =>
      rcases ih with ha | h'
      · by_cases hb : b ∈ C
        · exact .inl hb
        · exact .inr ⟨a, b, ha, hb, hab⟩
      · exact .inr h'
  rcases key s₀ (hT.connected.2 t₀ (h.mem_of_card_eq hT ht₀ ht₀3) s₀ hs₀) with h' | h'
  · exact absurd h' hs₀C
  obtain ⟨a, b, ha, hb, haD, hbD, e, he, -, hea, heb⟩ := h'
  have he2 := (mem_edges.1 he).1
  have hab : a ≠ b := fun h' => hb (h' ▸ ha)
  have hsub : ({a, b} : Finset (Finset α)) ⊆ D.filter (e ⊆ ·) := by
    simp [insert_subset_iff, haD, hbD, hea, heb]
  have heq := eq_of_subset_of_card_le hsub ((hT.degree_le e he).trans (card_pair hab).ge)
  refine ⟨e, h.downClosed a ha e hea (card_pos.1 (by omega)), he2, fun hbd => ?_, a, ha,
    hT.card_eq a haD, hea, fun t ht het => ?_⟩
  · have h1 := (mem_boundary.1 hbd).2
    rw [degree, ← heq, card_pair hab] at h1
    omega
  · by_cases hte : t.card = 2
    · exact .inl (eq_of_subset_of_card_le het (by omega)).symm
    · have := card_le_card het
      have := h.card_le hT ht
      have ht' : t ∈ D.filter (e ⊆ ·) := mem_filter.2 ⟨h.mem_of_card_eq hT ht (by omega), het⟩
      rw [← heq, mem_insert, mem_singleton] at ht'
      exact .inr (ht'.resolve_right fun h' => hb (h' ▸ ht))

/-- Taking away a free pair leaves a proper subcomplex. -/
theorem erase_pair {e σ : Finset α} (hfree : ∀ t ∈ C, e ⊆ t → t = e ∨ t = σ) (heσ : e ⊆ σ) :
    IsProperSubcomplex D (C \ {e, σ}) := by
  refine ⟨sdiff_subset.trans h.subset, fun s hs t hts ht => ?_, ?_⟩
  · obtain ⟨hsC, hs'⟩ := mem_sdiff.1 hs
    refine mem_sdiff.2 ⟨h.downClosed s hsC t hts ht, fun ht' => hs' ?_⟩
    have hes : e ⊆ s := by
      rcases mem_insert.1 ht' with rfl | ht'
      · exact hts
      · exact heσ.trans ((mem_singleton.1 ht') ▸ hts)
    rw [mem_insert, mem_singleton]
    exact hfree s hsC hes
  · obtain ⟨t, ht, htC⟩ := h.exists_notMem
    exact ⟨t, ht, fun ht' => htC (mem_sdiff.1 ht').1⟩

omit h in
/-- The alternating count without a pair of consecutive sizes. -/
theorem alternatingCount_sdiff_pair {e σ : Finset α} (he : e ∈ C) (hσ : σ ∈ C)
    (hcard : σ.card = e.card + 1) : alternatingCount (C \ {e, σ}) = alternatingCount C := by
  have hne : e ≠ σ := fun h' => by
    subst h'
    omega
  have hsub : ({e, σ} : Finset (Finset α)) ⊆ C := by simp [insert_subset_iff, he, hσ]
  have := sum_sdiff (f := fun s : Finset α => (-1 : ℤ) ^ s.card) hsub
  rw [sum_pair hne, hcard, pow_succ] at this
  simp only [alternatingCount]
  linarith

/-- Taking away a free inner edge keeps the vertices joined. -/
theorem isEdgeConnected_erase {e σ : Finset α} (hconn : IsEdgeConnected C) (he : e.card = 2)
    (hσ : σ ∈ C) (hσ3 : σ.card = 3) (heσ : e ⊆ σ) : IsEdgeConnected (C \ {e, σ}) := by
  intro a b ha hb
  have hmem : ∀ {x : α}, ({x} : Finset α) ∈ C \ {e, σ} ↔ ({x} : Finset α) ∈ C := fun {x} => by
    simp only [mem_sdiff, mem_insert, mem_singleton, and_iff_left_iff_imp]
    rintro - (h' | h') <;> [rw [← h'] at he; rw [← h'] at hσ3] <;> simp at *
  -- the two other sides of the triangle replace the edge
  obtain ⟨z, hz⟩ := card_eq_one.1
    (show (σ \ e).card = 1 by rw [card_sdiff_of_subset heσ, hσ3, he])
  have hzσ : z ∈ σ ∧ z ∉ e := mem_sdiff.1 (hz ▸ mem_singleton_self z)
  have hside : ∀ x ∈ e,
      EdgeLinked ((C \ {e, σ}).filter (·.card = 2)) x z := fun x hx => by
    have hxz : x ≠ z := fun h' => hzσ.2 (h' ▸ hx)
    refine ⟨{x, z}, mem_filter.2 ⟨mem_sdiff.2 ⟨h.downClosed σ hσ _
      (by simp [insert_subset_iff, heσ hx, hzσ.1]) (insert_nonempty _ _), ?_⟩, card_pair hxz⟩,
      by simp, by simp⟩
    simp only [mem_insert, mem_singleton]
    rintro (h' | h')
    · exact hzσ.2 (h' ▸ by simp)
    · rw [← h', card_pair hxz] at hσ3
      omega
  have step : ∀ x y, EdgeLinked (C.filter (·.card = 2)) x y →
      Relation.ReflTransGen (EdgeLinked ((C \ {e, σ}).filter (·.card = 2))) x y := by
    rintro x y ⟨d, hd, hxd, hyd⟩
    obtain ⟨hdC, hd2⟩ := mem_filter.1 hd
    by_cases hde : d = e
    · subst hde
      exact (Relation.ReflTransGen.single (hside x hxd)).trans
        (reflTransGen_edgeLinked_symm (.single (hside y hyd)))
    · refine .single ⟨d, mem_filter.2 ⟨mem_sdiff.2 ⟨hdC, ?_⟩, hd2⟩, hxd, hyd⟩
      simp only [mem_insert, mem_singleton]
      rintro (h' | h')
      · exact hde h'
      · rw [h', hσ3] at hd2
        omega
  have := hconn a b (hmem.1 ha) (hmem.1 hb)
  clear ha hb
  induction this with
  | refl => exact .refl
  | tail _ h' ih => exact ih.trans (step _ _ h')

include hT in
/-- Without triangles the alternating count is edges less vertices. -/
theorem alternatingCount_eq (h3 : ∀ t ∈ C, t.card ≠ 3) :
    alternatingCount C = ((C.filter (·.card = 2)).card : ℤ) - (singles C).card := by
  have h1 : C.filter (fun s => ¬ s.card = 2) = (singles C).image ({·} : α → Finset α) := by
    ext s
    simp only [mem_filter, mem_image, mem_singles]
    refine ⟨fun ⟨hs, hs2⟩ => ?_, fun ⟨a, ha, he⟩ => he ▸ ⟨ha, by simp⟩⟩
    have := (mem_simplices.1 (h.subset hs)).1.card_pos
    have := h.card_le hT hs
    have := h3 s hs
    obtain ⟨a, rfl⟩ := card_eq_one.1 (show s.card = 1 by omega)
    exact ⟨a, hs, rfl⟩
  rw [alternatingCount, ← sum_filter_add_sum_filter_not C (·.card = 2),
    sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => by rw [(mem_filter.1 hs).2, neg_one_sq], h1,
    sum_image fun a _ b _ he => singleton_injective he]
  simp [sub_eq_add_neg]

/-- The ends of the edges are the vertices. -/
theorem sum_card_filter :
    ∑ a ∈ singles C, ((C.filter (·.card = 2)).filter (a ∈ ·)).card =
      2 * (C.filter (·.card = 2)).card := by
  simp only [card_filter _ (C.filter _)]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨he, he2⟩ := mem_filter.1 he
  rw [sum_boole, ← he2, Nat.cast_id]
  congr 1
  ext a
  simp only [mem_filter, mem_singles, and_iff_right_iff_imp]
  exact fun ha => h.singleton_mem he ha

end IsProperSubcomplex

/-- A step between different vertices is an edge. -/
theorem exists_edge_of_edgeLinked {Z : Finset (Finset α)} (h2 : ∀ e ∈ Z, e.card = 2) {a b : α}
    (h : EdgeLinked Z a b) (hne : a ≠ b) : ({a, b} : Finset α) ∈ Z := by
  obtain ⟨e, he, ha, hb⟩ := h
  rwa [eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb] : ({a, b} : Finset α) ⊆ e)
    (by rw [h2 e he, card_pair hne])]

omit [DecidableEq α] in
/-- A chain which leaves a set crosses out of it by an edge. -/
theorem exists_leaving_edge {Z : Finset (Finset α)} {p : α → Prop} {a b : α}
    (hab : Relation.ReflTransGen (EdgeLinked Z) a b) (ha : p a) (hb : ¬ p b) :
    ∃ e ∈ Z, ∃ x ∈ e, ∃ y ∈ e, p x ∧ ¬ p y := by
  induction hab with
  | refl => exact absurd ha hb
  | @tail x y _ hxy ih =>
    by_cases hx : p x
    · obtain ⟨e, he, hxe, hye⟩ := hxy
      exact ⟨e, he, x, hxe, y, hye, hx, hb⟩
    · exact ih hx

/-- Taking away an end with its edge keeps the vertices joined. -/
theorem isEdgeConnected_erase_end (hconn : IsEdgeConnected C)
    {τ : α} {σ : Finset α} (hσ2 : σ.card = 2) (hτ : τ ∈ σ)
    (hfree : ∀ t ∈ C, ({τ} : Finset α) ⊆ t → t = {τ} ∨ t = σ) :
    IsEdgeConnected (C \ {{τ}, σ}) := by
  obtain ⟨z, hz⟩ := card_eq_one.1
    (show (σ.erase τ).card = 1 by rw [card_erase_of_mem hτ, hσ2])
  have hzσ : z ≠ τ ∧ z ∈ σ := mem_erase.1 (hz ▸ mem_singleton_self z)
  have hσeq : σ = {τ, z} := by rw [← insert_erase hτ, hz]
  intro a b ha hb
  have hnτ : ∀ {x : α}, ({x} : Finset α) ∈ C \ {{τ}, σ} → x ≠ τ := fun {x} hx h' => by
    subst h'
    simp at hx
  have hedge : ∀ {x y : α}, x ≠ τ → y ≠ τ → EdgeLinked (C.filter (·.card = 2)) x y →
      Relation.ReflTransGen (EdgeLinked ((C \ {{τ}, σ}).filter (·.card = 2))) x y := by
    rintro x y hx hy ⟨d, hd, hxd, hyd⟩
    rcases eq_or_ne x y with rfl | hxy
    · exact .refl
    refine .single ⟨d, mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_filter.1 hd).1, fun h' => ?_⟩,
      (mem_filter.1 hd).2⟩, hxd, hyd⟩
    rcases mem_insert.1 h' with h' | h'
    · rw [h', mem_singleton] at hxd
      exact hx hxd
    · rw [mem_singleton.1 h', hσeq, mem_insert, mem_singleton] at hxd hyd
      exact hxy ((hxd.resolve_left hx).trans (hyd.resolve_left hy).symm)
  have key : ∀ y, Relation.ReflTransGen (EdgeLinked (C.filter (·.card = 2))) a y →
      (y ≠ τ → Relation.ReflTransGen (EdgeLinked ((C \ {{τ}, σ}).filter (·.card = 2))) a y) ∧
      (y = τ → Relation.ReflTransGen (EdgeLinked ((C \ {{τ}, σ}).filter (·.card = 2))) a z) := by
    intro y hy
    induction hy with
    | refl => exact ⟨fun _ => .refl, fun h' => absurd h' (hnτ ha)⟩
    | @tail x y _ hxy ih =>
      have hnb : ∀ {p q : α}, p = τ → q ≠ τ → EdgeLinked (C.filter (·.card = 2)) p q → q = z := by
        rintro p q rfl hq ⟨d, hd, hpd, hqd⟩
        obtain ⟨hdC, hd2⟩ := mem_filter.1 hd
        rcases hfree d hdC (singleton_subset_iff.2 hpd) with h' | h'
        · rw [h'] at hd2
          simp at hd2
        · rw [h', hσeq, mem_insert, mem_singleton] at hqd
          exact hqd.resolve_left hq
      by_cases hx : x = τ
      · refine ⟨fun hy => ?_, fun _ => ih.2 hx⟩
        rw [hnb hx hy hxy]
        exact ih.2 hx
      · refine ⟨fun hy => (ih.1 hx).trans (hedge hx hy hxy), fun hy => ?_⟩
        obtain ⟨d, hd, h1, h2⟩ := hxy
        rw [← hnb hy hx ⟨d, hd, h2, h1⟩]
        exact ih.1 hx
  exact (key b (hconn a b (mem_sdiff.1 ha).1 (mem_sdiff.1 hb).1)).1 (hnτ hb)

open Classical in
/-- A peelable subcomplex is a single vertex or has a free pair whose removal leaves one. -/
theorem IsPeelable.exists_move (hT : IsDisc D) (h : IsPeelable D C) :
    (∃ τ, C = {{τ}}) ∨
      ∃ τ σ, τ ∈ C ∧ σ ∈ C ∧ τ ⊆ σ ∧ (∀ t ∈ C, τ ⊆ t → t = τ ∨ t = σ) ∧
        ((τ.card = 2 ∧ σ.card = 3 ∧ τ ∉ boundary D) ∨
          (τ.card = 1 ∧ σ.card = 2 ∧ (∀ a ∈ τ, a ∈ vertices (boundary D) → σ ∈ boundary D) ∧
            ∀ t ∈ C, t.card ≠ 3)) ∧
        IsPeelable D (C \ {τ, σ}) := by
  have hp := h.toIsProperSubcomplex
  by_cases h3 : ∃ t ∈ C, t.card = 3
  · obtain ⟨e, heC, he2, heb, σ, hσ, hσ3, heσ, hfree⟩ := hp.exists_free_edge hT h3
    refine .inr ⟨e, σ, heC, hσ, heσ, hfree, .inl ⟨he2, hσ3, heb⟩, ⟨hp.erase_pair hfree heσ,
      hp.isEdgeConnected_erase h.connected he2 hσ hσ3 heσ, ?_, ?_⟩⟩
    · rw [IsProperSubcomplex.alternatingCount_sdiff_pair heC hσ (by omega), h.count_eq]
    · have hs : ∀ a : α, ({a} : Finset α) ∈ C \ {e, σ} ↔ ({a} : Finset α) ∈ C := fun a => by
        simp only [mem_sdiff, mem_insert, mem_singleton, and_iff_left_iff_imp]
        rintro - (h' | h') <;> [rw [← h'] at he2; rw [← h'] at hσ3] <;> simp at *
      have hb : ∀ x ∈ boundary D, (x ∈ C \ {e, σ} ↔ x ∈ C) := fun x hx => by
        simp only [mem_sdiff, mem_insert, mem_singleton, and_iff_left_iff_imp]
        rintro - (rfl | rfl)
        · exact heb hx
        · have := (mem_edges.1 (boundary_subset_edges hx)).1
          omega
      rw [filter_congr (fun a _ => hs a), filter_congr hb]
      exact h.rim.imp (fun h' a ha ha' => h' a ha ((hs a).1 ha')) id
  push Not at h3
  have hA := hp.alternatingCount_eq hT h3
  rw [h.count_eq] at hA
  set Z := C.filter (·.card = 2) with hZ
  have hdeg := hp.sum_card_filter
  rw [← hZ] at hdeg
  -- every vertex is on an edge, unless there is only one
  by_cases hone : (singles C).card ≤ 1
  · have h1 : (singles C).card = 1 := by omega
    obtain ⟨τ, hτ⟩ := card_eq_one.1 h1
    refine .inl ⟨τ, subset_antisymm (fun s hs => ?_)
      (singleton_subset_iff.2 (mem_singles.1 (hτ ▸ mem_singleton_self τ)))⟩
    obtain ⟨a, ha⟩ := (mem_simplices.1 (hp.subset hs)).1
    refine mem_singleton.2 (eq_singleton_iff_unique_mem.2 ?_)
    have key : ∀ b ∈ s, b = τ := fun b hb =>
      mem_singleton.1 (hτ ▸ mem_singles.2 (hp.singleton_mem hs hb))
    exact ⟨key a ha ▸ ha, key⟩
  have hZ2 : ∀ e ∈ Z, e.card = 2 := fun e he => (mem_filter.1 he).2
  have hpos : ∀ a ∈ singles C, 1 ≤ (Z.filter (a ∈ ·)).card := fun a ha => by
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < (singles C).card) a
    obtain ⟨e, he, x, hx, -, -, hxa, -⟩ := exists_leaving_edge (p := (· = a))
      (h.connected a b (mem_singles.1 ha) (mem_singles.1 hb)) rfl hba
    exact card_pos.2 ⟨e, mem_filter.2 ⟨he, (show x = a from hxa) ▸ hx⟩⟩
  set J := (vertices (boundary D)).filter fun a => ({a} : Finset α) ∈ C with hJ
  set F := (boundary D).filter (· ∈ C) with hF
  have hFZ : F ⊆ Z := fun e he => mem_filter.2
    ⟨(mem_filter.1 he).2, (mem_edges.1 (boundary_subset_edges (mem_filter.1 he).1)).1⟩
  have hFends : ∀ e ∈ F, ∀ a ∈ e, a ∈ J := fun e he a ha => mem_filter.2
    ⟨mem_vertices.2 ⟨e, (mem_filter.1 he).1, ha⟩, hp.singleton_mem (mem_filter.1 he).2 ha⟩
  -- an end, off the rim if possible
  obtain ⟨τ, hτ, hτ1, hτrim⟩ : ∃ τ ∈ singles C, (Z.filter (τ ∈ ·)).card = 1 ∧
      (τ ∈ vertices (boundary D) → Z = F) := by
    by_cases hoff : ∃ a ∈ singles C, a ∉ vertices (boundary D)
    · by_contra! hno
      have h2 : ∀ a ∈ singles C, a ∉ J → 2 ≤ (Z.filter (a ∈ ·)).card := fun a ha haJ => by
        have := hpos a ha
        by_contra! h'
        exact haJ (mem_filter.2 ⟨(hno a ha (by omega)).1, mem_singles.1 ha⟩)
      have hsplit := sum_filter_add_sum_filter_not (singles C) (· ∈ J)
        fun a => (Z.filter (a ∈ ·)).card
      have hJs : (singles C).filter (· ∈ J) = J := by
        ext a
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun ha => mem_singles.2 (mem_filter.1 ha).2
      have hcardsplit := card_filter_add_card_filter_not (s := singles C) (· ∈ J)
      rw [hJs, hdeg] at hsplit
      rw [hJs] at hcardsplit
      have hrest := card_nsmul_le_sum ((singles C).filter (¬ · ∈ J))
        (fun a => (Z.filter (a ∈ ·)).card) 2 fun a ha =>
          h2 a (mem_filter.1 ha).1 (mem_filter.1 ha).2
      rw [smul_eq_mul] at hrest
      rcases J.eq_empty_or_nonempty with hJ0 | ⟨a₀, ha₀⟩
      · have h0 : ∑ a ∈ J, (Z.filter (a ∈ ·)).card = 0 := by rw [hJ0, sum_empty]
        have := card_eq_zero.2 hJ0
        omega
      have hrimC := h.rim.resolve_left fun h' =>
        h' a₀ (mem_filter.1 ha₀).1 (mem_filter.1 ha₀).2
      rw [← hJ, ← hF] at hrimC
      -- an edge leaves the rim
      obtain ⟨c, hc, hcJ⟩ := hoff
      obtain ⟨e, he, x, hx, y, hy, hxJ, hyJ⟩ := exists_leaving_edge (p := (· ∈ J))
        (h.connected a₀ c (mem_filter.1 ha₀).2 (mem_singles.1 hc)) ha₀
        fun h' => hcJ (mem_filter.1 h').1
      have heF : e ∉ F := fun h' => hyJ (hFends e h' y hy)
      have hJsum : 2 * F.card + 1 ≤ ∑ a ∈ J, (Z.filter (a ∈ ·)).card := by
        have hFsum : ∑ a ∈ J, (F.filter (a ∈ ·)).card = 2 * F.card := by
          simp only [card_filter _ F]
          rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
          refine sum_congr rfl fun d hd => ?_
          rw [sum_boole, ← hZ2 d (hFZ hd), Nat.cast_id]
          congr 1
          ext a
          simp only [mem_filter, and_iff_right_iff_imp]
          exact hFends d hd a
        rw [← hFsum, Nat.succ_le_iff]
        refine sum_lt_sum (fun a _ => card_le_card (filter_subset_filter _ hFZ))
          ⟨x, hxJ, card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ hFZ)).2
            ⟨e, mem_filter.2 ⟨he, hx⟩, fun h' => heF (mem_filter.1 h').1⟩)⟩
      omega
    · push Not at hoff
      have hJs : J = singles C := by
        ext a
        exact ⟨fun ha => mem_singles.2 (mem_filter.1 ha).2,
          fun ha => mem_filter.2 ⟨hoff a ha, mem_singles.1 ha⟩⟩
      obtain ⟨a₀, ha₀⟩ := card_pos.1 (by omega : 0 < (singles C).card)
      have hrimC := h.rim.resolve_left fun h' => h' a₀ (hoff a₀ ha₀) (mem_singles.1 ha₀)
      rw [← hJ, ← hF, hJs] at hrimC
      have hZF : Z = F := (eq_of_subset_of_card_le hFZ (by omega)).symm
      by_contra! hno
      have := card_nsmul_le_sum (singles C) (fun a => (Z.filter (a ∈ ·)).card) 2 fun a ha => by
        have := hpos a ha
        by_contra! h'
        exact (hno a ha (by omega)).2 hZF
      rw [smul_eq_mul, hdeg] at this
      omega
  obtain ⟨σ, hσ⟩ := card_eq_one.1 hτ1
  obtain ⟨hσZ, hτσ⟩ := mem_filter.1 (hσ ▸ mem_singleton_self σ)
  obtain ⟨hσC, hσ2⟩ := mem_filter.1 hσZ
  have hτC := mem_singles.1 hτ
  have hfree : ∀ t ∈ C, ({τ} : Finset α) ⊆ t → t = {τ} ∨ t = σ := fun t ht hts => by
    rw [singleton_subset_iff] at hts
    have := h3 t ht
    have := hp.card_le hT ht
    have := card_pos.2 ⟨τ, hts⟩
    rcases (show t.card = 1 ∨ t.card = 2 by omega) with ht1 | ht2
    · exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.2 hts) (by simp [ht1])).symm
    · exact .inr (mem_singleton.1 (hσ ▸ mem_filter.2 ⟨mem_filter.2 ⟨ht, ht2⟩, hts⟩))
  refine .inr ⟨{τ}, σ, hτC, hσC, singleton_subset_iff.2 hτσ, hfree,
    .inr ⟨card_singleton τ, hσ2, fun a ha hab => ?_, h3⟩,
    ⟨hp.erase_pair hfree (singleton_subset_iff.2 hτσ),
      isEdgeConnected_erase_end h.connected hσ2 hτσ hfree,
      by rw [IsProperSubcomplex.alternatingCount_sdiff_pair hτC hσC (by simp [hσ2]), h.count_eq],
      ?_⟩⟩
  · rw [mem_singleton.1 ha] at hab
    have := hτrim hab ▸ hσZ
    exact (mem_filter.1 this).1
  · have hmemC : ∀ x : Finset α, x ∈ C \ {{τ}, σ} ↔ x ∈ C ∧ x ≠ {τ} ∧ x ≠ σ := fun x => by simp
    by_cases hτb : τ ∈ vertices (boundary D)
    · have hσF : σ ∈ F := hτrim hτb ▸ hσZ
      have hrimC := h.rim.resolve_left fun h' => h' τ hτb hτC
      rw [← hJ, ← hF] at hrimC
      refine .inr ?_
      have h1 : (vertices (boundary D)).filter (fun a => ({a} : Finset α) ∈ C \ {{τ}, σ}) =
          J.erase τ := by
        ext a
        simp only [hJ, mem_filter, mem_erase, hmemC]
        refine ⟨fun h' => ⟨fun he => h'.2.2.1 (by rw [he]), h'.1, h'.2.1⟩,
          fun h' => ⟨h'.2.1, h'.2.2, fun he => h'.1 (singleton_inj.1 he), fun he => ?_⟩⟩
        rw [← he] at hσ2
        simp at hσ2
      have h2 : (boundary D).filter (· ∈ C \ {{τ}, σ}) = F.erase σ := by
        ext x
        simp only [hF, mem_filter, mem_erase, hmemC]
        refine ⟨fun h' => ⟨h'.2.2.2, h'.1, h'.2.1⟩, fun h' => ⟨h'.2.1, h'.2.2, fun he => ?_, h'.1⟩⟩
        have := (mem_edges.1 (boundary_subset_edges h'.2.1)).1
        simp [he] at this
      rw [h1, h2, card_erase_of_mem (mem_filter.2 ⟨hτb, hτC⟩), card_erase_of_mem hσF]
      have := card_pos.2 ⟨σ, hσF⟩
      change J.card - 1 = F.card - 1 + 1
      omega
    · have hs : ∀ a ∈ vertices (boundary D),
          (({a} : Finset α) ∈ C \ {{τ}, σ} ↔ ({a} : Finset α) ∈ C) := fun a ha => by
        simp only [hmemC, and_iff_left_iff_imp]
        refine fun _ => ⟨fun he => hτb (singleton_inj.1 he ▸ ha), fun he => ?_⟩
        rw [← he] at hσ2
        simp at hσ2
      have hb : ∀ x ∈ boundary D, (x ∈ C \ {{τ}, σ} ↔ x ∈ C) := fun x hx => by
        simp only [hmemC, and_iff_left_iff_imp]
        refine fun _ => ⟨fun he => ?_, fun he => hτb (mem_vertices.2 ⟨x, hx, he ▸ hτσ⟩)⟩
        have := (mem_edges.1 (boundary_subset_edges hx)).1
        simp [he] at this
      rw [filter_congr hs, filter_congr hb]
      exact h.rim.imp (fun h' a ha ha' => h' a ha ((hs a ha).1 ha')) id

/-- A connected proper subcomplex has Euler characteristic at most one, and at most zero when it
contains the rim. -/
theorem neg_one_le_alternatingCount (hT : IsDisc D) (h : IsProperSubcomplex D C)
    (hconn : IsEdgeConnected C) :
    -1 ≤ alternatingCount C ∧ (boundary D ⊆ C → 0 ≤ alternatingCount C) := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  subst hn
  by_cases h3 : ∃ t ∈ C, t.card = 3
  · obtain ⟨e, heC, he2, heb, σ, hσ, hσ3, heσ, hfree⟩ := h.exists_free_edge hT h3
    have := ih _ (card_lt_card ((ssubset_iff_of_subset sdiff_subset).2 ⟨e, heC, by simp⟩))
      (h.erase_pair hfree heσ) (h.isEdgeConnected_erase hconn he2 hσ hσ3 heσ) rfl
    rw [IsProperSubcomplex.alternatingCount_sdiff_pair heC hσ (by omega)] at this
    refine ⟨this.1, fun hb => this.2 fun x hx => mem_sdiff.2 ⟨hb hx, ?_⟩⟩
    have := (mem_edges.1 (boundary_subset_edges hx)).1
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact heb hx
    · omega
  push Not at h3
  rw [h.alternatingCount_eq hT h3]
  have key : ∀ Z ⊆ C.filter (·.card = 2), (singles C).card ≠ 1 →
      (∀ a ∈ singles C, ∀ b ∈ singles C, Relation.ReflTransGen (EdgeLinked Z) a b) →
      (singles C).card ≤ Z.card + 1 := by
    intro Z hZC hne hZ
    rcases (singles C).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · simp [h0]
    refine le_trans ?_ (card_vertices_le_card_add_one
      (fun e he => (mem_filter.1 (hZC he)).2) (v := a) fun w hw => ?_)
    · refine card_le_card fun w hw => ?_
      have := card_pos.2 ⟨a, ha⟩
      obtain ⟨b, hb, hbw⟩ := exists_mem_ne (by omega : 1 < (singles C).card) w
      obtain ⟨e, he, x, hx, -, -, hxw, -⟩ :=
        exists_leaving_edge (p := (· = w)) (hZ w hw b hb) rfl hbw
      exact mem_vertices.2 ⟨e, he, (show x = w from hxw) ▸ hx⟩
    · obtain ⟨e, he, hwe⟩ := mem_vertices.1 hw
      exact hZ a ha w (mem_singles.2 (h.singleton_mem (mem_filter.1 (hZC he)).1 hwe))
  refine ⟨?_, fun hb => ?_⟩
  · rcases eq_or_ne (singles C).card 1 with h1 | h1
    · omega
    have := key _ subset_rfl h1 fun a ha b hb => hconn a b (mem_singles.1 ha) (mem_singles.1 hb)
    omega
  -- an edge of the rim is not needed for the connection
  obtain ⟨e₀, he₀⟩ := hT.boundary_nonempty
  have hB2 : ∀ e ∈ boundary D, e.card = 2 := fun e he => (mem_edges.1 (boundary_subset_edges he)).1
  have he₀C : e₀ ∈ C.filter (·.card = 2) := mem_filter.2 ⟨hb he₀, hB2 e₀ he₀⟩
  obtain ⟨a, b, hab, hab'⟩ := card_eq_two.1 (hB2 e₀ he₀)
  have hcard1 : (singles C).card ≠ 1 := by
    have : ({a, b} : Finset α) ⊆ singles C := fun x hx =>
      mem_singles.2 (h.singleton_mem (hb he₀) (hab' ▸ hx))
    have := card_le_card this
    rw [card_pair hab] at this
    omega
  set Z' := (C.filter (·.card = 2)).erase e₀
  have hdeg : ∀ x ∈ vertices (boundary D), ((boundary D).filter (x ∈ ·)).card = 2 :=
    (exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
      (by rw [if_pos hT.boundary_nonempty]; exact hT.eulerChar_eq)).2
  set B' := (boundary D).erase e₀
  have hB'deg : ∀ x, (B'.filter (x ∈ ·)).card =
      ((boundary D).filter (x ∈ ·)).card - if x ∈ e₀ then 1 else 0 := fun x => by
    rw [filter_erase]
    split_ifs with hx
    · rw [card_erase_of_mem (mem_filter.2 ⟨he₀, hx⟩)]
    · rw [erase_eq_of_notMem (fun h' : e₀ ∈ (boundary D).filter (x ∈ ·) => hx (mem_filter.1 h').2),
        Nat.sub_zero]
  have hends : ∀ x, (B'.filter (x ∈ ·)).card ≤ 2 ∧
      ((B'.filter (x ∈ ·)).card = 1 ↔ x ∈ e₀) := fun x => by
    rw [hB'deg]
    by_cases hx : x ∈ vertices (boundary D)
    · rw [hdeg x hx]
      split_ifs with hxe <;> simp [hxe]
    · have h0 : (boundary D).filter (x ∈ ·) = ∅ :=
        filter_eq_empty_iff.2 fun e he hxe => hx (mem_vertices.2 ⟨e, he, hxe⟩)
      have hxe : x ∉ e₀ := fun hxe => hx (mem_vertices.2 ⟨e₀, he₀, hxe⟩)
      simp [h0, hxe]
  obtain ⟨w, ⟨hwa, hw1, hreach⟩, -⟩ := existsUnique_other_end (Z := B')
    (fun e he => hB2 e (mem_of_mem_erase he)) (fun x => (hends x).1) (v := a)
    ((hends a).2.2 (hab' ▸ mem_insert_self a _))
  obtain rfl : w = b := by
    have := (hends w).2.1 hw1
    rw [hab', mem_insert, mem_singleton] at this
    exact this.resolve_left hwa
  have hlift : Relation.ReflTransGen (EdgeLinked Z') a w :=
    Relation.ReflTransGen.mono (fun x y ⟨e, he, hxe, hye⟩ => ⟨e, mem_erase.2
      ⟨ne_of_mem_erase he, mem_filter.2 ⟨hb (mem_of_mem_erase he), hB2 e (mem_of_mem_erase he)⟩⟩,
      hxe, hye⟩) _ _ hreach
  have := key Z' (erase_subset _ _) hcard1 fun x hx y hy => by
    have hxy := hconn x y (mem_singles.1 hx) (mem_singles.1 hy)
    clear hy
    induction hxy with
    | refl => exact .refl
    | @tail p q _ hpq ih =>
      obtain ⟨e, he, hpe, hqe⟩ := hpq
      by_cases hee : e = e₀
      · subst hee
        rw [hab', mem_insert, mem_singleton] at hpe hqe
        rcases hpe with rfl | rfl <;> rcases hqe with rfl | rfl
        · exact ih
        · exact ih.trans hlift
        · exact ih.trans (reflTransGen_edgeLinked_symm hlift)
        · exact ih
      · exact ih.tail ⟨e, mem_erase.2 ⟨hee, he⟩, hpe, hqe⟩
  rw [card_erase_of_mem he₀C] at this
  have := card_pos.2 ⟨e₀, he₀C⟩
  omega

/-- A connected side of a cut of the vertices of a disc, the other side being connected and
meeting the rim, is peelable. -/
theorem isPeelable_side {α : Type*} [LinearOrder α] {D : Finset (Finset α)} (hT : IsDisc D)
    {L : Finset α} (hL : L ⊆ vertices D) (hLne : L.Nonempty)
    {a₀ : α} (ha₀ : a₀ ∈ vertices (boundary D)) (ha₀L : a₀ ∉ L)
    (hLconn : IsEdgeConnected ((simplices D).filter (· ⊆ L)))
    (hUconn : IsEdgeConnected ((simplices D).filter (Disjoint · L))) :
    IsPeelable D ((simplices D).filter (· ⊆ L)) := by
  classical
  set S := simplices D
  set B := boundary D
  set CL := S.filter (· ⊆ L)
  set CU := S.filter (Disjoint · L)
  have hB2 : ∀ e ∈ B, e.card = 2 := fun e he => (mem_edges.1 (boundary_subset_edges he)).1
  have hBS : B ⊆ S := fun e he => mem_simplices.2
    ⟨card_pos.1 (by rw [hB2 e he]; norm_num), (mem_edges.1 (boundary_subset_edges he)).2⟩
  have hsingle : ∀ a ∈ vertices D, ({a} : Finset α) ∈ S := fun a ha => by
    obtain ⟨t, ht, hat⟩ := mem_vertices.1 ha
    exact mem_simplices.2 ⟨singleton_nonempty a, t, ht, singleton_subset_iff.2 hat⟩
  have hdown : ∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S := fun s hs t hts ht =>
    let ⟨_, q, hq, hsq⟩ := mem_simplices.1 hs
    mem_simplices.2 ⟨ht, q, hq, hts.trans hsq⟩
  obtain ⟨q₀, hq₀, ha₀q₀⟩ := mem_vertices.1 (vertices_boundary_subset ha₀)
  obtain ⟨l₀, hl₀⟩ := hLne
  obtain ⟨q₁, hq₁, hl₀q₁⟩ := mem_vertices.1 (hL hl₀)
  have hpL : IsProperSubcomplex D CL := ⟨filter_subset _ _, fun s hs t hts ht => mem_filter.2
    ⟨hdown s (mem_filter.1 hs).1 t hts ht, hts.trans (mem_filter.1 hs).2⟩,
    q₀, hq₀, fun h' => ha₀L ((mem_filter.1 h').2 ha₀q₀)⟩
  have hpU : IsProperSubcomplex D CU := ⟨filter_subset _ _, fun s hs t hts ht => mem_filter.2
    ⟨hdown s (mem_filter.1 hs).1 t hts ht, disjoint_of_subset_left hts (mem_filter.1 hs).2⟩,
    q₁, hq₁, fun h' => disjoint_left.1 (mem_filter.1 h').2 hl₀q₁ hl₀⟩
  -- the cut simplices
  set M := S.filter (IsMixed L ·)
  have hcases : ∀ s ∈ S, (s ⊆ L ∧ ¬ Disjoint s L ∧ ¬ IsMixed L s) ∨
      (Disjoint s L ∧ ¬ s ⊆ L ∧ ¬ IsMixed L s) ∨ (IsMixed L s ∧ ¬ s ⊆ L ∧ ¬ Disjoint s L) := by
    intro s hs
    obtain ⟨a, ha⟩ := (mem_simplices.1 hs).1
    by_cases h1 : s ⊆ L
    · exact .inl ⟨h1, not_disjoint_iff.2 ⟨a, ha, h1 ha⟩,
        fun h' => h'.2.ne_empty (sdiff_eq_empty_iff_subset.2 h1)⟩
    by_cases h2 : Disjoint s L
    · exact .inr (.inl ⟨h2, h1, fun h' => h'.1.ne_empty (disjoint_iff_inter_eq_empty.1 h2)⟩)
    · exact .inr (.inr ⟨⟨not_disjoint_iff_nonempty_inter.1 h2, sdiff_nonempty.2 h1⟩, h1, h2⟩)
  have hsplit : alternatingCount S =
      alternatingCount CL + alternatingCount CU + alternatingCount M := by
    simp only [alternatingCount, CL, CU, M, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    rcases hcases s hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rw [if_pos h1, if_neg h2, if_neg h3] <;> ring
  rw [alternatingCount_simplices_triangles hT.card_eq, hT.eulerChar_eq] at hsplit
  set e2 := M.filter (·.card = 2)
  set e3 := M.filter (·.card = 3)
  set r := B.filter (IsMixed L ·)
  have htwo : alternatingCount M = (e2.card : ℤ) - e3.card := by
    have hcard : ∀ s ∈ M, s.card = 2 ∨ s.card = 3 := fun s hs => by
      obtain ⟨hs, hm⟩ := mem_filter.1 hs
      obtain ⟨-, q, hq, hsq⟩ := mem_simplices.1 hs
      have := card_le_card hsq
      rw [hT.card_eq q hq] at this
      have := card_inter_add_card_sdiff s L
      have := hm.1.card_pos
      have := hm.2.card_pos
      omega
    rw [alternatingCount, ← sum_filter_add_sum_filter_not M (·.card = 2),
      show M.filter (fun s => ¬ s.card = 2) = e3 from filter_congr fun s hs => by
        rcases hcard s hs with h' | h' <;> omega,
      sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => by rw [(mem_filter.1 hs).2]; norm_num,
      sum_congr (s₁ := e3) rfl (g := fun _ => (-1 : ℤ)) fun s hs => by
        rw [(mem_filter.1 hs).2]; norm_num]
    simp [e2, sub_eq_add_neg]
  have hedge : ∀ e ∈ e2, (bipartiteAbove (· ⊆ ·) e3 e).card + (if e ∈ r then 1 else 0) = 2 := by
    intro e he
    obtain ⟨heM, he2⟩ := mem_filter.1 he
    obtain ⟨heS, hem⟩ := mem_filter.1 heM
    have hee : e ∈ edges D := mem_edges.2 ⟨he2, (mem_simplices.1 heS).2⟩
    have hdeg : (bipartiteAbove (· ⊆ ·) e3 e).card = degree D e := by
      refine congrArg card ?_
      ext t
      simp only [bipartiteAbove, mem_filter, e3, M]
      refine ⟨fun ⟨⟨⟨ht, _⟩, h3⟩, het⟩ => ⟨?_, het⟩, fun ⟨ht, het⟩ => ⟨⟨⟨?_, ?_⟩, ?_⟩, het⟩⟩
      · obtain ⟨-, q, hq, htq⟩ := mem_simplices.1 ht
        rwa [eq_of_subset_of_card_le htq (by rw [h3, hT.card_eq q hq])]
      · exact mem_simplices.2 ⟨card_pos.1 (by rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩
      · exact ⟨hem.1.mono (inter_subset_inter het subset_rfl),
          hem.2.mono (sdiff_subset_sdiff het subset_rfl)⟩
      · exact hT.card_eq t ht
    rw [hdeg]
    by_cases heB : e ∈ B
    · rw [if_pos (mem_filter.2 ⟨heB, hem⟩), (mem_boundary.1 heB).2]
    · rw [if_neg fun h' => heB (mem_filter.1 h').1,
        degree_eq_two hT.degree_le (mem_sdiff.2 ⟨hee, heB⟩)]
  have htri : ∀ t ∈ e3, (bipartiteBelow (· ⊆ ·) e2 t).card = 2 := by
    intro t ht
    obtain ⟨htM, ht3⟩ := mem_filter.1 ht
    obtain ⟨htS, hm⟩ := mem_filter.1 htM
    have h2 : ((t ∩ L) ×ˢ (t \ L)).card = 2 := by
      have := card_inter_add_card_sdiff t L
      have := hm.1.card_pos
      have := hm.2.card_pos
      rw [card_product]
      rcases (show (t ∩ L).card = 1 ∨ (t ∩ L).card = 2 by omega) with h' | h' <;> rw [h'] <;> omega
    rw [← h2]
    symm
    refine card_bij (fun p _ => ({p.1, p.2} : Finset α)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, mem_inter, mem_sdiff] at hp
      have hsub : ({p.1, p.2} : Finset α) ⊆ t := by simp [insert_subset_iff, hp.1.1, hp.2.1]
      exact (mem_bipartiteBelow _).2 ⟨mem_filter.2 ⟨mem_filter.2
        ⟨hdown t htS _ hsub (insert_nonempty _ _), ⟨p.1, by simp [hp.1.2]⟩,
          ⟨p.2, by simp [hp.2.2]⟩⟩,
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
  have hr : 2 * e2.card = 2 * e3.card + r.card := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (· ⊆ ·) (s := e2) (t := e3)
    have h2 := sum_congr rfl hedge
    rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, Nat.cast_id,
      show e2.filter (· ∈ r) = r by
        ext e
        simp only [mem_filter, e2, r, M]
        exact ⟨fun h' => h'.2,
          fun h' => ⟨⟨⟨hBS h'.1, h'.2⟩, hB2 e h'.1⟩, h'⟩⟩] at h2
    rw [sum_congr rfl htri, sum_const, smul_eq_mul] at h1
    omega
  obtain ⟨haL, -⟩ := neg_one_le_alternatingCount hT hpL hLconn
  obtain ⟨haU, haU'⟩ := neg_one_le_alternatingCount hT hpU hUconn
  -- without a cut edge on the rim the rim is on the other side
  have hzero : r.card = 0 → B ⊆ CU := fun h0 => by
    have hA : (vertices B).filter (· ∉ L) = vertices B := hT.eq_vertices_boundary
      (filter_subset _ _) (fun e he a ha b hb haA => mem_filter.2 ⟨mem_vertices.2 ⟨e, he, hb⟩,
        fun hbL => notMem_empty e (card_eq_zero.1 h0 ▸ mem_filter.2 ⟨he, ⟨b, by simp [hb, hbL]⟩,
          ⟨a, by simp [ha, (mem_filter.1 haA).2]⟩⟩)⟩)
      ⟨a₀, mem_filter.2 ⟨ha₀, ha₀L⟩⟩
    exact fun e he => mem_filter.2 ⟨hBS he, disjoint_left.2 fun a ha =>
      (mem_filter.1 (hA.symm.subset (mem_vertices.2 ⟨e, he, ha⟩))).2⟩
  have hcount : alternatingCount CL = -1 := by
    by_cases h0 : r.card = 0
    · have := haU' (hzero h0)
      omega
    · omega
  refine ⟨hpL, hLconn, hcount, ?_⟩
  by_cases h0 : r.card = 0
  · refine .inl fun a ha haC => ?_
    obtain ⟨e, he, hae⟩ := mem_vertices.1 ha
    exact disjoint_left.1 (mem_filter.1 (hzero h0 he)).2 hae
      ((mem_filter.1 haC).2 (mem_singleton_self a))
  refine .inr ?_
  have hJ : (vertices B).filter (fun a => ({a} : Finset α) ∈ CL) = (vertices B).filter (· ∈ L) :=
    filter_congr fun a ha => by
      simp only [CL, mem_filter, singleton_subset_iff, and_iff_right_iff_imp]
      exact fun _ => hsingle a (vertices_boundary_subset ha)
  have hF : B.filter (· ∈ CL) = B.filter (· ⊆ L) := filter_congr fun e he => by
    simp only [CL, mem_filter, and_iff_right_iff_imp]
    exact fun _ => hBS he
  rw [hJ, hF]
  have hdeg : ∀ x ∈ vertices B, (B.filter (x ∈ ·)).card = 2 :=
    (exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
      (by rw [if_pos hT.boundary_nonempty]; exact hT.eulerChar_eq)).2
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : α) e => a ∈ e)
    (s := (vertices B).filter (· ∈ L)) (t := B)
  rw [sum_congr rfl fun a ha => show (bipartiteAbove (fun (a : α) e => a ∈ e) B a).card = 2 from
    hdeg a (mem_filter.1 ha).1, sum_const, smul_eq_mul] at hsum
  rw [sum_congr rfl (g := fun e : Finset α => (e ∩ L).card) fun e he => congrArg card (by
      ext x
      simp only [bipartiteBelow, mem_filter, mem_inter]
      exact ⟨fun h' => ⟨h'.2, h'.1.2⟩,
        fun h' => ⟨⟨mem_vertices.2 ⟨e, he, h'.1⟩, h'.2⟩, h'.1⟩⟩)] at hsum
  have hval : ∀ e ∈ B, (e ∩ L).card =
      (if e ⊆ L then 2 else 0) + if IsMixed L e then 1 else 0 := fun e he => by
    rcases hcases e (hBS he) with ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, -⟩
    · rw [if_pos h1, if_neg h3, inter_eq_left.2 h1, hB2 e he]
    · rw [if_neg h2, if_neg h3, disjoint_iff_inter_eq_empty.1 h1, card_empty]
    · rw [if_pos h1, if_neg h2]
      have := card_inter_add_card_sdiff e L
      have := h1.1.card_pos
      have := h1.2.card_pos
      have := hB2 e he
      omega
  rw [sum_congr rfl hval, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, sum_boole,
    Nat.cast_id] at hsum
  change _ = _ + r.card at hsum
  omega

end Canon.TriangleSurface
