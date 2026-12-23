/-
A piece of one sign with connected complement.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Peel

/-!
# A piece of one sign with connected complement

The vertices of a connected set of triangles carry two signs.  If some piece of one sign misses a
connected set of vertices, then some piece missing it has connected complement: the complement of
a largest connected union of pieces that contains the set and is not everything.

## Main results

* `Canon.TriangleSurface.exists_cut`: the piece.
* `Canon.TriangleSurface.filter_card_two_filter_simplices`: the edges inside a set of vertices.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {D : Finset (Finset α)}

/-- Any two vertices of the set are joined by edges inside it. -/
def IsConnectedSet (D : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ S))) a b

omit [DecidableEq α] in
/-- More edges join more. -/
theorem edgeLinked_mono {Z Z' : Finset (Finset α)} (hZ : Z ⊆ Z') {a b : α}
    (h : Relation.ReflTransGen (EdgeLinked Z) a b) : Relation.ReflTransGen (EdgeLinked Z') a b :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, h'⟩ => ⟨e, hZ he, h'⟩) _ _ h

/-- Every vertex is joined to every other. -/
theorem isConnectedSet_vertices (hT : IsConnected D) : IsConnectedSet D (vertices D) := by
  intro a ha b hb
  rw [filter_true_of_mem fun e he => edge_subset_vertices he]
  exact vertex_induction hT (P := fun x => Relation.ReflTransGen (EdgeLinked (edges D)) a x)
    (fun e he x hx y hy h' => h'.tail ⟨e, he, hx, hy⟩) ha .refl hb

/-- Two connected sets with an edge between them make a connected set. -/
theorem IsConnectedSet.union {S S' : Finset α} (hS : IsConnectedSet D S)
    (hS' : IsConnectedSet D S') {x y : α} (hx : x ∈ S) (hy : y ∈ S')
    (hxy : ({x, y} : Finset α) ∈ edges D) : IsConnectedSet D (S ∪ S') := by
  have key : ∀ a ∈ S ∪ S',
      Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ S ∪ S'))) a x := by
    intro a ha
    rcases mem_union.1 ha with ha | ha
    · exact edgeLinked_mono (monotone_filter_right _ fun _ _ h => h.trans subset_union_left)
        (hS a ha x hx)
    · refine (edgeLinked_mono (monotone_filter_right _ fun _ _ h => h.trans subset_union_right)
        (hS' a ha y hy)).tail ⟨{x, y}, mem_filter.2 ⟨hxy, ?_⟩, by simp, by simp⟩
      simp [insert_subset_iff, hx, hy]
  exact fun a ha b hb => (key a ha).trans (reflTransGen_edgeLinked_symm (key b hb))

/-- An edge leaves a proper nonempty set of vertices. -/
theorem exists_edge_leaving (hT : IsConnected D) {S : Finset α} {a b : α} (ha : a ∈ vertices D)
    (haS : a ∈ S) (hb : b ∈ vertices D) (hbS : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, ({x, y} : Finset α) ∈ edges D := by
  obtain ⟨e, he, x, hx, y, hy, hxS, hyS⟩ :=
    exists_leaving_edge (p := (· ∈ S)) (isConnectedSet_vertices hT a ha b hb) haS hbS
  exact ⟨x, hxS, y, hyS, exists_edge_of_edgeLinked (fun d hd => (mem_edges.1 hd).1)
    ⟨e, (mem_filter.1 he).1, hx, hy⟩ fun h' => hyS (h' ▸ hxS)⟩

/-- A piece of one sign with connected complement, off a connected set which some piece misses. -/
theorem exists_cut (hT : IsConnected D) (sgn : α → Prop) {W : Finset α}
    (hWV : W ⊆ vertices D) (hWne : W.Nonempty) (hW : IsConnectedSet D W) {a : α}
    (ha : a ∈ vertices D)
    (hmiss : ∀ b, Relation.ReflTransGen
      (fun x y => ({x, y} : Finset α) ∈ edges D ∧ (sgn x ↔ sgn y)) a b → b ∉ W) :
    ∃ L ⊆ vertices D, L.Nonempty ∧ Disjoint L W ∧
      (∀ x ∈ L, ∀ y, ({x, y} : Finset α) ∈ edges D → (sgn x ↔ sgn y) → y ∈ L) ∧
      (∀ x ∈ L, ∀ y ∈ L, (sgn x ↔ sgn y)) ∧
      (∃ x ∈ L, ∃ y ∉ L, ({x, y} : Finset α) ∈ edges D) ∧
      IsConnectedSet D L ∧ IsConnectedSet D (vertices D \ L) := by
  classical
  set r := fun x y => ({x, y} : Finset α) ∈ edges D ∧ (sgn x ↔ sgn y)
  set piece := fun x => (vertices D).filter (Relation.ReflTransGen r x ·)
  have hrsymm : ∀ {x y : α}, r x y → r y x := fun {x y} h => ⟨pair_comm x y ▸ h.1, h.2.symm⟩
  have hsymm : ∀ {x y}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h' ih => exact Relation.ReflTransGen.head (hrsymm h') ih
  have hsame : ∀ {x y}, Relation.ReflTransGen r x y → (sgn x ↔ sgn y) := fun h => by
    induction h with
    | refl => exact Iff.rfl
    | tail _ h' ih => exact ih.trans h'.2
  have hrV : ∀ {x y}, r x y → y ∈ vertices D := fun h => edge_subset_vertices h.1 (by simp)
  have hpiece : ∀ x ∈ vertices D, IsConnectedSet D (piece x) := by
    intro x hx
    have key : ∀ b, Relation.ReflTransGen r x b →
        Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ piece x))) x b := by
      intro b hb
      induction hb with
      | refl => exact .refl
      | @tail p q hxp hpq ih =>
        refine ih.tail ⟨{p, q}, mem_filter.2 ⟨hpq.1, insert_subset_iff.2 ⟨?_,
          singleton_subset_iff.2 ?_⟩⟩, by simp, by simp⟩
        · exact mem_filter.2 ⟨edge_subset_vertices hpq.1 (by simp), hxp⟩
        · exact mem_filter.2 ⟨hrV hpq, hxp.tail hpq⟩
    exact fun p hp q hq =>
      (reflTransGen_edgeLinked_symm (key p (mem_filter.1 hp).2)).trans (key q (mem_filter.1 hq).2)
  -- the component of the set off the piece that misses it
  obtain ⟨w₀, hw₀⟩ := hWne
  set rest := vertices D \ piece a
  set K := rest.filter (Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ rest))) w₀ ·)
  have hWrest : ∀ b ∈ W, b ∈ rest := fun b hb => mem_sdiff.2
    ⟨hWV hb, fun h' => hmiss b (mem_filter.1 h').2 hb⟩
  have hKconn : IsConnectedSet D K := by
    have key : ∀ b, Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ rest))) w₀ b →
        Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ K))) w₀ b := by
      intro b hb
      induction hb with
      | refl => exact .refl
      | @tail p q hwp hpq ih =>
        obtain ⟨e, he, hpe, hqe⟩ := hpq
        obtain ⟨heD, hes⟩ := mem_filter.1 he
        exact ih.tail ⟨e, mem_filter.2 ⟨heD, fun z hz => mem_filter.2
          ⟨hes hz, hwp.tail ⟨e, he, hpe, hz⟩⟩⟩, hpe, hqe⟩
    exact fun p hp q hq =>
      (reflTransGen_edgeLinked_symm (key p (mem_filter.1 hp).2)).trans (key q (mem_filter.1 hq).2)
  set cand := (vertices D).powerset.filter fun U => W ⊆ U ∧ U ≠ vertices D ∧ IsConnectedSet D U ∧
    ∀ x ∈ U, ∀ y, r x y → y ∈ U
  have hKc : K ∈ cand := by
    refine mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans sdiff_subset),
      fun b hb => mem_filter.2 ⟨hWrest b hb, edgeLinked_mono
        (monotone_filter_right _ fun e _ he z hz => hWrest z (he hz)) (hW w₀ hw₀ b hb)⟩,
      fun h' => ?_, hKconn, fun x hx y hxy => ?_⟩
    · exact (mem_sdiff.1 (mem_filter.1 (h'.symm ▸ ha : a ∈ K)).1).2 (mem_filter.2 ⟨ha, .refl⟩)
    · obtain ⟨hxr, hwx⟩ := mem_filter.1 hx
      have hy : y ∈ rest := mem_sdiff.2 ⟨hrV hxy, fun h' => (mem_sdiff.1 hxr).2
        (mem_filter.2 ⟨(mem_sdiff.1 hxr).1, (mem_filter.1 h').2.tail (hrsymm hxy)⟩)⟩
      exact mem_filter.2 ⟨hy, hwx.tail ⟨{x, y}, mem_filter.2
        ⟨hxy.1, by simp [insert_subset_iff, hxr, hy]⟩, by simp, by simp⟩⟩
  obtain ⟨U, hU, hmax⟩ := cand.exists_max_image card ⟨K, hKc⟩
  obtain ⟨hUV, hWU, hUne, hUconn, hUclosed⟩ := mem_filter.1 hU
  rw [mem_powerset] at hUV
  obtain ⟨b, hb, hbU⟩ := exists_of_ssubset (hUV.ssubset_of_ne hUne)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_edge_leaving hT (hWV hw₀) (hWU hw₀) hb hbU
  have hyV : y ∈ vertices D := edge_subset_vertices hxy (by simp)
  have hout : ∀ z, Relation.ReflTransGen r y z → z ∉ U := fun z hz => by
    induction hz with
    | refl => exact hy
    | tail _ h' ih => exact fun hzU => ih (hUclosed _ hzU _ (hrsymm h'))
  have hall : U ∪ piece y = vertices D := by
    by_contra hne
    have hc : U ∪ piece y ∈ cand := mem_filter.2 ⟨mem_powerset.2
      (union_subset hUV (filter_subset _ _)), hWU.trans subset_union_left, hne,
      hUconn.union (hpiece y hyV) hx (mem_filter.2 ⟨hyV, .refl⟩) hxy, fun p hp q hpq => by
        rcases mem_union.1 hp with hp | hp
        · exact mem_union_left _ (hUclosed p hp q hpq)
        · exact mem_union_right _ (mem_filter.2 ⟨hrV hpq, (mem_filter.1 hp).2.tail hpq⟩)⟩
    have := hmax _ hc
    have h' : U.card < (U ∪ piece y).card := card_lt_card ((ssubset_iff_of_subset
      subset_union_left).2 ⟨y, mem_union_right _ (mem_filter.2 ⟨hyV, .refl⟩), hy⟩)
    omega
  have hsdiff : vertices D \ piece y = U := by
    ext z
    rw [← hall]
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨.inl h, fun h' => hout z (mem_filter.1 h').2 h⟩⟩
  refine ⟨piece y, filter_subset _ _, ⟨y, mem_filter.2 ⟨hyV, .refl⟩⟩,
    disjoint_left.2 fun z hz hzW => hout z (mem_filter.1 hz).2 (hWU hzW),
    fun p hp q hpq hs => mem_filter.2 ⟨edge_subset_vertices hpq (by simp),
      (mem_filter.1 hp).2.tail ⟨hpq, hs⟩⟩,
    fun p hp q hq => (hsame (mem_filter.1 hp).2).symm.trans (hsame (mem_filter.1 hq).2),
    ⟨y, mem_filter.2 ⟨hyV, .refl⟩, x, fun h' => hout x (mem_filter.1 h').2 hx,
      pair_comm x y ▸ hxy⟩, hpiece y hyV, hsdiff.symm ▸ hUconn⟩

/-- The edges of the simplices inside a set of vertices. -/
theorem filter_card_two_filter_simplices (p : Finset α → Prop) [DecidablePred p] :
    ((simplices D).filter p).filter (·.card = 2) = (edges D).filter p := by
  ext e
  simp only [mem_filter, mem_simplices, mem_edges]
  exact ⟨fun ⟨⟨⟨_, h'⟩, hp⟩, h2⟩ => ⟨⟨h2, h'⟩, hp⟩,
    fun ⟨⟨h2, h'⟩, hp⟩ => ⟨⟨⟨card_pos.1 (by rw [h2]; norm_num), h'⟩, hp⟩, h2⟩⟩

end Canon.TriangleSurface
