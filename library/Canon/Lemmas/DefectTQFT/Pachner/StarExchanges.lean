/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces

/-!
# Replacing a neighbour of a vertex of degree four

A vertex `v` whose link is the boundary of a tetrahedron `{a, b, c, d}` gets the link
`{w, b, c, d}` for a new vertex `w` by three exchanges at faces of more than one vertex: the
tetrahedron `{v, a, b, c}` gets the vertex `w`, the triangle `{v, a, c}` is exchanged for the edge
`{w, d}` and the edge `{v, a}` for the triangle `{w, b, d}`.

* `Pachner.isExchange_of_link`: a face with the boundary of a simplex as link can be exchanged.
* `Pachner.IsExchange.mem_iff_of_singleton`: the star of a vertex that can leave.
* `Pachner.exchange_star_four`, `Pachner.exchange_star_five`, `Pachner.exchange_star_edge`: the
  three exchanges.
-/

open Finset

namespace Pachner
variable {V : Type*} [DecidableEq V] {K : Set (Finset V)}

/-- A face whose link is the boundary of a simplex can be exchanged for it. -/
theorem isExchange_of_link {A Q : Finset V} {D : ℕ} (hA : A.Nonempty) (hQ : Q.Nonempty)
    (hAQ : Disjoint A Q) (hcard : A.card + Q.card = D + 1) (hQK : Q ∉ K)
    (hlink : ∀ t, A ⊆ t → (t ∈ K ↔ t ⊆ A ∪ Q ∧ ¬Q ⊆ t)) :
    IsExchange K A Q ∧ IsAdmissible (some D) K A Q := by
  refine ⟨⟨hA, hQ, hAQ, (hlink A subset_rfl).2 ⟨subset_union_left, fun hs => ?_⟩, hQK,
    fun t ht hQt hm => (hlink _ subset_union_left).2 ⟨?_, fun hs => hQt fun x hx => ?_⟩⟩,
    fun d hd => ⟨by rw [hcard, Option.mem_some.1 hd], fun w hAw hQw hm => ?_⟩⟩
  · obtain ⟨x, hx⟩ := hQ
    exact disjoint_left.1 hAQ (hs hx) hx
  · refine union_subset subset_union_left fun x hx => ?_
    by_cases hxQ : x ∈ Q
    · exact mem_union_right _ hxQ
    · exact ((hlink _ subset_union_left).1 hm).1 (mem_union_right _ (mem_sdiff.2 ⟨hx, hxQ⟩))
  · exact (mem_union.1 (hs hx)).resolve_left (disjoint_right.1 hAQ hx)
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    rcases mem_union.1 (((hlink _ subset_union_left).1 hm).1 (mem_union_right _ hx)) with h | h
    · exact disjoint_left.1 hAw h hx
    · exact disjoint_left.1 hQw h hx

/-- An admissible exchange at one vertex reads off its star. -/
theorem IsExchange.mem_iff_of_singleton {v : V} {Q t : Finset V} {D : ℕ}
    (h : IsExchange K {v} Q) (hK : IsFiniteComplex K) (hadm : IsAdmissible (some D) K {v} Q)
    (ht : v ∈ t) : t ∈ K ↔ t ⊆ insert v Q ∧ ¬Q ⊆ t := by
  refine ⟨fun hm => ⟨fun y hy => ?_, fun hs => h.not_mem (hK.mem_of_subset hm hs)⟩,
    fun ⟨hs, hQ⟩ => ?_⟩
  · by_contra hn
    rw [mem_insert, not_or] at hn
    refine singleton_ne_empty y ((hadm D rfl).2 {y} ?_ ?_ (hK.mem_of_subset hm ?_))
    · simpa using Ne.symm hn.1
    · simpa using hn.2
    · exact union_subset (singleton_subset_iff.2 ht) (singleton_subset_iff.2 hy)
  · have e : (t.erase v) \ Q = ∅ := sdiff_eq_empty_iff_subset.2 fun y hy =>
      (mem_insert.1 (hs (mem_erase.1 hy).2)).resolve_left (mem_erase.1 hy).1
    have := h.union_mem (t.erase v) (disjoint_singleton_left.2 (notMem_erase v t))
      (fun hs' => hQ (hs'.trans (erase_subset v t))) (by rw [e, union_empty]; exact h.mem)
    rwa [← insert_eq, insert_erase ht] at this

variable {S t : Finset V} {v a b c d w : V}

omit [DecidableEq V] in
/-- The six vertices are different. -/
theorem ne_of_nodup (hd : [v, a, b, c, d, w].Nodup) :
    v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧ v ≠ w ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ w ∧ b ≠ c ∧ b ≠ d ∧
      b ≠ w ∧ c ≠ d ∧ c ≠ w ∧ d ≠ w := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hd
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- A set is inside after leaving out a part that is inside. -/
theorem sdiff_subset_iff_of_subset {Q : Finset V} (hQ : Q ⊆ S) : t \ Q ⊆ S ↔ t ⊆ S :=
  ⟨fun h x hx => if hxQ : x ∈ Q then hQ hxQ else h (mem_sdiff.2 ⟨hx, hxQ⟩), sdiff_subset.trans⟩

/-- The first move: the new vertex in a tetrahedron at the vertex. -/
theorem exchange_star_four (hd : [v, a, b, c, d, w].Nodup)
    (hlink : ∀ t, v ∈ t → (t ∈ K ↔ t ⊆ {v, a, b, c, d} ∧ ¬{a, b, c, d} ⊆ t))
    (hw : ∀ t ∈ K, w ∉ t) :
    (IsExchange K {v, a, b, c} {w} ∧ IsAdmissible (some 4) K {v, a, b, c} {w}) ∧
      (∀ t, v ∈ t → (t ∈ exchange K {v, a, b, c} {w} ↔ t ⊆ {v, a, b, c, d, w} ∧
        ¬{a, b, c} ⊆ t ∧ ¬{w, d} ⊆ t)) ∧
      {w, d} ∉ exchange K {v, a, b, c} {w} ∧ {w, b, d} ∉ exchange K {v, a, b, c} {w} ∧
        {w, b, c, d} ∉ exchange K {v, a, b, c} {w} := by
  obtain ⟨hva, hvb, hvc, hvd, hvw, hab, hac, had, haw, hbc, hbd, hbw, hcd, hcw, hdw⟩ :=
    ne_of_nodup hd
  have h5 : ({v, a, b, c, d} : Finset V) = ({v, a, b, c, d, w} : Finset V).erase w := by grind
  have hK : ∀ t, v ∈ t → (t ∈ K ↔ (t ⊆ {v, a, b, c, d, w} ∧ w ∉ t) ∧ ¬{a, b, c, d} ⊆ t) :=
    fun t ht => by rw [hlink t ht, h5, subset_erase]
  refine ⟨isExchange_of_link (insert_nonempty _ _) (singleton_nonempty w)
      (by simp [hvw.symm, haw.symm, hbw.symm, hcw.symm])
      (by simp [hva, hvb, hvc, hab, hac, hbc])
      (fun h => hw _ h (mem_singleton_self w)) fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [hK t (ht (mem_insert_self v _)), show ({v, a, b, c} : Finset V) ∪ {w} =
      ({v, a, b, c, d, w} : Finset V).erase d by grind, subset_erase]
    simp only [insert_subset_iff, singleton_subset_iff] at ht ⊢
    grind
  · rw [mem_exchange, hK t ht, hK _ (mem_union_left _ (mem_insert_self v _)), union_subset_iff,
      sdiff_subset_iff_of_subset (show ({w} : Finset V) ⊆ {v, a, b, c, d, w} by simp)]
    simp only [insert_subset_iff, singleton_subset_iff, mem_union, mem_sdiff, mem_insert,
      mem_singleton, ht, true_and]
    grind
  all_goals
    rintro ⟨-, h | h⟩
    · exact hw _ h (by simp)
    · exact ((hK _ (by simp)).1 h).2 (by simp [insert_subset_iff, hdw, hbw, hcw])

/-- The second move: the triangle opposite the vertex left out. -/
theorem exchange_star_five (hd : [v, a, b, c, d, w].Nodup)
    (hlink : ∀ t, v ∈ t → (t ∈ K ↔ t ⊆ {v, a, b, c, d, w} ∧ ¬{a, b, c} ⊆ t ∧ ¬{w, d} ⊆ t))
    (hwd : {w, d} ∉ K) (hwbd : {w, b, d} ∉ K) (hwbcd : {w, b, c, d} ∉ K) :
    (IsExchange K {v, a, c} {w, d} ∧ IsAdmissible (some 4) K {v, a, c} {w, d}) ∧
      (∀ t, v ∈ t → (t ∈ exchange K {v, a, c} {w, d} ↔ t ⊆ {v, a, b, c, d, w} ∧
        ¬{a, c} ⊆ t ∧ ¬{w, b, d} ⊆ t)) ∧
      {w, b, d} ∉ exchange K {v, a, c} {w, d} ∧ {w, b, c, d} ∉ exchange K {v, a, c} {w, d} := by
  obtain ⟨hva, hvb, hvc, hvd, hvw, hab, hac, had, haw, hbc, hbd, hbw, hcd, hcw, hdw⟩ :=
    ne_of_nodup hd
  refine ⟨isExchange_of_link (insert_nonempty _ _) (insert_nonempty _ _)
      (by simp [hvw.symm, haw.symm, hcw.symm, hvd.symm, had.symm, hcd.symm])
      (by simp [hva, hvc, hac, hdw.symm]) hwd
      fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [hlink t (ht (mem_insert_self v _)), show ({v, a, c} : Finset V) ∪ {w, d} =
      ({v, a, b, c, d, w} : Finset V).erase b by grind, subset_erase]
    simp only [insert_subset_iff, singleton_subset_iff] at ht ⊢
    grind
  · rw [mem_exchange, hlink t ht, hlink _ (mem_union_left _ (mem_insert_self v _)),
      union_subset_iff, sdiff_subset_iff_of_subset (show ({w, d} : Finset V) ⊆ {v, a, b, c, d, w} by
        simp [insert_subset_iff])]
    simp only [insert_subset_iff, singleton_subset_iff, mem_union, mem_sdiff, mem_insert,
      mem_singleton, ht, true_and]
    grind
  all_goals
    rintro ⟨-, h | h⟩
    · first | exact hwbd h | exact hwbcd h
    · exact ((hlink _ (by simp)).1 h).2.1 (by simp [insert_subset_iff, hbw, hbd, hcw, hcd])

/-- The third move: the edge leaves the star. -/
theorem exchange_star_edge (hd : [v, a, b, c, d, w].Nodup)
    (hlink : ∀ t, v ∈ t → (t ∈ K ↔ t ⊆ {v, a, b, c, d, w} ∧ ¬{a, c} ⊆ t ∧ ¬{w, b, d} ⊆ t))
    (hwbd : {w, b, d} ∉ K) (hwbcd : {w, b, c, d} ∉ K) :
    (IsExchange K {v, a} {w, b, d} ∧ IsAdmissible (some 4) K {v, a} {w, b, d}) ∧
      (∀ t, v ∈ t → (t ∈ exchange K {v, a} {w, b, d} ↔ t ⊆ {v, w, b, c, d} ∧
        ¬{w, b, c, d} ⊆ t)) ∧
      {w, b, c, d} ∉ exchange K {v, a} {w, b, d} := by
  obtain ⟨hva, hvb, hvc, hvd, hvw, hab, hac, had, haw, hbc, hbd, hbw, hcd, hcw, hdw⟩ :=
    ne_of_nodup hd
  refine ⟨isExchange_of_link (insert_nonempty _ _) (insert_nonempty _ _)
      (by simp [hvw.symm, haw.symm, hvb.symm, hab.symm, hvd.symm, had.symm])
      (by simp [hva, hbw.symm, hdw.symm, hbd])
      hwbd fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [hlink t (ht (mem_insert_self v _)), show ({v, a} : Finset V) ∪ {w, b, d} =
      ({v, a, b, c, d, w} : Finset V).erase c by grind, subset_erase]
    simp only [insert_subset_iff, singleton_subset_iff] at ht ⊢
    grind
  · rw [mem_exchange, hlink t ht, hlink _ (mem_union_left _ (mem_insert_self v _)),
      union_subset_iff, sdiff_subset_iff_of_subset (show ({w, b, d} : Finset V) ⊆
        {v, a, b, c, d, w} by simp [insert_subset_iff]),
      show ({v, w, b, c, d} : Finset V) = ({v, a, b, c, d, w} : Finset V).erase a by grind,
      subset_erase]
    simp only [insert_subset_iff, singleton_subset_iff, mem_union, mem_sdiff, mem_insert,
      mem_singleton, ht, true_and]
    grind
  · rintro ⟨-, h | h⟩
    · exact hwbcd h
    · exact ((hlink _ (by simp)).1 h).2.1 (by simp [insert_subset_iff, hbc.symm, hcw, hcd])

end Pachner
