/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Capped
import Canon.Lemmas.DefectTQFT.Orbifold.CappedFilling
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Basic

/-!
# Spheres from coneable complexes

A complex that lies on the vertices of the boundary can be added to a chain relative to them.
So a coneable complex with the boundary of a triangle becomes a sphere with that triangle, and
with the cone on a sphere as boundary it caps to a sphere.  A cycle is a sphere.

## Main definitions

* `FieldTheoryResults.RelTop.cycleFaces`: the complex of a cyclic list.

## Main results

* `FieldTheoryResults.RelTop.relChain_union`: chains with a complex on the boundary added.
* `FieldTheoryResults.RelTop.isSphere_union_of_coneable`: filling the triangle of a coneable complex.
* `FieldTheoryResults.RelTop.isSphere_capped_of_coneable`: capping a coneable complex.
* `FieldTheoryResults.RelTop.isSphere_cycleFaces`: cycles.
-/

open Finset Pachner DefectTQFT
open Canon.TriangleSurface (cyclicPairs)

namespace FieldTheoryResults.RelTop

variable {V : Type*} [DecidableEq V] {P : Finset V} {K L C : Set (Finset V)}

/-- **A chain relative to the vertices of a complex stays one with that complex added.** -/
theorem relChain_union (hC : IsFiniteComplex C) (hCP : ∀ t ∈ C, t ⊆ P) (h : RelChain P K L) :
    RelChain P (K ∪ C) (L ∪ C) := by
  have hfin : ∀ {M : Set (Finset V)}, IsFiniteComplex M → IsFiniteComplex (M ∪ C) := fun {M} hM =>
    { empty_mem := Or.inl hM.empty_mem
      mem_of_subset := fun hs hts => hs.imp (hM.mem_of_subset · hts) (hC.mem_of_subset · hts)
      bounded := by
        obtain ⟨U, hU⟩ := hM.bounded
        obtain ⟨U', hU'⟩ := hC.bounded
        exact ⟨U ∪ U', fun t ht => ht.elim (fun h => (hU t h).trans subset_union_left)
          fun h => (hU' t h).trans subset_union_right⟩ }
  refine h.lift (· ∪ C) fun M N hMN => ⟨hfin hMN.1, ?_⟩
  rcases hMN.2 with ⟨A, Q, hAQ, hA, hQ, rfl⟩ | ⟨π, hπ, rfl⟩
  · have hnot : ∀ t, A ∪ t ∉ C := fun t ht => hA (subset_union_left.trans (hCP _ ht))
    refine Or.inl ⟨A, Q, ⟨hAQ.nonempty_left, hAQ.nonempty_right, hAQ.disjoint, Or.inl hAQ.mem,
      ?_, fun t h1 h2 h3 => ?_⟩, hA, hQ, ?_⟩
    · rintro (hm | hm)
      exacts [hAQ.not_mem hm, hQ (hCP _ hm)]
    · rcases h3 with h3 | h3
      exacts [Or.inl (hAQ.union_mem t h1 h2 h3), absurd h3 (hnot _)]
    · ext t
      simp only [mem_exchange, Set.mem_union, hnot, or_false]
      constructor
      · rintro (⟨h1, h2⟩ | hm)
        · exact ⟨h1, h2.imp Or.inl id⟩
        · exact ⟨fun hs => hA (hs.trans (hCP _ hm)), Or.inl (Or.inr hm)⟩
      · rintro ⟨h1, (hm | hm) | hm⟩
        exacts [Or.inl ⟨h1, Or.inl hm⟩, Or.inr hm, Or.inl ⟨h1, Or.inr hm⟩]
  · refine Or.inr ⟨π, hπ, ?_⟩
    have e : rename π C = C := by
      refine (rename_congr hC fun x hx => ?_).trans (rename_id C)
      exact hπ x (singleton_subset_iff.1 (hCP {x} hx))
    show rename π M ∪ C = rename π (M ∪ C)
    conv_lhs => rw [← e]
    exact (Set.image_union _ _ _).symm

/-- The faces of a cyclic list: the empty face, its vertices and its pairs of neighbours. -/
def cycleFaces (l : List V) : Set (Finset V) :=
  {s | s = ∅ ∨ ∃ p ∈ cyclicPairs l, s ⊆ {p.1, p.2}}

/-- The faces of a cyclic list form a finite complex. -/
theorem isFiniteComplex_cycleFaces (l : List V) : IsFiniteComplex (cycleFaces l) where
  empty_mem := Or.inl rfl
  mem_of_subset {s t} hs hts := by
    rcases hs with rfl | ⟨p, hp, hsp⟩
    · exact Or.inl (subset_empty.1 hts)
    · exact Or.inr ⟨p, hp, hts.trans hsp⟩
  bounded := by
    refine ⟨l.toFinset, fun t ht => ?_⟩
    rcases ht with rfl | ⟨⟨a, b⟩, hp, htp⟩
    · exact empty_subset _
    · obtain ⟨ha, hb⟩ := List.of_mem_zip hp
      refine htp.trans (insert_subset (List.mem_toFinset.2 ha) (singleton_subset_iff.2 ?_))
      exact List.mem_toFinset.2 (List.mem_rotate.1 hb)

omit [DecidableEq V] in
/-- The pairs of a list with a vertex put in at the front. -/
theorem cyclicPairs_cons (u a z : V) (m : List V) :
    cyclicPairs (u :: a :: (m ++ [z])) = (u, a) :: ((a :: m).zip (m ++ [z]) ++ [(z, u)]) ∧
      cyclicPairs (a :: (m ++ [z])) = (a :: m).zip (m ++ [z]) ++ [(z, a)] := by
  have h : ∀ x, (a :: (m ++ [z])).zip (m ++ [z] ++ [x]) =
      (a :: m).zip (m ++ [z]) ++ [(z, x)] := fun x => by
    rw [← List.cons_append, List.zip_append (by simp)]
    rfl
  refine ⟨?_, ?_⟩
  · show (u :: a :: (m ++ [z])).zip ((u :: a :: (m ++ [z])).rotate 1) = _
    rw [List.rotate_cons_succ, List.rotate_zero, ← h u]
    simp [List.append_assoc]
  · show (a :: (m ++ [z])).zip ((a :: (m ++ [z])).rotate 1) = _
    rw [List.rotate_cons_succ, List.rotate_zero, ← h a]

/-- Two vertices that are neighbours only across the end of a list are no pair inside it. -/
theorem ne_pair_of_mem_zip {a z : V} {m : List V} (hnd : (a :: (m ++ [z])).Nodup) (hm : m ≠ [])
    {p : V × V} (hp : p ∈ (a :: m).zip (m ++ [z])) : ¬({z, a} : Finset V) ⊆ {p.1, p.2} := by
  obtain ⟨b, m', rfl⟩ := List.exists_cons_of_ne_nil hm
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.cons_append, not_or] at hnd
  obtain ⟨⟨hab, ham, haz⟩, ⟨hbm, hbz⟩, hnd'⟩ := hnd
  intro hsub
  have hza : z = p.1 ∨ z = p.2 := by simpa using hsub (mem_insert_self z _)
  have haa : a = p.1 ∨ a = p.2 := by simpa using hsub (mem_insert_of_mem (mem_singleton_self a))
  simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hza.elim (fun e => haz e.symm) fun e => hbz e.symm
  · obtain ⟨h1, h2⟩ := List.of_mem_zip hp
    have h2' : a ≠ p.2 := fun e => by
      rw [← e, List.mem_append, List.mem_singleton] at h2
      exact h2.elim ham haz
    have h1' : a ≠ p.1 := fun e => by
      rw [← e] at h1
      exact (List.mem_cons.1 h1).elim hab ham
    exact haa.elim h1' h2'

/-- **A cycle is a sphere.** -/
theorem isSphere_cycleFaces : ∀ (l : List V), l.Nodup → 3 ≤ l.length →
    IsSphere 2 (cycleFaces l) := by
  intro l
  induction l with
  | nil => simp
  | cons u t ih =>
    intro hnd hlen
    obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil
      (fun h : t = [] => by simp [h] at hlen)
    obtain ⟨m, z, rfl⟩ : ∃ m z, s = m ++ [z] :=
      ⟨s.dropLast, s.getLast (fun h => by simp [h] at hlen),
        (List.dropLast_append_getLast _).symm⟩
    obtain ⟨e₁, e₂⟩ := cyclicPairs_cons u a z m
    rcases eq_or_ne m [] with rfl | hm
    · simp only [List.nil_append] at hnd e₁
      have hcard : ({u, a, z} : Finset V).card = 2 + 1 := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rw [card_insert_of_notMem (by simp [hnd.1.1, hnd.1.2]), card_pair hnd.2.1]
      refine ⟨_, hcard, ?_⟩
      rw [List.nil_append]
      rw [show cycleFaces [u, a, z] = boundary {u, a, z} from ?_]
      · exact .refl
      ext s
      simp only [cycleFaces, Set.mem_ofPred_eq, e₁, mem_boundary, List.mem_cons,
        List.zip_nil_right, List.zip_cons_cons, List.nil_append, List.cons_append,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      constructor
      · rintro (rfl | h | h | h)
        · exact ⟨empty_subset _, fun h => by simpa using h (mem_insert_self u _)⟩
        all_goals refine ⟨h.trans (by simp [insert_subset_iff]), fun h' => ?_⟩
        · have := h (h' (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))
          simp [Ne.symm hnd.1.2, Ne.symm hnd.2.1] at this
        · have := h (h' (mem_insert_self u _))
          simp [hnd.1.1, hnd.1.2] at this
        · have := h (h' (mem_insert_of_mem (mem_insert_self a _)))
          simp [Ne.symm hnd.1.1, hnd.2.1] at this
      · rintro ⟨hs, hn⟩
        obtain ⟨x, hx, hxs⟩ := not_subset.1 hn
        have key : ∀ y ∈ s, y ≠ x ∧ (y = u ∨ y = a ∨ y = z) := fun y hy =>
          ⟨fun e => hxs (e ▸ hy), by simpa using hs hy⟩
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl fun y hy => by
            obtain ⟨h1, rfl | rfl | rfl⟩ := key y hy <;> simp at h1 ⊢))
        · exact Or.inr (Or.inr (Or.inr fun y hy => by
            obtain ⟨h1, rfl | rfl | rfl⟩ := key y hy <;> simp at h1 ⊢))
        · exact Or.inr (Or.inl fun y hy => by
            obtain ⟨h1, rfl | rfl | rfl⟩ := key y hy <;> simp at h1 ⊢)
    have hnd' : (a :: (m ++ [z])).Nodup := (List.nodup_cons.1 hnd).2
    obtain ⟨Δ, hΔ, hch⟩ := ih hnd' (by
      have := List.length_pos_of_ne_nil hm
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega)
    have hu : ∀ s ∈ cycleFaces (a :: (m ++ [z])), u ∉ s := by
      rintro s (rfl | ⟨p, hp, hsp⟩) hus
      · simp at hus
      · obtain ⟨h1, h2⟩ := List.of_mem_zip hp
        rw [List.mem_rotate] at h2
        have := hsp hus
        rcases mem_insert.1 this with e | e
        · exact (List.nodup_cons.1 hnd).1 (e ▸ h1)
        · exact (List.nodup_cons.1 hnd).1 (mem_singleton.1 e ▸ h2)
    have hza : ({z, a} : Finset V) ∈ cycleFaces (a :: (m ++ [z])) :=
      Or.inr ⟨(z, a), by simp [e₂], subset_rfl⟩
    have hne : z ≠ a := fun e => (List.nodup_cons.1 hnd').1 (by simp [e])
    refine ⟨Δ, hΔ, hch.trans (Relation.ReflTransGen.single ⟨isFiniteComplex_cycleFaces _,
      Or.inl ⟨{z, a}, {u}, isExchange_singleton (insert_nonempty _ _) hza hu, fun d hd => ?_, ?_⟩⟩)⟩
    · obtain rfl : d = 2 := by simpa [eq_comm] using hd
      refine ⟨by rw [card_pair hne, card_singleton], fun w hw _ hm' => ?_⟩
      rcases hm' with h | ⟨p, hp, h⟩
      · exact (insert_ne_empty z {a} (union_eq_empty.1 h).1).elim
      have hpe : ({z, a} : Finset V) = {p.1, p.2} := eq_of_subset_of_card_le
        (subset_union_left.trans h) (by rw [card_pair hne]; exact card_le_two)
      refine Finset.eq_empty_of_forall_notMem fun y hy => disjoint_left.1 hw ?_ hy
      exact hpe ▸ h (mem_union_right _ hy)
    ext s
    simp only [cycleFaces, Set.mem_ofPred_eq, mem_exchange, e₁, e₂, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨p, rfl | hp | rfl, hsp⟩)
      · exact ⟨fun h => by simpa using h (mem_insert_self z _), Or.inl (Or.inl rfl)⟩
      · have hzu : z ≠ u := fun e => (List.nodup_cons.1 hnd).1 (by simp [e])
        refine ⟨fun h => by simpa [hne, hzu] using hsp (h (mem_insert_self z _)),
          Or.inr (Or.inr ⟨(z, a), Or.inr rfl, union_subset subset_rfl fun y hy => ?_⟩)⟩
        obtain ⟨hy, hyu⟩ := mem_sdiff.1 hy
        simp only [mem_singleton] at hyu
        have : y = u ∨ y = a := by simpa using hsp hy
        simp [this.resolve_left hyu]
      · exact ⟨fun h => ne_pair_of_mem_zip hnd' hm hp (h.trans hsp),
          Or.inl (Or.inr ⟨p, Or.inl hp, hsp⟩)⟩
      · have hau : a ≠ u := fun e => (List.nodup_cons.1 hnd).1 (by simp [e])
        refine ⟨fun h => ?_,
          Or.inr (Or.inr ⟨(z, a), Or.inr rfl, union_subset subset_rfl fun y hy => ?_⟩)⟩
        · have := hsp (h (mem_insert_of_mem (mem_singleton_self a)))
          simp [hne.symm, hau] at this
        · obtain ⟨hy, hyu⟩ := mem_sdiff.1 hy
          simp only [mem_singleton] at hyu
          have : y = z ∨ y = u := by simpa using hsp hy
          simp [this.resolve_right hyu]
    · rintro ⟨hn, (rfl | ⟨p, hp | rfl, hsp⟩) | (h | ⟨p, hp, h⟩)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p, Or.inr (Or.inl hp), hsp⟩
      · rcases not_subset.1 hn with ⟨x, hx, hxs⟩
        rcases mem_insert.1 hx with rfl | hx
        · refine Or.inr ⟨(u, a), Or.inl rfl, fun y hy => ?_⟩
          have : y = x ∨ y = a := by simpa using hsp hy
          simp [this.resolve_left fun e => hxs (e ▸ hy)]
        · obtain rfl := mem_singleton.1 hx
          refine Or.inr ⟨(z, u), Or.inr (Or.inr rfl), fun y hy => ?_⟩
          have : y = z ∨ y = x := by simpa using hsp hy
          simp [this.resolve_right fun e => hxs (e ▸ hy)]
      · exact (insert_ne_empty z {a} (union_eq_empty.1 h).1).elim
      · have hsub : s ⊆ {u, z, a} := fun y hy => by
          by_cases hyu : y = u
          · exact hyu ▸ mem_insert_self _ _
          have hy' := h (mem_union_right _ (mem_sdiff.2 ⟨hy, by simpa using hyu⟩))
          have hpe : ({z, a} : Finset V) = {p.1, p.2} := eq_of_subset_of_card_le
            (subset_union_left.trans h) (by rw [card_pair hne]; exact card_le_two)
          exact mem_insert_of_mem (hpe ▸ hy')
        rcases not_subset.1 hn with ⟨x, hx, hxs⟩
        rcases mem_insert.1 hx with rfl | hx
        · refine Or.inr ⟨(u, a), Or.inl rfl, fun y hy => ?_⟩
          have : y = u ∨ y = x ∨ y = a := by simpa using hsub hy
          rcases this with e | e | e
          exacts [by simp [e], absurd (e ▸ hy) hxs, by simp [e]]
        · obtain rfl := mem_singleton.1 hx
          refine Or.inr ⟨(z, u), Or.inr (Or.inr rfl), fun y hy => ?_⟩
          have : y = u ∨ y = z ∨ y = x := by simpa using hsub hy
          rcases this with e | e | e
          exacts [by simp [e], by simp [e], absurd (e ▸ hy) hxs]

variable [Infinite V]

/-- **A coneable complex with the boundary of a triangle is a sphere with that triangle.** -/
theorem isSphere_union_of_coneable {D : Set (Finset V)} (hP : P.card = 3)
    (hbd : boundaryPart P D = boundary P) (h : IsConeable P D) :
    IsSphere 3 (D ∪ {s | s ⊆ P}) := by
  obtain ⟨d, hd, hch⟩ := h
  rw [hbd] at hch
  have hC : IsFiniteComplex {s : Finset V | s ⊆ P} :=
    ⟨empty_subset _, fun hs hts => hts.trans hs, ⟨P, fun _ ht => ht⟩⟩
  have hcard : (insert d P).card = 3 + 1 := by rw [card_insert_of_notMem hd, hP]
  have e : coneOn d (boundary P) ∪ {s | s ⊆ P} = boundary (insert d P) := by
    ext s
    simp only [Set.mem_union, mem_coneOn, mem_boundary, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · refine ⟨fun x hx => ?_, fun h' => h2 fun x hx => ?_⟩
        · rcases eq_or_ne x d with rfl | hne
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (h1 (mem_erase.2 ⟨hne, hx⟩))
        · exact mem_erase.2 ⟨fun e => hd (e ▸ hx), h' (mem_insert_of_mem hx)⟩
      · exact ⟨h.trans (subset_insert _ _), fun h' => hd (h (h' (mem_insert_self _ _)))⟩
    · rintro ⟨h1, h2⟩
      by_cases hds : d ∈ s
      · refine Or.inl ⟨fun x hx => (mem_insert.1 (h1 (mem_of_mem_erase hx))).resolve_left
          (ne_of_mem_erase hx), fun h' => h2 (insert_subset hds (h'.trans (erase_subset _ _)))⟩
      · exact Or.inr ((subset_insert_iff_of_notMem hds).1 h1)
  have hrel := relChain_union hC (fun t ht => ht) hch
  rw [e] at hrel
  refine ⟨_, hcard, Chain.chain_of_hasSphereLinks ?_ (by norm_num)
    (isSphere_boundary hcard).hasSphereLinks⟩
  refine hrel.lift id fun X Y hXY => ⟨hXY.1, hXY.2.imp ?_ ?_⟩
  · rintro ⟨A', Q', hAQ, -, -, rfl⟩
    exact ⟨A', Q', hAQ, fun d hd' => absurd hd' (by simp), rfl⟩
  · rintro ⟨π, -, rfl⟩
    exact ⟨π, rfl⟩

/-- **A coneable complex with a sphere as boundary caps to a sphere.** -/
theorem isSphere_capped_of_coneable {D : Set (Finset V)} {n : ℕ}
    (hB : IsSphere n (boundaryPart P D)) (h : IsConeable P D) :
    IsSphere (n + 1) (capped (boundaryPart P D) D) := by
  obtain ⟨d, hd, hch⟩ := h
  have hBP : ∀ t ∈ boundaryPart P D, t ⊆ P := fun t ht => ht.2
  have hBd : boundaryPart P D ⊆ coneOn d (boundaryPart P D) := fun t ht => by
    rw [mem_coneOn, erase_eq_of_notMem fun h => hd (hBP t ht h)]
    exact ht
  obtain ⟨Δ, hΔ, hs⟩ := isSphere_suspension hB fun t ht h => hd (hBP t ht h)
  refine ⟨Δ, hΔ, Chain.chain_of_hasSphereLinks (Chain.trans ?_
    ((hch.keepChain hBP).chain_capped hB.isFiniteComplex hBd).2) n.succ_pos
      (isSphere_boundary hΔ).hasSphereLinks⟩
  exact hs.lift id fun Z W hZW => ⟨hZW.1, hZW.2.imp
    (fun ⟨A', Q', hAQ', _, hW⟩ => ⟨A', Q', hAQ', fun e he => absurd he (by simp), hW⟩) id⟩

end FieldTheoryResults.RelTop
