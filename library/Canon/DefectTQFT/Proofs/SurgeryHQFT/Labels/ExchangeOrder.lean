/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Twins

/-!
# The vertices of a bistellar move in order

The five vertices of a bistellar move have one order on both sides.

## Main results

* `DefectTQFT.NamedTriangulation.IsExchangeOf.exists_order`: the order of the vertices.
-/

open Finset

noncomputable section

namespace DefectTQFT.NamedTriangulation

variable {W : Type} [TopologicalSpace W]

/-- **The order of the vertices of a move**: one numbering of the five vertices increases on both
sides; a vertex that enters is the last, and one that leaves when it is the last. -/
theorem IsExchangeOf.exists_order {p q : NamedTriangulation W ℕ} {A Q : Finset ℕ}
    (hex : p.IsExchangeOf q A Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A Q) :
    ∃ v : Fin 5 ↪ ℕ, A ∪ Q = univ.map v ∧
      (∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j) ∧
      (∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j) ∧
      (Q.card = 1 → v 4 ∈ Q) ∧ (A.card = 1 → (∀ x ∈ A, ∀ y, ¬p.Before x y) → v 4 ∈ A) := by
  classical
  have hK := p.isFiniteComplex_faces
  have hcard := (hadm 4 rfl).1
  have h5 : (A ∪ Q).card = 5 := by rw [card_union_of_disjoint hex.exchange.disjoint, hcard]
  -- a numbering in the order of a triangulation that has all five
  have enum : ∀ u : NamedTriangulation W ℕ, (∀ x ∈ A ∪ Q, ∃ i, u.name i = x) →
      ∃ v : Fin 5 ↪ ℕ, A ∪ Q = univ.map v ∧
        (∀ i j a b, u.name i = v a → u.name j = v b → a < b → i < j) ∧
        ∀ x ∈ A ∪ Q, (∀ y ∈ A ∪ Q, ¬u.Before x y) → v 4 = x := by
    intro u hu
    set S := univ.filter fun i => u.name i ∈ A ∪ Q
    have himg : S.map u.name = A ∪ Q := by
      ext x
      simp only [Finset.mem_map, S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, rfl⟩ := hu x hx
        exact ⟨i, hx, rfl⟩
    have hS : S.card = 5 := by rw [← card_map u.name, himg, h5]
    refine ⟨(S.orderEmbOfFin hS).toEmbedding.trans u.name, ?_, fun i j a b hi hj hab => ?_,
      fun x hx hmax => ?_⟩
    · rw [← map_map, map_eq_image (f := (S.orderEmbOfFin hS).toEmbedding)]
      exact (himg.symm.trans (congrArg (Finset.map u.name) (image_orderEmbOfFin_univ S hS).symm))
    · rw [u.name.injective hi, u.name.injective hj]
      exact (S.orderEmbOfFin hS).strictMono hab
    · obtain ⟨i, rfl⟩ := hu x hx
      obtain ⟨a, rfl⟩ : ∃ a, S.orderEmbOfFin hS a = i := by
        have hi : i ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [range_orderEmbOfFin]
          exact mem_filter.2 ⟨mem_univ _, hx⟩
        exact hi
      refine congrArg u.name (congrArg (S.orderEmbOfFin hS) ?_)
      by_contra hne
      exact hmax _ (mem_filter.1 (orderEmbOfFin_mem S hS 4)).2
        ((u.before_iff _ _).2 ((S.orderEmbOfFin hS).strictMono (by omega)))
  by_cases hQ : Q.card = 1
  · have hq : ∀ x ∈ A ∪ Q, ∃ i, q.name i = x := fun x hx => by
      refine singleton_mem_faces_iff.1 ?_
      rw [hex.faces_eq]
      refine ⟨fun hA => ?_, ?_⟩
      · have := card_le_card hA
        rw [card_singleton] at this
        omega
      · rcases mem_union.1 hx with hxA | hxQ
        · exact Or.inl (hK.mem_of_subset hex.exchange.mem (singleton_subset_iff.2 hxA))
        · refine Or.inr ?_
          rw [sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 hxQ), union_empty]
          exact hex.exchange.mem
    obtain ⟨v, hv, hoq, hlast⟩ := enum q hq
    refine ⟨v, hv, fun i j a b hi hj hab => ?_, hoq, fun _ => ?_, fun hA => by omega⟩
    · obtain ⟨i', hi'⟩ := hq (v a) (hv ▸ mem_map_of_mem _ (mem_univ _))
      obtain ⟨j', hj'⟩ := hq (v b) (hv ▸ mem_map_of_mem _ (mem_univ _))
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · exact hlt
      · exact absurd (v.injective (hi.symm.trans hj)) hab.ne
      · exact absurd (hex.lt_of_lt j i j' i' (hj.trans hj'.symm) (hi.trans hi'.symm) hlt)
          (hoq i' j' a b hi' hj' hab).not_gt
    · obtain ⟨n, hn⟩ := card_eq_one.1 hQ
      have hnQ : n ∈ Q := hn ▸ mem_singleton_self n
      rw [hlast n (mem_union_right _ hnQ) fun y hy hb => ?_]
      · exact hnQ
      obtain ⟨i', j', hi', rfl, hlt⟩ := hb
      rcases mem_union.1 hy with hyA | hyQ
      · obtain ⟨j, hj⟩ := singleton_mem_faces_iff.1
          (hK.mem_of_subset hex.exchange.mem (singleton_subset_iff.2 hyA))
        exact hlt.not_gt (hex.lt_of_new j j' i' hj fun l hl => hex.exchange.not_mem
          (hn.symm ▸ singleton_mem_faces_iff.2 ⟨l, hl.trans hi'⟩))
      · rw [hn, mem_singleton, ← hi'] at hyQ
        exact hlt.ne' (q.name.injective hyQ)
  · have hp : ∀ x ∈ A ∪ Q, ∃ i, p.name i = x := fun x hx => by
      refine singleton_mem_faces_iff.1 ?_
      rcases mem_union.1 hx with hxA | hxQ
      · exact hK.mem_of_subset hex.exchange.mem (singleton_subset_iff.2 hxA)
      · have hQx : ¬Q ⊆ {x} := fun h => by
          have := card_le_card h
          have := hex.exchange.nonempty_right.card_pos
          rw [card_singleton] at *
          omega
        refine hK.mem_of_subset (hex.exchange.union_mem {x}
          (disjoint_singleton_right.2 (Finset.disjoint_right.1 hex.exchange.disjoint hxQ)) hQx ?_)
          subset_union_right
        rw [sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 hxQ), union_empty]
        exact hex.exchange.mem
    obtain ⟨v, hv, hop, hlast⟩ := enum p hp
    refine ⟨v, hv, hop, fun i' j' a b hi' hj' hab => ?_, fun h => absurd h hQ, fun hA hl => ?_⟩
    · obtain ⟨i, hi⟩ := hp (v a) (hv ▸ mem_map_of_mem _ (mem_univ _))
      obtain ⟨j, hj⟩ := hp (v b) (hv ▸ mem_map_of_mem _ (mem_univ _))
      exact hex.lt_of_lt i j i' j' (hi.trans hi'.symm) (hj.trans hj'.symm) (hop i j a b hi hj hab)
    · obtain ⟨x, hx⟩ := card_eq_one.1 hA
      have hxA : x ∈ A := hx ▸ mem_singleton_self x
      rwa [hlast x (mem_union_left _ hxA) fun y _ => hl x hxA y]

end DefectTQFT.NamedTriangulation

end
