/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Star
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Starrings are chains of linear Pachner moves

* `DefectTQFT.Linear.IsEmbedded.eventually_moves_starAt`: an inner simplex of an embedded complex is
  starred by moves at a point in general position.
* `DefectTQFT.Linear.Stellar.moves`: complexes joined by starrings are joined by moves.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

section

variable {V : Type*} [DecidableEq V] {A : Finset V} {x w : V} {T : Chain V}

/-- A set that no simplex contains has no link. -/
theorem link_vanish (h : ∀ s ∈ T.support, ¬A ⊆ s) : link A T = 0 := Finsupp.ext fun s => by
  rw [link_apply]
  split_ifs
  exacts [Finsupp.notMem_support_iff.1 fun hs => h _ hs subset_union_left, rfl]

/-- The new vertex of a starring gets another name when it is starred itself. -/
theorem starAt_starAt (hx : ∀ s ∈ T.support, x ∉ s) (hw : ∀ s ∈ T.support, w ∉ s) (hwx : w ≠ x) :
    starAt {x} w (starAt A x T) = starAt A w T := by
  rw [← sum_support T]
  simp only [map_sum]
  refine sum_congr rfl fun s hs => ?_
  have hxs := hx s hs
  have hws := hw s hs
  rw [starAt_simplex hxs, starAt_simplex hws]
  split_ifs with h
  · rw [map_sum]
    refine sum_congr rfl fun v _ => ?_
    have hxv : x ∉ s.erase v := fun h => hxs (mem_of_mem_erase h)
    rw [starAt_simplex (by simp [hwx, hws]), if_pos (by simp), sum_singleton, erase_insert hxv]
  · rw [starAt_simplex hws, if_neg (by simpa using hxs)]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T T' : Chain E} {A : Finset E} {x : E} {Z : Set E}

/-- An inner simplex of an embedded complex is starred by moves at a point in general position near
an inner point. -/
theorem IsEmbedded.eventually_moves_starAt (hT : IsEmbedded T) (hx : IsInner A x)
    (hA : link A (bd T) = 0) (hxT : ∀ F ∈ T.support, ¬A ⊆ F → x ∉ F) :
    ∀ᶠ w in 𝓝 x ⊓ residual E, Moves ∅ T (starAt A w T) := by
  set L := link A T with hL
  set R := T + join (simplex A) L with hR
  have hRs : ∀ s ∈ R.support, s ∈ T.support ∧ ¬A ⊆ s := fun s hs => by
    rw [Finsupp.mem_support_iff, hR, hL, Finsupp.add_apply, join_link_apply] at hs
    split_ifs at hs with h
    · exact absurd (ZModModule.add_self _) hs
    · exact ⟨Finsupp.mem_support_iff.2 (add_zero (T s) ▸ hs), h⟩
  have hLs : ∀ s ∈ L.support, Disjoint A s ∧ A ∪ s ∈ T.support := fun s => mem_support_link.1
  have key := eventually_moves_star hx (L := L) ((bd_link A T).trans hA)
    (fun s hs => ⟨(hLs s hs).1, hT.card_eq _ (hLs s hs).2,
      affineIndependent_of_injOn hT.injOn (hLs s hs).2⟩)
    (fun s hs t ht v hv u hu hvu hne => by
      have he {s : Finset E} (hs : s ∈ L.support) {v : E} (hv : v ∈ s) :
          (A ∪ s).erase v = A ∪ s.erase v := by
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 (hLs s hs).1 hv)]
      obtain ⟨φ, h₁, h₂⟩ := hT.exists_wall (hLs s hs).2 (hLs t ht).2 (mem_union_right _ hv)
        (mem_union_right _ hu) (by rw [he hs hv, he ht hu, hvu]) hne
      exact ⟨φ, he hs hv ▸ h₁, h₂⟩)
    R.support.finite_toSet (fun s hs h => by
      rw [Finsupp.mem_support_iff, join_link_apply, if_neg (hRs s h).2] at hs
      exact absurd rfl hs) fun s hs => hxT s (hRs s hs).1 (hRs s hs).2
  filter_upwards [key] with w hw
  have h₁ : Moves ∅ (join (simplex A) L + R)
      (join (simplex {w}) (join (bd (simplex A)) L) + R) := Moves.add (by rwa [Set.empty_union])
  have h₂ : join (simplex A) L + R = T := by
    rw [hR, add_left_comm, ZModModule.add_self, add_zero]
  have h₃ : join (simplex {w}) (join (bd (simplex A)) L) + R = starAt A w T := by
    rw [hR, add_left_comm, add_comm (join (simplex {w}) _)]
    rfl
  rwa [h₂, h₃] at h₁

omit [FiniteDimensional ℝ E] in
/-- A starring keeps embedded complexes of top dimension. -/
theorem IsStarring.isEmbedded_iff (h : IsStarring Z T T') : IsEmbedded T' ↔ IsEmbedded T := by
  refine ⟨fun h' => ⟨fun F hF => ?_, h.injOn_iff.1 h'.injOn⟩,
    fun h' => ⟨fun F hF => ?_, h.injOn_iff.2 h'.injOn⟩⟩
  · obtain ⟨A, x, ⟨a, -, ha, -⟩, -, -, hx, -, rfl⟩ := h
    by_cases hAF : A ⊆ F
    · obtain ⟨v, hv⟩ := nonempty_of_sum_ne_zero (ha.trans_ne one_ne_zero)
      rw [← h'.card_eq _ (insert_mem_support_starAt hx hF hAF hv),
        card_insert_of_notMem fun h => hx F hF (mem_of_mem_erase h), card_erase_add_one (hAF hv)]
    · exact h'.card_eq F (mem_support_starAt_of_not_subset hx hF hAF)
  · obtain ⟨A, x, -, -, -, hx, -, rfl⟩ := h
    exact card_of_mem_support_starAt hx h'.card_eq hF

/-- A starring of an embedded complex is a chain of moves. -/
theorem IsStarring.moves (h : IsStarring Z T T') (hT : IsEmbedded T) : Moves ∅ T T' := by
  have hT' := h.isEmbedded_iff.2 hT
  have hbd := h.bd_eq
  obtain ⟨A, x, hx, -, ⟨F₀, hF₀, -⟩, hxT, hA, rfl⟩ := h
  cases subsingleton_or_nontrivial E
  · obtain ⟨q, hq⟩ := card_pos.1 ((Nat.succ_pos _).trans_eq (hT.card_eq F₀ hF₀).symm)
    exact (hxT F₀ hF₀ (Subsingleton.elim q x ▸ hq)).elim
  have h₁ := hT.eventually_moves_starAt hx hA fun F hF _ => hxT F hF
  have h₂ := hT'.eventually_moves_starAt (A := {x}) (x := x) ⟨fun _ => 1, by simp, by simp, by simp⟩
    (hbd ▸ link_vanish fun s hs hxs => by
      obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd hs
      exact hxT F hF (mem_of_mem_erase (singleton_subset_iff.1 hxs)))
    fun F _ hF hxF => hF (singleton_subset_iff.2 hxF)
  have h₃ : ∀ᶠ w in 𝓝 x ⊓ residual E, w ∉ insert x (T.support.biUnion id) :=
    mem_inf_of_right (residual_of_dense_open (finite_toSet _).isClosed.isOpen_compl
      ((finite_toSet _).countable.dense_compl ℝ))
  obtain ⟨w, h₁, h₂, hw⟩ := (h₁.and (h₂.and h₃)).exists
  rw [starAt_starAt hxT (fun s hs h => hw (mem_insert_of_mem (mem_biUnion.2 ⟨s, hs, h⟩)))
    fun h => hw (h ▸ mem_insert_self _ _)] at h₂
  exact h₁.trans h₂.symm

/-- **Complexes joined by starrings are joined by moves.** -/
theorem Stellar.moves (h : Stellar Z T T') (hT : IsEmbedded T) : Moves ∅ T T' := by
  suffices (IsEmbedded T' ↔ IsEmbedded T) ∧ (IsEmbedded T → Moves ∅ T T') from this.2 hT
  clear hT
  induction h with
  | rel _ _ h => exact ⟨h.isEmbedded_iff, h.moves⟩
  | refl _ => exact ⟨Iff.rfl, fun _ => .refl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.1 h)).symm⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih'.1.trans ih.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.2 h))⟩

end DefectTQFT.Linear
