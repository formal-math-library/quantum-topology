/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.StarExchanges

/-!
# Exchanges in a finite model

A complex may be a fixed subcomplex `B` together with the image of a finite model `C`, the two
meeting in the image of a part `bd` of the model.  An exchange of the model at a face outside `bd`
is then an exchange of the complex, and its conditions can be checked in the model.

* `Pachner.modelExchange`: the exchange of a finite model.
* `Pachner.IsModelExchange`: its conditions.
* `Pachner.IsModel`: complexes with a model.
* `Pachner.IsModel.isExchange`, `Pachner.IsModel.exchange`: exchanges of such complexes.
* `Pachner.IsExchange.isModel`: a complex at one exchange.
-/

open Finset

namespace Pachner

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] [Fintype ι]

/-- The exchange of a finite model along `A` and `Q`. -/
def modelExchange (C : Finset (Finset ι)) (A Q : Finset ι) : Finset (Finset ι) :=
  univ.filter fun s => ¬A ⊆ s ∧ (s ∈ C ∨ A ∪ s \ Q ∈ C)

/-- An exchange of the model at a face outside `bd` whose link is the boundary of a simplex. -/
structure IsModelExchange (n : ℕ) (bd C : Finset (Finset ι)) (A Q : Finset ι) : Prop where
  /-- The face is nonempty. -/
  nonempty_left : A.Nonempty
  /-- The new face is nonempty. -/
  nonempty_right : Q.Nonempty
  /-- They are disjoint. -/
  disjoint : Disjoint A Q
  /-- They span a simplex of the right size. -/
  card_eq : A.card + Q.card = n + 1
  /-- The face is outside `bd`. -/
  notMem_bd : A ∉ bd
  /-- The new face is none. -/
  notMem : Q ∉ C
  /-- The faces at `A`. -/
  mem_iff : ∀ s, A ⊆ s → (s ∈ C ↔ s ⊆ A ∪ Q ∧ ¬Q ⊆ s)
  /-- The part `bd` stays. -/
  bd_subset : ∀ s ∈ bd, ¬A ⊆ s

instance (n : ℕ) (bd C : Finset (Finset ι)) (A Q : Finset ι) :
    Decidable (IsModelExchange n bd C A Q) :=
  decidable_of_iff (A.Nonempty ∧ Q.Nonempty ∧ Disjoint A Q ∧ A.card + Q.card = n + 1 ∧ A ∉ bd ∧
    Q ∉ C ∧ (∀ s, A ⊆ s → (s ∈ C ↔ s ⊆ A ∪ Q ∧ ¬Q ⊆ s)) ∧ ∀ s ∈ bd, ¬A ⊆ s)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

/-- `K` consists of the complex `B` and the image of the model `C`, which meets `B` in `bd`. -/
structure IsModel (B K : Set (Finset V)) (e : ι ↪ V) (bd C : Finset (Finset ι)) : Prop where
  /-- The fixed part is a complex. -/
  isFiniteComplex : IsFiniteComplex B
  /-- It meets the image in `bd`. -/
  map_mem_iff : ∀ s, s.map e ∈ B ↔ s ∈ bd
  /-- The model contains `bd`. -/
  bd_subset : bd ⊆ C
  /-- The faces. -/
  mem_iff : ∀ t, t ∈ K ↔ t ∈ B ∨ ∃ s ∈ C, s.map e = t

namespace IsModel

variable {n : ℕ} {B K : Set (Finset V)} {e : ι ↪ V} {bd C : Finset (Finset ι)} {A Q : Finset ι}

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] in
/-- The faces in the image. -/
theorem map_mem_complex_iff (h : IsModel B K e bd C) (s : Finset ι) : s.map e ∈ K ↔ s ∈ C := by
  rw [h.mem_iff]
  constructor
  · rintro (hB | ⟨s', hs', e'⟩)
    · exact h.bd_subset ((h.map_mem_iff s).1 hB)
    · rwa [← Finset.map_injective e e']
  · exact fun hs => Or.inr ⟨s, hs, rfl⟩

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] in
/-- Faces of the fixed part do not contain a face outside `bd`. -/
theorem not_map_subset (h : IsModel B K e bd C) (hA : A ∉ bd) {t : Finset V} (ht : t ∈ B) :
    ¬A.map e ⊆ t :=
  fun hs => hA ((h.map_mem_iff A).1 (h.isFiniteComplex.mem_of_subset ht hs))

omit [Fintype ι] in
/-- **An exchange of the model is one of the complex.** -/
theorem isExchange (h : IsModel B K e bd C) (hm : IsModelExchange n bd C A Q) :
    IsExchange K (A.map e) (Q.map e) ∧ IsAdmissible (some n) K (A.map e) (Q.map e) := by
  refine isExchange_of_link (hm.nonempty_left.map) (hm.nonempty_right.map)
    ((disjoint_map e).2 hm.disjoint) (by rw [card_map, card_map, hm.card_eq])
    (fun hQ => hm.notMem ((h.map_mem_complex_iff Q).1 hQ)) fun t ht => ?_
  constructor
  · intro htK
    obtain ⟨s, hs, rfl⟩ := ((h.mem_iff t).1 htK).resolve_left
      fun hB => h.not_map_subset hm.notMem_bd hB ht
    rw [← map_union, map_subset_map, map_subset_map]
    exact (hm.mem_iff s (map_subset_map.1 ht)).1 hs
  · rintro ⟨htS, htQ⟩
    rw [← map_union] at htS
    obtain ⟨s, -, rfl⟩ := subset_map_iff.1 htS
    rw [h.map_mem_complex_iff, hm.mem_iff s (map_subset_map.1 ht)]
    exact ⟨map_subset_map.1 htS, fun hQ => htQ (map_subset_map.2 hQ)⟩

/-- **The complex after an exchange of the model** has the exchanged model. -/
theorem exchange (h : IsModel B K e bd C) (hm : IsModelExchange n bd C A Q) :
    IsModel B (exchange K (A.map e) (Q.map e)) e bd (modelExchange C A Q) := by
  refine ⟨h.isFiniteComplex, h.map_mem_iff, fun s hs => mem_filter.2
    ⟨mem_univ _, hm.bd_subset s hs, Or.inl (h.bd_subset hs)⟩, fun t => ?_⟩
  rw [mem_exchange]
  constructor
  · rintro ⟨hA, ht | ht⟩
    · rcases (h.mem_iff t).1 ht with hB | ⟨s, hs, rfl⟩
      · exact Or.inl hB
      · exact Or.inr ⟨s, mem_filter.2 ⟨mem_univ _, fun hs' => hA (map_subset_map.2 hs'),
          Or.inl hs⟩, rfl⟩
    · obtain ⟨s, hs, e'⟩ := ((h.mem_iff _).1 ht).resolve_left
        fun hB => h.not_map_subset hm.notMem_bd hB subset_union_left
      have hsub : t ⊆ (univ : Finset ι).map e := fun x hx => by
        by_cases hxQ : x ∈ Q.map e
        · exact map_subset_map.2 (subset_univ Q) hxQ
        · exact map_subset_map.2 (subset_univ s)
            (e'.symm ▸ mem_union_right _ (mem_sdiff.2 ⟨hx, hxQ⟩) : x ∈ s.map e)
      obtain ⟨t', -, rfl⟩ := subset_map_iff.1 hsub
      refine Or.inr ⟨t', mem_filter.2 ⟨mem_univ _, fun hs' => hA (map_subset_map.2 hs'),
        Or.inr ?_⟩, rfl⟩
      rw [← map_sdiff, ← map_union] at e'
      rwa [← Finset.map_injective e e']
  · rintro (hB | ⟨s, hs, rfl⟩)
    · exact ⟨h.not_map_subset hm.notMem_bd hB, Or.inl ((h.mem_iff t).2 (Or.inl hB))⟩
    · obtain ⟨-, hA, hs⟩ := mem_filter.1 hs
      rw [map_subset_map, ← map_sdiff, ← map_union, h.map_mem_complex_iff,
        h.map_mem_complex_iff]
      exact ⟨hA, hs⟩

end IsModel

/-- The model of the star of `A` in an exchange along `A` and `Q`. -/
def starModel (A Q : Finset ι) : Finset (Finset ι) :=
  univ.filter fun s => s ⊆ A ∪ Q ∧ ¬Q ⊆ s

/-- The boundary of the star. -/
def starModelBoundary (A Q : Finset ι) : Finset (Finset ι) :=
  univ.filter fun s => s ⊆ A ∪ Q ∧ ¬Q ⊆ s ∧ ¬A ⊆ s

/-- **A complex at one exchange**: its faces without the exchanged face and the star of that
face, read on names of the vertices in which the others are new. -/
theorem IsExchange.isModel {K : Set (Finset V)} {e : ι ↪ V} {A Q : Finset ι} {n : ℕ}
    (h : IsExchange K (A.map e) (Q.map e)) (hK : IsFiniteComplex K)
    (hadm : IsAdmissible (some n) K (A.map e) (Q.map e))
    (hnew : ∀ i, i ∉ A ∪ Q → ∀ t ∈ K, e i ∉ t) :
    IsModel {t | t ∈ K ∧ ¬A.map e ⊆ t} K e (starModelBoundary A Q) (starModel A Q) := by
  have hlink : ∀ t, A.map e ⊆ t → (t ∈ K ↔ t ⊆ (A ∪ Q).map e ∧ ¬Q.map e ⊆ t) := fun t ht => by
    rw [hadm.mem_iff_of_subset h hK ht, Finset.ssubset_iff_subset_ne, map_union]
    constructor
    · rintro ⟨hs, hne⟩
      refine ⟨fun x hx => ?_, fun hQ => hne (hs.antisymm fun x hx => mem_sdiff.2
        ⟨hQ hx, disjoint_right.1 h.disjoint hx⟩)⟩
      by_cases hxA : x ∈ A.map e
      · exact mem_union_left _ hxA
      · exact mem_union_right _ (hs (mem_sdiff.2 ⟨hx, hxA⟩))
    · rintro ⟨hs, hQ⟩
      refine ⟨fun x hx => (mem_union.1 (hs (mem_sdiff.1 hx).1)).resolve_left (mem_sdiff.1 hx).2,
        fun e' => hQ fun x hx => ?_⟩
      exact (mem_sdiff.1 (e'.symm ▸ hx : x ∈ t \ A.map e)).1
  have hstar : ∀ s : Finset ι, s ⊆ A ∪ Q → ¬Q ⊆ s → s.map e ∈ K := fun s hs hQ => by
    refine hK.mem_of_subset ((hlink ((A ∪ s).map e) (map_subset_map.2 subset_union_left)).2
      ⟨map_subset_map.2 (union_subset subset_union_left hs), fun hs' => hQ fun x hx => ?_⟩)
      (map_subset_map.2 subset_union_right)
    exact (mem_union.1 (map_subset_map.1 hs' hx)).resolve_left
      fun hxA => disjoint_left.1 ((disjoint_map e).1 h.disjoint) hxA hx
  refine ⟨⟨⟨hK.empty_mem, fun hs => h.nonempty_left.ne_empty (subset_empty.1 hs)⟩,
      fun hs hts => ⟨hK.mem_of_subset hs.1 hts, fun hA => hs.2 (hA.trans hts)⟩,
      hK.bounded.imp fun U hU t ht => hU t ht.1⟩, fun s => ?_, fun s hs => ?_, fun t => ?_⟩
  · simp only [Set.mem_ofPred_eq, starModelBoundary, mem_filter, mem_univ, true_and,
      map_subset_map]
    refine ⟨fun ⟨hs, hA⟩ => ⟨fun i hi => ?_, fun hQ => ?_, hA⟩, fun ⟨hs, hQ, hA⟩ =>
      ⟨hstar s hs hQ, hA⟩⟩
    · by_contra hn
      exact hnew i hn _ hs (mem_map_of_mem e hi)
    · exact h.not_mem (hK.mem_of_subset hs (map_subset_map.2 hQ))
  · obtain ⟨-, hsub, hQ, -⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨mem_univ _, hsub, hQ⟩
  · refine ⟨fun ht => ?_, ?_⟩
    · by_cases hA : A.map e ⊆ t
      · obtain ⟨hs, hQ⟩ := (hlink t hA).1 ht
        obtain ⟨s, hs', rfl⟩ := subset_map_iff.1 hs
        exact Or.inr ⟨s, mem_filter.2 ⟨mem_univ _, hs', fun h' => hQ (map_subset_map.2 h')⟩, rfl⟩
      · exact Or.inl ⟨ht, hA⟩
    · rintro (ht | ⟨s, hs, rfl⟩)
      · exact ht.1
      · obtain ⟨-, hs, hQ⟩ := mem_filter.1 hs
        exact hstar s hs hQ

end Pachner
