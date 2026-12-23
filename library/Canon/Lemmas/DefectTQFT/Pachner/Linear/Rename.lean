/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Basic

/-!
# Other names for the vertices of a chain

* `DefectTQFT.Linear.bd_mapDomain`, `DefectTQFT.Linear.cone_mapDomain`.
-/

open Finset

namespace DefectTQFT.Linear

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] in
/-- A chain is the sum of its simplices. -/
theorem sum_support (x : Chain V) : ∑ s ∈ x.support, simplex s = x := by
  conv_rhs => rw [← Finsupp.sum_single x]
  exact sum_congr rfl fun s hs => congrArg (Finsupp.single s)
    (Fin.eq_one_of_ne_zero (x s) (Finsupp.mem_support_iff.1 hs)).symm

/-- The simplices of a boundary are faces. -/
theorem exists_of_mem_support_bd {x : Chain V} {s : Finset V} (hs : s ∈ (bd x).support) :
    ∃ u ∈ x.support, ∃ v ∈ u, u.erase v = s := by
  by_contra! h
  refine Finsupp.mem_support_iff.1 hs ?_
  rw [← sum_support x, map_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun u hu => ?_
  rw [bd_simplex_apply, if_neg]
  simpa using h u hu

section Rename

variable {n : V → W} {P : Finset V} {x : Chain V}

omit [DecidableEq V] in
theorem image_injOn_support (hn : Set.InjOn n P) (hx : ∀ s ∈ x.support, s ⊆ P) :
    Set.InjOn (image n) (x.support : Set (Finset V)) :=
  (image_injOn_powerset_of_injOn hn).mono fun s hs => mem_powerset.2 (hx s hs)

omit [DecidableEq V] in
theorem support_mapDomain (hn : Set.InjOn n P) (hx : ∀ s ∈ x.support, s ⊆ P) :
    (x.mapDomain (image n)).support = x.support.image (image n) :=
  Finsupp.mapDomain_support_of_injOn _ (image_injOn_support hn hx)

theorem image_erase_of_injOn {s : Finset V} (h : Set.InjOn n s) {v : V} (hv : v ∈ s) :
    (s.erase v).image n = (s.image n).erase (n v) := by
  rw [erase_eq, image_sdiff_of_injOn h (singleton_subset_iff.2 hv), image_singleton, ← erase_eq]

theorem bd_mapDomain (h : ∀ s ∈ x.support, Set.InjOn n s) :
    bd (x.mapDomain (image n)) = (bd x).mapDomain (image n) := by
  rw [← sum_support x]
  simp only [Finsupp.mapDomain_finsetSum, map_sum, Finsupp.mapDomain_single, bd_simplex]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_image (h s hs)]
  exact sum_congr rfl fun v hv => by rw [image_erase_of_injOn (h s hs) hv]

theorem cone_mapDomain {t : V} (h : ∀ s ∈ x.support, t ∉ s → n t ∉ s.image n) :
    join (simplex {n t}) (x.mapDomain (image n)) = (join (simplex {t}) x).mapDomain (image n) := by
  rw [← sum_support x]
  simp only [Finsupp.mapDomain_finsetSum, map_sum, Finsupp.mapDomain_single, join_simplex]
  refine sum_congr rfl fun s hs => ?_
  by_cases ht : t ∈ s
  · rw [if_neg, if_neg, Finsupp.mapDomain_zero]
    · simpa using ht
    · simpa using ⟨t, ht, rfl⟩
  · rw [if_pos (disjoint_singleton_left.2 (h s hs ht)), if_pos (disjoint_singleton_left.2 ht),
      Finsupp.mapDomain_single, image_union, image_singleton]

end Rename

end DefectTQFT.Linear
