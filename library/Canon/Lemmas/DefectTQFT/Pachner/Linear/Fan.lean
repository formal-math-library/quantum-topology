/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Rename
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Stellar

/-!
# Fans

The rays of a fan are the images of the vertices of a chain under a map `ρ` to a vector space.  A
fan is regular when a function that is linear on its cones is strictly convex across all walls.

* `DefectTQFT.Linear.IsFan`, `DefectTQFT.Linear.IsRegular`.
* `DefectTQFT.Linear.starAt_mapDomain`: a starring with other names for the vertices.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

variable {V W N : Type*} [DecidableEq V] [DecidableEq W] [AddCommGroup N] [Module ℝ N]

/-- The cones over the simplices of `L`, with the rays `ρ`, are simplicial of top dimension, there
is no boundary, and cones with a common wall lie on different sides of it. -/
structure IsFan (ρ : V → N) (L : Chain V) : Prop where
  bd_eq_zero : bd L = 0
  card_eq : ∀ s ∈ L.support, s.card = finrank ℝ N
  linearIndependent : ∀ s ∈ L.support, LinearIndependent ℝ fun v : s => ρ v
  opposite : ∀ s ∈ L.support, ∀ t ∈ L.support, ∀ v ∈ s, ∀ u ∈ t, s.erase v = t.erase u → v ≠ u →
    ∃ φ : Dual ℝ N, (∀ x ∈ s.erase v, φ (ρ x) = 0) ∧ 0 < φ (ρ v) ∧ φ (ρ u) < 0

/-- A function `H` on the rays has linear extensions `m s` to the cones `s`, strictly convex across
each wall. -/
def IsRegular (ρ : V → N) (L : Chain V) : Prop :=
  ∃ (H : V → ℝ) (m : Finset V → Dual ℝ N), (∀ s ∈ L.support, ∀ x ∈ s, m s (ρ x) = H x) ∧
    ∀ s ∈ L.support, ∀ t ∈ L.support, ∀ v ∈ s, ∀ u ∈ t, s.erase v = t.erase u → v ≠ u →
      m s (ρ u) < H u

variable {L : Chain V} {e : Finset V} {t : V}

/-- A starring with other names for the vertices. -/
theorem starAt_mapDomain {n : V → W} {P : Finset V} (hn : Set.InjOn n (insert t P : Finset V))
    (hL : ∀ s ∈ L.support, s ⊆ P) (he : e ⊆ P) (ht : t ∉ P) :
    starAt (e.image n) (n t) (L.mapDomain (image n)) = (starAt e t L).mapDomain (image n) := by
  have hnP := hn.mono (coe_subset.2 (subset_insert t P))
  rw [← sum_support L]
  simp only [Finsupp.mapDomain_finsetSum, map_sum, Finsupp.mapDomain_single]
  refine sum_congr rfl fun s hs => ?_
  have hts : n t ∉ s.image n := fun h => by
    obtain ⟨x, hx, hxt⟩ := mem_image.1 h
    exact ht (hn (mem_insert_of_mem (hL s hs hx)) (mem_insert_self t P) hxt ▸ hL s hs hx)
  have hes : e.image n ⊆ s.image n ↔ e ⊆ s := ⟨fun h x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_image.1 (h (mem_image_of_mem n hx))
    exact hnP (hL s hs hy) (he hx) hxy ▸ hy, image_subset_image⟩
  rw [starAt_simplex hts, starAt_simplex fun h => ht (hL s hs h)]
  simp only [hes]
  split_ifs with h
  · rw [sum_image (hnP.mono (coe_subset.2 he)), Finsupp.mapDomain_finsetSum]
    refine sum_congr rfl fun x hx => ?_
    rw [Finsupp.mapDomain_single, image_insert,
      image_erase_of_injOn (hnP.mono (coe_subset.2 (hL s hs))) (h hx)]
  · rw [Finsupp.mapDomain_single]

end

end DefectTQFT.Linear
