/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.ConvexSubdivision
import Canon.Lemmas.DefectTQFT.Pachner.Linear.StarringMoves

/-!
# Complexes with a full boundary

* `DefectTQFT.Linear.HasFullBoundary`: a simplex with all vertices in the boundary lies in it.
* `DefectTQFT.Linear.IsEmbedded.exists_hasFullBoundary`: moves make the boundary full.
-/

open Finset

namespace DefectTQFT.Linear

/-- A simplex of `T` with all vertices in the boundary lies in the boundary. -/
def HasFullBoundary {V : Type*} [DecidableEq V] (T : Chain V) : Prop :=
  ∀ F ∈ T.support, ∀ c ⊆ F, c.Nonempty → (∀ v ∈ c, ∃ s ∈ (bd T).support, v ∈ s) →
    ∃ s ∈ (bd T).support, c ⊆ s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T : Chain E}

/-- Starrings of the simplices that violate it make the boundary full. -/
theorem IsEmbedded.exists_hasFullBoundary (hT : IsEmbedded T) : ∃ T', IsEmbedded T' ∧
    HasFullBoundary T' ∧ Moves ∅ T T' ∧ point '' weights T' = point '' weights T := by
  classical
  let bad (T : Chain E) : Finset (Finset E) := (T.support.biUnion powerset).filter fun c =>
    c.Nonempty ∧ (∀ v ∈ c, ∃ s ∈ (bd T).support, v ∈ s) ∧ ∀ s ∈ (bd T).support, ¬c ⊆ s
  have hbad {T : Chain E} {c : Finset E} : c ∈ bad T ↔ (∃ F ∈ T.support, c ⊆ F) ∧ c.Nonempty ∧
      (∀ v ∈ c, ∃ s ∈ (bd T).support, v ∈ s) ∧ ∀ s ∈ (bd T).support, ¬c ⊆ s := by
    simp only [bad, mem_filter, mem_biUnion, mem_powerset]
  induction hk : (bad T).card using Nat.strong_induction_on generalizing T with
  | h k ih =>
  obtain h₀ | ⟨A, hA⟩ := (bad T).eq_empty_or_nonempty
  · refine ⟨T, hT, fun F hF c hc hne hv => ?_, .refl, rfl⟩
    by_contra! h
    exact notMem_empty c (h₀ ▸ hbad.2 ⟨⟨F, hF, hc⟩, hne, hv, h⟩)
  obtain ⟨⟨F, hF, hAF⟩, hne, hv, hs⟩ := hbad.1 hA
  have hcard : 1 < A.card := by
    by_contra! h
    obtain ⟨v, rfl⟩ := card_eq_one.1 (h.antisymm hne.card_pos)
    obtain ⟨s, hs', hvs⟩ := hv v (mem_singleton_self v)
    exact hs s hs' (singleton_subset_iff.2 hvs)
  have hA₀ : 0 < (A.card : ℝ) := by exact_mod_cast hne.card_pos
  obtain ⟨x, hx⟩ : ∃ x, IsInner A x := ⟨_, fun _ => (A.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hA₀, by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hA₀.ne'], rfl⟩
  have hxT : ∀ F ∈ T.support, x ∉ F := fun F' hF' => hx.notMem hT.injOn hcard ⟨F, hF, hAF⟩ hF'
  have hstar : IsStarring ∅ T (starAt A x T) :=
    ⟨A, x, hx, Set.notMem_empty x, ⟨F, hF, hAF⟩, hxT, link_vanish hs, rfl⟩
  have hsub : ∀ c ∈ bad (starAt A x T), c ∈ bad T ∧ c ≠ A := fun c hc => by
    obtain ⟨⟨F', hF', hcF'⟩, h₁, h₂, h₃⟩ := hbad.1 hc
    rw [hstar.bd_eq] at h₂ h₃
    rcases mem_support_starAt hxT hF' with ⟨hF', hAF'⟩ | ⟨u, hu, hAu, v, hvA, rfl⟩
    · exact ⟨hbad.2 ⟨⟨F', hF', hcF'⟩, h₁, h₂, h₃⟩, fun h => hAF' (h ▸ hcF')⟩
    · have hcu : c ⊆ u.erase v := fun y hy => (mem_insert.1 (hcF' hy)).resolve_left fun h => by
        obtain ⟨s, hs, hys⟩ := h₂ y hy
        obtain ⟨F₁, hF₁, q, -, rfl⟩ := exists_of_mem_support_bd hs
        exact hxT F₁ hF₁ (h ▸ mem_of_mem_erase hys)
      exact ⟨hbad.2 ⟨⟨u, hu, hcu.trans (erase_subset v u)⟩, h₁, h₂, h₃⟩,
        fun h => notMem_erase v u (hcu (h ▸ hvA))⟩
  have hlt : (bad (starAt A x T)).card < k := hk ▸ card_lt_card
    ⟨fun c hc => (hsub c hc).1, fun h => (hsub A (h hA)).2 rfl⟩
  obtain ⟨T', hT', hfull, hm, hc⟩ := ih _ hlt (hstar.isEmbedded_iff.2 hT) rfl
  exact ⟨T', hT', hfull, (hstar.moves hT).trans hm, hc.trans hstar.image_eq⟩

end DefectTQFT.Linear
