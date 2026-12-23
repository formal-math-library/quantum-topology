import Mathlib.Topology.Basic

namespace TopologicalSpaceAxioms

open Set Topology

/-- A family `O` of subsets of `X` contains `X`, is closed under binary intersections and
under arbitrary unions exactly when it is closed under finite intersections (the empty
intersection being `X`) and under arbitrary unions.
Catalogue: ht-def-topological-space. -/
theorem topologicalSpace_agreement {X : Type*} (O : Set (Set X)) :
    (Set.univ ∈ O ∧ (∀ s t, s ∈ O → t ∈ O → s ∩ t ∈ O) ∧ (∀ S ⊆ O, ⋃₀ S ∈ O)) ↔
      ((∀ T ⊆ O, T.Finite → ⋂₀ T ∈ O) ∧ (∀ S ⊆ O, ⋃₀ S ∈ O)) := by
  constructor
  · rintro ⟨hu, hi, hU⟩
    refine ⟨fun T hT hf => ?_, hU⟩
    refine Set.Finite.induction_on (motive := fun T _ => T ⊆ O → ⋂₀ T ∈ O) T hf ?_ ?_ hT
    · intro _
      simpa using hu
    · intro a s _ _ ih hs
      rw [sInter_insert]
      exact hi a (⋂₀ s) (hs (mem_insert a s)) (ih ((subset_insert a s).trans hs))
  · rintro ⟨hf, hU⟩
    refine ⟨?_, fun s t hs ht => ?_, hU⟩
    · simpa using hf ∅ (empty_subset O) finite_empty
    · have h := hf {s, t} (insert_subset hs (singleton_subset_iff.2 ht)) (toFinite {s, t})
      simpa using h

/-- A family `O` of subsets of `X` is the family of open sets of some `TopologicalSpace`
on `X` if and only if `O` is closed under finite intersections (the empty intersection being
`X`) and under arbitrary unions.
Catalogue: ht-def-topological-space. -/
theorem topologicalSpace_finite_inter_iff {X : Type*} (O : Set (Set X)) :
    (∃ t : TopologicalSpace X, {s | IsOpen[t] s} = O) ↔
      ((∀ T ⊆ O, T.Finite → ⋂₀ T ∈ O) ∧ (∀ S ⊆ O, ⋃₀ S ∈ O)) := by
  rw [← topologicalSpace_agreement]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨@isOpen_univ X t, fun s u hs hu => @IsOpen.inter X t s u hs hu,
      fun S hS => @isOpen_sUnion X t S hS⟩
  · rintro ⟨hu, hi, hU⟩
    exact ⟨⟨(· ∈ O), hu, fun s u hs hu' => hi s u hs hu', hU⟩, rfl⟩

/-- On `ℕ`, the family made up of `∅`, `ℕ` and all singletons contains `ℕ` and is closed under
intersections of two members, but it is not the family of open sets of any Mathlib
`TopologicalSpace`: the union of `{0}` and `{1}` is not in it.
Catalogue: ht-def-topological-space. -/
theorem topologicalSpace_value :
    ¬ ∃ t : TopologicalSpace ℕ,
      {s | IsOpen[t] s} = {s | s = ∅ ∨ s = univ ∨ ∃ n, s = {n}} := by
  rintro ⟨t, ht⟩
  have h0 : IsOpen[t] ({0} : Set ℕ) := by
    have : ({0} : Set ℕ) ∈ {s : Set ℕ | s = ∅ ∨ s = univ ∨ ∃ n, s = {n}} :=
      Or.inr (Or.inr ⟨0, rfl⟩)
    rw [← ht] at this
    exact this
  have h1 : IsOpen[t] ({1} : Set ℕ) := by
    have : ({1} : Set ℕ) ∈ {s : Set ℕ | s = ∅ ∨ s = univ ∨ ∃ n, s = {n}} :=
      Or.inr (Or.inr ⟨1, rfl⟩)
    rw [← ht] at this
    exact this
  have h01 : ({0} ∪ {1} : Set ℕ) ∈ {s : Set ℕ | IsOpen[t] s} := by
    let _ := t
    exact h0.union h1
  rw [ht] at h01
  rcases h01 with h | h | ⟨n, h⟩
  · have : (0 : ℕ) ∈ ({0} ∪ {1} : Set ℕ) := Or.inl rfl
    rw [h] at this
    exact this
  · have : (2 : ℕ) ∈ ({0} ∪ {1} : Set ℕ) := by
      rw [h]
      trivial
    rcases this with h2 | h2 <;> simp at h2
  · have h0n : (0 : ℕ) ∈ ({n} : Set ℕ) := h ▸ Or.inl rfl
    have h1n : (1 : ℕ) ∈ ({n} : Set ℕ) := h ▸ Or.inr rfl
    rw [mem_singleton_iff] at h0n h1n
    omega

end TopologicalSpaceAxioms
