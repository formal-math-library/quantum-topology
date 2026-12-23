import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Perfect

/-! # The complement of a nested family of blobs

Finitely many proper nonempty closed subsets of a connected space, any two disjoint or nested,
do not cover it; in a T₁ space without isolated points they leave infinitely many points free.
-/

namespace BlobComplex

variable {X : Type*} [TopologicalSpace X]

/-- A finite laminar family of proper closed subsets does not cover a connected space. -/
theorem exists_notMem_of_laminar [ConnectedSpace X] {ι : Type*} (s : Finset ι) (B : ι → Set X)
    (hc : ∀ i ∈ s, IsClosed (B i)) (hne : ∀ i ∈ s, (B i).Nonempty)
    (hproper : ∀ i ∈ s, B i ≠ Set.univ)
    (hlam : ∀ i ∈ s, ∀ j ∈ s, Disjoint (B i) (B j) ∨ B i ⊆ B j ∨ B j ⊆ B i) :
    ∃ x, ∀ i ∈ s, x ∉ B i := by
  classical
  by_contra h
  push Not at h
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨i, hi, -⟩ := h (Classical.arbitrary X)
    exact absurd hi (Finset.notMem_empty i)
  obtain ⟨a, ha, hmax⟩ := s.exists_maximalFor B hs
  have hother : IsClosed (⋃ j ∈ s.filter (fun j ↦ Disjoint (B a) (B j)), B j) :=
    isClosed_biUnion_finset fun j hj ↦ hc j (Finset.mem_filter.1 hj).1
  have hcompl : (B a)ᶜ = ⋃ j ∈ s.filter (fun j ↦ Disjoint (B a) (B j)), B j := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := h x
      refine ⟨j, ⟨hj, ?_⟩, hxj⟩
      rcases hlam a ha j hj with hd | hsub | hsub
      · exact hd
      · exact absurd (hmax hj hsub hxj) hx
      · exact absurd (hsub hxj) hx
    · rintro ⟨j, ⟨-, hd⟩, hxj⟩ hxa
      exact Set.disjoint_left.1 hd hxa hxj
  have hopen : IsOpen (B a) := by
    rw [← isClosed_compl_iff, hcompl]
    exact hother
  rcases isClopen_iff.1 ⟨hc a ha, hopen⟩ with h0 | h1
  · exact (hne a ha).ne_empty h0
  · exact hproper a ha h1

/-- A finite laminar family of proper closed subsets of a connected space without isolated points
leaves infinitely many points free. -/
theorem infinite_compl_biUnion_of_laminar [ConnectedSpace X] [T1Space X] [PerfectSpace X]
    {ι : Type*} (s : Finset ι) (B : ι → Set X)
    (hc : ∀ i ∈ s, IsClosed (B i)) (hne : ∀ i ∈ s, (B i).Nonempty)
    (hproper : ∀ i ∈ s, B i ≠ Set.univ)
    (hlam : ∀ i ∈ s, ∀ j ∈ s, Disjoint (B i) (B j) ∨ B i ⊆ B j ∨ B j ⊆ B i) :
    (⋃ i ∈ s, B i)ᶜ.Infinite := by
  obtain ⟨x, hx⟩ := exists_notMem_of_laminar s B hc hne hproper hlam
  have hU : IsOpen (⋃ i ∈ s, B i)ᶜ := (isClosed_biUnion_finset hc).isOpen_compl
  refine infinite_of_mem_nhds x (hU.mem_nhds ?_)
  simpa using hx

end BlobComplex
