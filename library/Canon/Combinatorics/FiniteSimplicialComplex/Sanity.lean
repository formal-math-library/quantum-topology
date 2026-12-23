import Canon.Combinatorics.FiniteSimplicialComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finite.Set
import Mathlib.Tactic.FinCases

namespace FiniteSimplicialComplex.Sanity

section General

variable {V : Type*} [Finite V]

/-- Two complexes on `V` with the same simplices are equal. -/
theorem eq_of_simplices_eq {K L : FiniteSimplicialComplex V} (h : K.simplices = L.simplices) :
    K = L := by
  cases K
  cases L
  cases h
  rfl

/-- Example: the full simplex on `V`, in which every subset of `V` is a simplex. -/
def full (V : Type*) [Finite V] : FiniteSimplicialComplex V where
  simplices := Set.univ
  subset_mem := fun _ _ _ _ => trivial
  singleton_mem := fun _ => trivial

/-- Example: the `k`-skeleton of the full simplex on `V`, whose simplices are the subsets with at
most `k + 1` elements. -/
def skeleton (V : Type*) [Finite V] (k : ℕ) : FiniteSimplicialComplex V where
  simplices := {σ | σ.ncard ≤ k + 1}
  subset_mem := fun σ _ hσ hτσ => (Set.ncard_le_ncard hτσ (Set.toFinite σ)).trans hσ
  singleton_mem := fun v => by simp [Set.ncard_singleton]

/-- Property: the empty set is a simplex of every complex with at least one vertex. -/
theorem empty_mem [Nonempty V] (K : FiniteSimplicialComplex V) : (∅ : Set V) ∈ K.simplices :=
  K.subset_mem (K.singleton_mem (Classical.arbitrary V)) (Set.empty_subset _)

/-- Property: removing vertices from a simplex leaves a simplex. -/
theorem diff_mem (K : FiniteSimplicialComplex V) {σ : Set V} (hσ : σ ∈ K.simplices)
    (τ : Set V) : σ \ τ ∈ K.simplices :=
  K.subset_mem hσ Set.sdiff_subset

/-- Property: the intersection of a simplex with any set of vertices is a simplex. -/
theorem inter_mem (K : FiniteSimplicialComplex V) {σ : Set V} (hσ : σ ∈ K.simplices)
    (τ : Set V) : σ ∩ τ ∈ K.simplices :=
  K.subset_mem hσ Set.inter_subset_left

/-- Property: the simplices cover the vertex set. -/
theorem sUnion_simplices (K : FiniteSimplicialComplex V) : ⋃₀ K.simplices = Set.univ :=
  Set.eq_univ_of_forall fun v => ⟨{v}, K.singleton_mem v, rfl⟩

/-- Property: a finite simplicial complex has finitely many simplices. -/
theorem finite_simplices (K : FiniteSimplicialComplex V) : K.simplices.Finite :=
  Set.toFinite _

/-- Property: a complex is the full simplex exactly when the whole vertex set is a simplex. -/
theorem eq_full_iff (K : FiniteSimplicialComplex V) :
    K = full V ↔ (Set.univ : Set V) ∈ K.simplices := by
  constructor
  · rintro rfl
    exact Set.mem_univ _
  · intro h
    exact eq_of_simplices_eq (Set.eq_univ_of_forall fun σ => K.subset_mem h (Set.subset_univ σ))

/-- Value: the simplices of the `0`-skeleton are the empty set and the one-element sets. -/
theorem skeleton_zero_simplices :
    (skeleton V 0).simplices = {σ : Set V | σ = ∅ ∨ ∃ v : V, σ = {v}} := by
  ext σ
  change σ.ncard ≤ 0 + 1 ↔ _
  rw [zero_add, Set.ncard_le_one_iff_eq (Set.toFinite σ)]
  rfl

/-- Link with Mathlib: the non-empty simplices of `K`, as finite sets, form an
`AbstractSimplicialComplex` on `V`. -/
def toAbstract (K : FiniteSimplicialComplex V) : AbstractSimplicialComplex V where
  faces := {s : Finset V | s.Nonempty ∧ (s : Set V) ∈ K.simplices}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, K.subset_mem hs.2 (Finset.coe_subset.2 hts)⟩⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by
    rw [Finset.coe_singleton]
    exact K.singleton_mem v⟩

/-- Link with Mathlib: the faces of an `AbstractSimplicialComplex` on the finite type `V`, together
with the empty set, are the simplices of a finite simplicial complex. -/
def ofAbstract (A : AbstractSimplicialComplex V) : FiniteSimplicialComplex V where
  simplices := {σ : Set V | σ = ∅ ∨ ∃ s ∈ A.faces, (s : Set V) = σ}
  subset_mem := by
    classical
    rintro σ τ (rfl | ⟨s, hs, rfl⟩) hτ
    · exact Or.inl (Set.subset_empty_iff.1 hτ)
    · rcases Set.eq_empty_or_nonempty τ with h | h
      · exact Or.inl h
      · have hfin : τ.Finite := Set.toFinite τ
        refine Or.inr ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
        refine (A.isRelLowerSet_faces hs).2 ?_ ?_
        · intro x hx
          exact Finset.mem_coe.1 (hτ (hfin.mem_toFinset.1 hx))
        · exact hfin.toFinset_nonempty.2 h
  singleton_mem := fun v => Or.inr ⟨{v}, A.singleton_mem v, Finset.coe_singleton v⟩

/-- Link with Mathlib: passing from an abstract simplicial complex to a finite simplicial
complex and back gives the complex one started from. -/
theorem toAbstract_ofAbstract (A : AbstractSimplicialComplex V) :
    toAbstract (ofAbstract A) = A := by
  ext s
  constructor
  · rintro ⟨hne, h | ⟨t, ht, hts⟩⟩
    · exact absurd (Finset.coe_eq_empty.1 h) hne.ne_empty
    · rwa [← Finset.coe_injective hts]
  · intro hs
    exact ⟨(A.isRelLowerSet_faces hs).1, Or.inr ⟨s, hs, rfl⟩⟩

/-- Link with Mathlib: when `V` has a point, passing from a finite simplicial complex to an
abstract simplicial complex and back gives the complex one started from. -/
theorem ofAbstract_toAbstract [Nonempty V] (K : FiniteSimplicialComplex V) :
    ofAbstract (toAbstract K) = K := by
  classical
  apply eq_of_simplices_eq
  ext σ
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact empty_mem K
    · exact hs.2
  · intro hσ
    rcases Set.eq_empty_or_nonempty σ with h | h
    · exact Or.inl h
    · have hfin : σ.Finite := Set.toFinite σ
      refine Or.inr ⟨hfin.toFinset, ⟨hfin.toFinset_nonempty.2 h, ?_⟩, hfin.coe_toFinset⟩
      rwa [hfin.coe_toFinset]

end General

/-- Example: the boundary of the triangle, the `1`-skeleton of the full simplex on three
vertices, has the edge `{0, 1}` and lacks the triangle `{0, 1, 2}`. -/
theorem triangle_boundary :
    ({0, 1} : Set (Fin 3)) ∈ (skeleton (Fin 3) 1).simplices ∧
      ({0, 1, 2} : Set (Fin 3)) ∉ (skeleton (Fin 3) 1).simplices := by
  constructor
  · change ({0, 1} : Set (Fin 3)).ncard ≤ 1 + 1
    rw [Set.ncard_pair (by decide)]
  · change ¬ ({0, 1, 2} : Set (Fin 3)).ncard ≤ 1 + 1
    rw [Set.ncard_eq_toFinset_card' ({0, 1, 2} : Set (Fin 3))]
    decide

/-- Non-example: on two vertices, the collection whose only member is the edge `{0, 1}` is not
the set of simplices of a complex: the vertices are missing. -/
theorem not_exists_only_edge :
    ¬ ∃ K : FiniteSimplicialComplex (Fin 2), K.simplices = {({0, 1} : Set (Fin 2))} := by
  rintro ⟨K, hK⟩
  have h := K.singleton_mem 0
  rw [hK, Set.mem_singleton_iff] at h
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := by rw [h]; simp
  simp at h1

/-- Non-example: on two vertices, the collection of the two one-element sets is not the set of
simplices of a complex: the empty subset of a simplex is missing. -/
theorem not_exists_only_vertices :
    ¬ ∃ K : FiniteSimplicialComplex (Fin 2),
      K.simplices = {({0} : Set (Fin 2)), ({1} : Set (Fin 2))} := by
  rintro ⟨K, hK⟩
  have h := empty_mem K
  rw [hK] at h
  rcases h with h | h
  · exact Set.singleton_ne_empty _ h.symm
  · exact Set.singleton_ne_empty _ (Set.mem_singleton_iff.1 h).symm

/-- Non-example: on one vertex, the collection whose only member is the empty set is not the
set of simplices of a complex. -/
theorem not_exists_only_empty :
    ¬ ∃ K : FiniteSimplicialComplex (Fin 1), K.simplices = {(∅ : Set (Fin 1))} := by
  rintro ⟨K, hK⟩
  have h := K.singleton_mem 0
  rw [hK, Set.mem_singleton_iff] at h
  exact Set.singleton_ne_empty _ h

/-- Degenerate case: on the empty vertex set the collection of simplices is empty or consists of
the empty set alone. -/
theorem simplices_of_isEmpty (K : FiniteSimplicialComplex Empty) :
    K.simplices = ∅ ∨ K.simplices = {(∅ : Set Empty)} := by
  rcases Set.eq_empty_or_nonempty K.simplices with h | ⟨σ, hσ⟩
  · exact Or.inl h
  · refine Or.inr (Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun τ _ => Set.eq_empty_of_isEmpty τ⟩)
    rwa [Set.eq_empty_of_isEmpty σ] at hσ

end FiniteSimplicialComplex.Sanity
