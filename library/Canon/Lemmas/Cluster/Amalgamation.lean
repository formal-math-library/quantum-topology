/-
Amalgamation of two quivers along a bijection of some of their vertices.
-/
import Canon.Cluster.TriangulationQuiver

/-!
# Amalgamation of two quivers

Two quivers are amalgamated along a bijection between a set of vertices of the first one and a set
of vertices of the second one: the vertices are identified, and where this gives two arrows between
the same vertices, their labels are added.  This is `Cluster.amalgamate` of the disjoint union.

## Main result

* `Cluster.amalgamate_two`: the arrows of the amalgamated quiver.
-/

open Function

namespace Cluster

variable {I I' J : Type*} [Fintype I] [Fintype I'] [DecidableEq J]

/-- Where no vertex goes, there is no arrow. -/
private theorem amalgamate_eq_zero {g : I → J} (M : Matrix I I ℤ) {a b : J}
    (h : (∀ i, g i ≠ a) ∨ ∀ i, g i ≠ b) : amalgamate g M a b = 0 := by
  rcases h with h | h <;> simp [amalgamate, Finset.filter_false_of_mem (fun i _ => h i)]

/-- An embedding of the vertices keeps the labels. -/
private theorem amalgamate_of_injective {g : I → J} (hg : Injective g) (M : Matrix I I ℤ)
    (i k : I) : amalgamate g M (g i) (g k) = M i k := by
  classical
  simp [amalgamate, Finset.sum_filter, hg.eq_iff, Finset.sum_ite_eq']

/-- **The amalgamation of two quivers** along a bijection `φ` between sets `S` and `S'` of their
vertices: embed the vertices of the two quivers by `g` and `g'` so that `i ∈ S` and `φ i` are
identified and no others are.  Between glued vertices the labels are added, between other vertices
of one quiver they stay, and there is no arrow between the rest of the first quiver and the rest of
the second one. -/
theorem amalgamate_two {S : Set I} {S' : Set I'} (φ : S ≃ S') {g : I → J} {g' : I' → J}
    (hg : Injective g) (hg' : Injective g')
    (h : ∀ i j, g i = g' j ↔ ∃ hi : i ∈ S, (φ ⟨i, hi⟩ : I') = j) (M : Matrix I I ℤ)
    (M' : Matrix I' I' ℤ) :
    (∀ i k : S, amalgamate (Sum.elim g g') (Matrix.fromBlocks M 0 0 M') (g i) (g k) =
        M i k + M' (φ i) (φ k)) ∧
      (∀ i k, ¬(i ∈ S ∧ k ∈ S) →
        amalgamate (Sum.elim g g') (Matrix.fromBlocks M 0 0 M') (g i) (g k) = M i k) ∧
      (∀ j l, ¬(j ∈ S' ∧ l ∈ S') →
        amalgamate (Sum.elim g g') (Matrix.fromBlocks M 0 0 M') (g' j) (g' l) = M' j l) ∧
      ∀ i ∉ S, ∀ j ∉ S',
        amalgamate (Sum.elim g g') (Matrix.fromBlocks M 0 0 M') (g i) (g' j) = 0 ∧
          amalgamate (Sum.elim g g') (Matrix.fromBlocks M 0 0 M') (g' j) (g i) = 0 := by
  have key : ∀ a b, amalgamate (Sum.elim g g') (Matrix.fromBlocks M 0 0 M') a b =
      amalgamate g M a b + amalgamate g' M' a b := fun a b => by
    have hf : ∀ c, (Finset.univ.filter fun i => Sum.elim g g' i = c) =
        (Finset.univ.filter fun i => g i = c).disjSum (Finset.univ.filter fun i => g' i = c) :=
      fun c => by ext (i | i) <;> simp
    simp [amalgamate, hf, Finset.sum_disjSum]
  have h1 : ∀ i : S, g i = g' (φ i) := fun i => (h i (φ i)).2 ⟨i.2, rfl⟩
  have h2 : ∀ i ∉ S, ∀ j, g' j ≠ g i := fun i hi j e => hi ((h i j).1 e.symm).1
  have h3 : ∀ j ∉ S', ∀ i, g i ≠ g' j := fun j hj i e => by
    obtain ⟨hi, rfl⟩ := (h i j).1 e
    exact hj (φ ⟨i, hi⟩).2
  refine ⟨fun i k => ?_, fun i k hik => ?_, fun j l hjl => ?_, fun i hi j hj => ⟨?_, ?_⟩⟩
  · rw [key, amalgamate_of_injective hg, h1, h1, amalgamate_of_injective hg']
  · rw [key, amalgamate_of_injective hg, amalgamate_eq_zero, add_zero]
    exact (not_and_or.1 hik).imp (h2 i) (h2 k)
  · rw [key, amalgamate_of_injective hg', amalgamate_eq_zero, zero_add]
    exact (not_and_or.1 hjl).imp (h3 j) (h3 l)
  · rw [key, amalgamate_eq_zero _ (.inr (h3 j hj)), amalgamate_eq_zero _ (.inl (h2 i hi)), add_zero]
  · rw [key, amalgamate_eq_zero _ (.inl (h3 j hj)), amalgamate_eq_zero _ (.inr (h2 i hi)), add_zero]

end Cluster
