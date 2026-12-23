import Canon.Cluster.MutationSequence
import Canon.Cluster.QuantumSeed.Sanity
import Canon.Lemmas.Cluster.Reordering

/-!
# Tests for `Cluster.QuantumSeed.MutationSequenceEquiv`

The relation is an equivalence relation, because mutation at an index is an involution. It holds
exactly when the second seed is obtained from the first by mutating along a finite list of
exchangeable indices. It implies `Cluster.QuantumSeed.MutationEquiv`, which is this relation
followed by a reordering of the indices, and it is finer: it keeps every frozen variable at its
index, so a reordering that moves a frozen index is never a sequence of mutations.
Examples: the seed of type `A₁`, whose class consists of the seed and its mutation; the seed of
the square, which is not related to its reordering by an exchange of two sides; the seed of
inverse monomials of the seed of type `A₁`, which is not related to it.
-/

namespace Cluster

namespace QuantumSeed

open QuantumSeedSanity

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-! ### The relation is an equivalence relation -/

/-- Every seed is related to itself, by the empty sequence of mutations. -/
theorem mutationSequenceEquiv_refl (S : QuantumSeed v F ex) : MutationSequenceEquiv S S :=
  Reachable.refl S

/-- The relation is symmetric: a sequence of mutations can be run backwards, since the mutation
at an index is an involution. -/
theorem mutationSequenceEquiv_symm {S S' : QuantumSeed v F ex}
    (h : MutationSequenceEquiv S S') : MutationSequenceEquiv S' S :=
  Reachable.symm h

/-- The relation is transitive: sequences of mutations can be put end to end. -/
theorem mutationSequenceEquiv_trans {S S' S'' : QuantumSeed v F ex}
    (h : MutationSequenceEquiv S S') (h' : MutationSequenceEquiv S' S'') :
    MutationSequenceEquiv S S'' :=
  Reachable.trans h h'

/-- The relation is an equivalence relation on the quantum seeds in `F`. -/
theorem mutationSequenceEquiv_equivalence :
    Equivalence (MutationSequenceEquiv : QuantumSeed v F ex → QuantumSeed v F ex → Prop) :=
  ⟨mutationSequenceEquiv_refl, mutationSequenceEquiv_symm, mutationSequenceEquiv_trans⟩

/-! ### Sequences of mutations -/

/-- A mutation of a seed is related to it. -/
theorem mutationSequenceEquiv_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : MutationSequenceEquiv S S' :=
  h.reachable

/-- Two seeds are related exactly when mutating the first at the indices of some finite list of
exchangeable indices, one after the other, gives the second. -/
theorem mutationSequenceEquiv_iff_exists_list (S S' : QuantumSeed v F ex) :
    MutationSequenceEquiv S S' ↔ ∃ l : List ex, l.foldl mutate S = S' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨i, hi⟩ := hstep
      obtain ⟨l, rfl⟩ := ih
      exact ⟨l ++ [i], by rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hi.eq_mutate]⟩
  · rintro ⟨l, rfl⟩
    induction l using List.reverseRecOn with
    | nil => exact mutationSequenceEquiv_refl S
    | append_singleton l i ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact mutationSequenceEquiv_trans ih
        (mutationSequenceEquiv_of_isMutation (isMutation_mutate _ i))

/-- Seeds related by two mutations, at the indices `i` and then `j`, are related. -/
theorem mutationSequenceEquiv_mutate_mutate (S : QuantumSeed v F ex) (i j : ex) :
    MutationSequenceEquiv S ((S.mutate i).mutate j) :=
  (mutationSequenceEquiv_iff_exists_list _ _).mpr ⟨[i, j], rfl⟩

/-! ### Comparison with mutation equivalence up to reordering -/

/-- Seeds related by a sequence of mutations are mutation equivalent in the sense that also
allows reorderings of the indices. -/
theorem mutationEquiv_of_mutationSequenceEquiv {S S' : QuantumSeed v F ex}
    (h : MutationSequenceEquiv S S') : MutationEquiv S S' :=
  Reachable.mutationEquiv h

/-- Mutation equivalence up to reordering is the relation defined here followed by a reordering
of the indices. -/
theorem mutationEquiv_iff_exists_mutationSequenceEquiv (S S'' : QuantumSeed v F ex) :
    MutationEquiv S S'' ↔ ∃ (S' : QuantumSeed v F ex) (σ : Equiv.Perm ι),
      MutationSequenceEquiv S S' ∧ IsReordering σ S' S'' :=
  mutationEquiv_iff

/-- A sequence of mutations keeps every frozen variable, index by index. -/
theorem M_single_eq_of_mutationSequenceEquiv {S S' : QuantumSeed v F ex}
    (h : MutationSequenceEquiv S S') {j : ι} (hj : j ∉ ex) :
    S'.M (Pi.single j 1) = S.M (Pi.single j 1) :=
  Reachable.M_eq_of_forall_eq_zero h fun i hi =>
    Pi.single_eq_of_ne (show i ≠ j from fun hij => hj (by rw [← hij]; exact hi)) 1

/-- A reordering of a seed by a permutation that moves a frozen index is not related to the
seed by a sequence of mutations. -/
theorem not_mutationSequenceEquiv_of_isReordering {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : IsReordering σ S S') {j : ι} (hj : j ∉ ex) (hσ : σ j ≠ j) :
    ¬ MutationSequenceEquiv S S' := by
  intro hr
  have hσj : σ j ∉ ex := fun h' => hj ((h.1 j).mp h')
  have h1 := M_single_eq_of_mutationSequenceEquiv hr hσj
  rw [h.2.2.2] at h1
  have h2 : (Pi.single (σ j) 1 : ι → ℤ) ∘ σ = Pi.single j 1 := by
    funext l
    simp [Pi.single_apply, σ.injective.eq_iff]
  rw [h2] at h1
  have h3 := congrFun (M_injective S h1) j
  simp [hσ.symm] at h3

/-! ### Examples -/

/-- The class of the seed of type `A₁` consists of two seeds: the seed and its mutation. -/
theorem seedA₁_mutationSequenceEquiv_iff (T : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))) :
    MutationSequenceEquiv seedA₁ T ↔ T = seedA₁ ∨ seedA₁.IsMutation i₀ T := by
  constructor
  · intro h
    rcases (seedA₁.reachable_iff_of_forall_eq i₀ eq_i₀).mp h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (seedA₁.isMutation_mutate i₀)
  · rintro (rfl | h)
    · exact mutationSequenceEquiv_refl _
    · exact mutationSequenceEquiv_of_isMutation h

/-- The seed of type `A₁` is not related to the seed of its inverse monomials. -/
theorem not_mutationSequenceEquiv_invSeed_seedA₁ :
    ¬ MutationSequenceEquiv seedA₁ (invSeed seedA₁) := fun h =>
  not_mutationEquiv_invSeed_seedA₁ (mutationEquiv_of_mutationSequenceEquiv h)

/-- The seed of the square and its reordering by the exchange of the sides `1` and `2` are
mutation equivalent up to reordering, but no sequence of mutations relates them. -/
theorem exists_mutationEquiv_not_mutationSequenceEquiv :
    ∃ S' : QuantumSeed qHalf
      (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form ΛSquare))
      ({0} : Finset (Fin 5)),
      seedSquare.MutationEquiv S' ∧ ¬ MutationSequenceEquiv seedSquare S' := by
  have hσ : ∀ j : Fin 5, Equiv.swap (1 : Fin 5) 2 j ∈ ({0} : Finset (Fin 5)) ↔
      j ∈ ({0} : Finset (Fin 5)) := by decide
  have h := seedSquare.isReordering_reorder (Equiv.swap 1 2) hσ
  exact ⟨_, mutationEquiv_of_isReordering h,
    not_mutationSequenceEquiv_of_isReordering h (j := 1) (by decide) (by decide)⟩

end QuantumSeed

end Cluster
