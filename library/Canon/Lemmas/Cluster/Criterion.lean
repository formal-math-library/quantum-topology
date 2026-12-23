import Canon.Lemmas.Cluster.Isolated

/-!
# Muller's criterion for the equality of a quantum cluster algebra with its upper cluster algebra

A class of exchange types is given such that every non-zero matrix of the class can be mutated
to a matrix with a source or a sink `i` and a neighbour `j` for which the matrices with the row
and column of `i`, respectively of `j`, removed are again in the class. Then every quantum seed
whose principal part has an exchange type of the class has its quantum upper cluster algebra
inside its quantum cluster algebra. The proof is an induction on the number of exchangeable
indices: isolated seeds form the base, and the step freezes `i` and `j` in turn.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

universe u

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The principal part of the exchange matrix of a mutated seed is the mutation of the
principal part. -/
theorem submatrix_mutate (S : QuantumSeed v F ex) (i : ex) :
    (S.mutate i).B.submatrix (fun j : ex => (j : ι)) id =
      matrixMutation id (S.B.submatrix (fun j : ex => (j : ι)) id) i := by
  ext j l
  change matrixMutation _ S.B i j l =
    matrixMutation id (S.B.submatrix (fun j : ex => (j : ι)) id) i j l
  by_cases hc : j = i ∨ l = i
  · rw [S.matrixMutation_apply_of_eq i j l (hc.imp (congrArg _) id),
      matrixMutation_of_eq id _ i j l hc]
    rfl
  · rw [not_or] at hc
    rw [S.matrixMutation_apply_of_ne i j l (fun h => hc.1 (Subtype.ext h)) hc.2,
      matrixMutation_of_ne id _ i j l hc.1 hc.2]
    rfl

/-- A chain of mutations of the principal part of the exchange matrix of a seed is followed by
a chain of mutations of the seed. -/
theorem exists_reachable_of_reflTransGen (S : QuantumSeed v F ex) {A' : Matrix ex ex ℤ}
    (h : Relation.ReflTransGen (fun X Y : Matrix ex ex ℤ => ∃ i : ex, Y = matrixMutation id X i)
      (S.B.submatrix (fun j : ex => (j : ι)) id) A') :
    ∃ S', Reachable S S' ∧ S'.B.submatrix (fun j : ex => (j : ι)) id = A' := by
  induction h with
  | refl => exact ⟨S, Reachable.refl S, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    obtain ⟨S₁, hS₁, rfl⟩ := ih
    exact ⟨S₁.mutate i, hS₁.trans (S₁.isMutation_mutate i).reachable, S₁.submatrix_mutate i⟩

/-- A chain of mutations of a seed gives a chain of mutations of the principal part of its
exchange matrix. -/
theorem Reachable.reflTransGen_submatrix {S S' : QuantumSeed v F ex} (h : Reachable S S') :
    Relation.ReflTransGen (fun X Y : Matrix ex ex ℤ => ∃ i : ex, Y = matrixMutation id X i)
      (S.B.submatrix (fun j : ex => (j : ι)) id) (S'.B.submatrix (fun j : ex => (j : ι)) id) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    obtain rfl := hi.eq_mutate
    exact ih.tail ⟨i, submatrix_mutate _ i⟩

/-- The principal part of the exchange matrix of a reordered seed is a relabelling of the
principal part of the exchange matrix of the seed. -/
theorem IsReordering.reindex_submatrix {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : IsReordering σ S S') :
    Matrix.reindex (σ.subtypeEquiv fun a => (h.1 a).symm) (σ.subtypeEquiv fun a => (h.1 a).symm)
      (S.B.submatrix (fun j : ex => (j : ι)) id) = S'.B.submatrix (fun j : ex => (j : ι)) id := by
  ext a b
  have h1 := h.2.1 ((σ.subtypeEquiv fun a => (h.1 a).symm).symm a : ex)
    ((σ.subtypeEquiv fun a => (h.1 a).symm).symm b) b (by simp)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
  rw [← h1]
  simp

/-- Mutation equivalent seeds have the same exchange type: the principal parts of their
exchange matrices are related by a relabelling and mutations. -/
theorem MutationEquiv.sameExchangeType {S S' : QuantumSeed v F ex} (h : MutationEquiv S S') :
    SameExchangeType (principalPart S.B) (principalPart S'.B) := by
  obtain ⟨T, σ, hr, hσ⟩ := mutationEquiv_iff.mp h
  refine ⟨σ.subtypeEquiv fun a => (hσ.1 a).symm, ?_⟩
  have h1 := reflTransGen_matrixMutation_reindex (σ.subtypeEquiv fun a => (hσ.1 a).symm)
    hr.reflTransGen_submatrix
  rw [hσ.reindex_submatrix] at h1
  exact h1

/-- Every matrix with the exchange type of the principal part of the exchange matrix of a seed
is the principal part of the exchange matrix of a mutation equivalent seed. -/
theorem exists_mutationEquiv_of_sameExchangeType (S : QuantumSeed v F ex) {A' : Matrix ex ex ℤ}
    (h : SameExchangeType (principalPart S.B) A') :
    ∃ S' : QuantumSeed v F ex, MutationEquiv S S' ∧ principalPart S'.B = A' := by
  obtain ⟨e, he⟩ := h
  have hσ : ∀ j, Equiv.Perm.ofSubtype e j ∈ ex ↔ j ∈ ex := by
    intro j
    by_cases hj : j ∈ ex
    · rw [Equiv.Perm.ofSubtype_apply_of_mem e hj]
      exact ⟨fun _ => hj, fun _ => (e ⟨j, hj⟩).2⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem e hj]
  have h1 : Matrix.reindex e e (principalPart S.B) =
      (S.reorder (Equiv.Perm.ofSubtype e) hσ).B.submatrix (fun j : ex => (j : ι)) id := by
    have h2 := (S.isReordering_reorder (Equiv.Perm.ofSubtype e) hσ).reindex_submatrix
    rw [← h2]
    have h3 : (Equiv.Perm.ofSubtype e).subtypeEquiv (fun a => (hσ a).symm) = e := by
      ext a
      simp
    rw [h3]
    rfl
  rw [h1] at he
  obtain ⟨S', hS', hpp⟩ :=
    (S.reorder (Equiv.Perm.ofSubtype e) hσ).exists_reachable_of_reflTransGen he
  have h4 : MutationEquiv S (S.reorder (Equiv.Perm.ofSubtype e) hσ) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨_, S.isReordering_reorder _ hσ⟩)
  exact ⟨S', h4.trans _ _ _ hS'.mutationEquiv, hpp⟩

/-- The matrices with the exchange type of the principal part of the exchange matrix of a seed
are exactly the principal parts of the exchange matrices of the mutation equivalent seeds. -/
theorem exists_mutationEquiv_iff_sameExchangeType (S : QuantumSeed v F ex)
    (A' : Matrix ex ex ℤ) :
    (∃ S' : QuantumSeed v F ex, MutationEquiv S S' ∧ principalPart S'.B = A') ↔
      SameExchangeType (principalPart S.B) A' := by
  refine ⟨?_, S.exists_mutationEquiv_of_sameExchangeType⟩
  rintro ⟨S', hS', rfl⟩
  exact hS'.sameExchangeType

/-- Freezing an exchangeable index removes its row and column from the principal part: if the
principal part is a relabelling of a matrix `A'`, the frozen principal part has the exchange
type of `A'` with a row and a column removed. -/
theorem sameExchangeType_submatrix_freeze (S : QuantumSeed v F ex) {m : Type*} [DecidableEq m]
    (e : ex ≃ m) (A' : Matrix m m ℤ) (hB : ∀ a b : ex, S.B a b = A' (e a) (e b)) (i : m) :
    SameExchangeType (A'.submatrix (fun l : {l : m // l ≠ i} => (l : m)) (fun l => (l : m)))
      ((S.freeze (ex.erase (e.symm i : ι)) (Finset.erase_subset _ _)).B.submatrix
        (fun j : (ex.erase (e.symm i : ι) : Finset ι) => (j : ι)) id) := by
  let φ : {l : m // l ≠ i} ≃ (ex.erase (e.symm i : ι) : Finset ι) :=
    { toFun := fun l => ⟨(e.symm l.1 : ι), Finset.mem_erase.mpr
        ⟨fun h => l.2 (e.symm.injective (Subtype.ext h)), (e.symm l.1).2⟩⟩
      invFun := fun a => ⟨e ⟨a, Finset.mem_of_mem_erase a.2⟩, fun h =>
        Finset.ne_of_mem_erase a.2 (congrArg Subtype.val (e.eq_symm_apply.mpr h))⟩
      left_inv := fun l => by simp
      right_inv := fun a => by simp }
  refine ⟨φ, ?_⟩
  have h1 : Matrix.reindex φ φ
      (A'.submatrix (fun l : {l : m // l ≠ i} => (l : m)) (fun l => (l : m))) =
      (S.freeze (ex.erase (e.symm i : ι)) (Finset.erase_subset _ _)).B.submatrix
        (fun j : (ex.erase (e.symm i : ι) : Finset ι) => (j : ι)) id := by
    ext a b
    exact (hB ⟨a, Finset.mem_of_mem_erase a.2⟩ ⟨b, Finset.mem_of_mem_erase b.2⟩).symm
  rw [h1]

/-- Muller's criterion, the inclusion of the quantum upper cluster algebra in the quantum
cluster algebra: by induction on the number of exchangeable indices. -/
theorem upperClusterAlgebra_le_clusterAlgebra_of_criterion
    (P : ∀ (n : Type u) [Fintype n] [DecidableEq n], Matrix n n ℤ → Prop)
    (hP : ∀ (n : Type u) [Fintype n] [DecidableEq n] (A : Matrix n n ℤ), P n A → A ≠ 0 →
      ∃ (m : Type u) (_ : Fintype m) (_ : DecidableEq m) (A' : Matrix m m ℤ) (i j : m),
        SameExchangeType A A' ∧ A' i j ≠ 0 ∧
        ((∀ l, 0 ≤ A' l i) ∨ (∀ l, A' l i ≤ 0)) ∧
        P {l // l ≠ i} (A'.submatrix (fun l => (l : m)) (fun l => (l : m))) ∧
        P {l // l ≠ j} (A'.submatrix (fun l => (l : m)) (fun l => (l : m)))) :
    ∀ (N : ℕ) (ex : Finset ι) (S : QuantumSeed v F ex), ex.card = N →
      ∀ (n : Type u) [Fintype n] [DecidableEq n] (A : Matrix n n ℤ), P n A →
        SameExchangeType A (S.B.submatrix (fun i : ex => (i : ι)) id) →
        S.upperClusterAlgebra ≤ S.clusterAlgebra := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ex S hcard n _ _ A hA hS
    by_cases hA0 : A = 0
    · have hpp := hS.eq_zero hA0
      exact S.upperClusterAlgebra_le_clusterAlgebra_of_isolated fun l j =>
        congrFun (congrFun hpp l) j
    · obtain ⟨m, _, _, A', i, j, hAA', hij, hsink, hPi, hPj⟩ := hP n A hA hA0
      obtain ⟨e, he⟩ := hS.symm.trans hAA'
      have h1 := reflTransGen_matrixMutation_reindex e.symm he
      have h2 : Matrix.reindex e.symm e.symm
          (Matrix.reindex e e (S.B.submatrix (fun i : ex => (i : ι)) id)) =
          S.B.submatrix (fun i : ex => (i : ι)) id := by
        ext a b
        simp
      rw [h2] at h1
      obtain ⟨S', hS', hpp'⟩ := S.exists_reachable_of_reflTransGen h1
      have hB : ∀ a b : ex, S'.B a b = A' (e a) (e b) := fun a b =>
        congrFun (congrFun hpp' a) b
      rw [hS'.mutationEquiv.upperClusterAlgebra_eq, hS'.mutationEquiv.clusterAlgebra_eq]
      intro x hx
      have hxi := S'.upperClusterAlgebra_le_freeze (ex.erase (e.symm i : ι))
        (Finset.erase_subset _ _) hx
      have hxj := S'.upperClusterAlgebra_le_freeze (ex.erase (e.symm j : ι))
        (Finset.erase_subset _ _) hx
      have hAi := ih (ex.erase (e.symm i : ι)).card
        (by rw [← hcard]; exact Finset.card_erase_lt_of_mem (e.symm i).2)
        (ex.erase (e.symm i : ι)) (S'.freeze _ (Finset.erase_subset _ _)) rfl
        {l // l ≠ i} _ hPi (S'.sameExchangeType_submatrix_freeze e A' hB i)
      have hAj := ih (ex.erase (e.symm j : ι)).card
        (by rw [← hcard]; exact Finset.card_erase_lt_of_mem (e.symm j).2)
        (ex.erase (e.symm j : ι)) (S'.freeze _ (Finset.erase_subset _ _)) rfl
        {l // l ≠ j} _ hPj (S'.sameExchangeType_submatrix_freeze e A' hB j)
      obtain ⟨a, ha⟩ := S'.exists_pow_mul_mem_clusterAlgebra_of_mem_freeze _ (hAi hxi)
      obtain ⟨b, hb⟩ := S'.exists_pow_mul_mem_clusterAlgebra_of_mem_freeze _ (hAj hxj)
      have hij' : S'.B (e.symm j) (e.symm i) ≠ 0 := by
        have h3 : S'.B (e.symm i) (e.symm j) ≠ 0 := by
          rw [hB]
          simpa using hij
        rw [S'.principal_skew] at h3
        simpa using h3
      have hsink' : (∀ l : ex, 0 ≤ S'.B l (e.symm i)) ∨ (∀ l : ex, S'.B l (e.symm i) ≤ 0) := by
        rcases hsink with hs | hs
        · refine Or.inl fun l => ?_
          rw [hB]
          simpa using hs (e l)
        · refine Or.inr fun l => ?_
          rw [hB]
          simpa using hs (e l)
      obtain ⟨u, hu, w, hw, huw⟩ :=
        S'.exists_mul_add_mul_eq_one_of_sink (e.symm i) (e.symm j) hij' hsink'
      have hXi : S'.M (Pi.single ((e.symm i : ex) : ι) 1) ∈ S'.clusterAlgebra :=
        S'.M_mem_clusterAlgebra fun l _ => by
          by_cases hl : l = (e.symm i : ex)
          · simp [hl]
          · simp [hl]
      have hXj : S'.M (Pi.single ((e.symm j : ex) : ι) 1) ∈ S'.clusterAlgebra :=
        S'.M_mem_clusterAlgebra fun l _ => by
          by_cases hl : l = (e.symm j : ex)
          · simp [hl]
          · simp [hl]
      exact mem_of_pow_mul_mem S'.clusterAlgebra hu hw hXi hXj (S'.M_comm _ _) huw ha hb

/-- Muller's criterion for the equality of a quantum cluster algebra with its upper cluster
algebra, given the quantum Laurent phenomenon. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_criterion_of_le
    (hL : ∀ (ex' : Finset ι) (S' : QuantumSeed v F ex'),
      S'.clusterAlgebra ≤ S'.upperClusterAlgebra)
    (P : ∀ (n : Type u) [Fintype n] [DecidableEq n], Matrix n n ℤ → Prop)
    (hP : ∀ (n : Type u) [Fintype n] [DecidableEq n] (A : Matrix n n ℤ), P n A → A ≠ 0 →
      ∃ (m : Type u) (_ : Fintype m) (_ : DecidableEq m) (A' : Matrix m m ℤ) (i j : m),
        SameExchangeType A A' ∧ A' i j ≠ 0 ∧
        ((∀ l, 0 ≤ A' l i) ∨ (∀ l, A' l i ≤ 0)) ∧
        P {l // l ≠ i} (A'.submatrix (fun l => (l : m)) (fun l => (l : m))) ∧
        P {l // l ≠ j} (A'.submatrix (fun l => (l : m)) (fun l => (l : m))))
    {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (hA : P n A)
    (S : QuantumSeed v F ex)
    (hS : SameExchangeType A (S.B.submatrix (fun i : ex => (i : ι)) id)) :
    S.clusterAlgebra = S.upperClusterAlgebra :=
  le_antisymm (hL ex S)
    (upperClusterAlgebra_le_clusterAlgebra_of_criterion P hP ex.card ex S rfl n A hA hS)

end QuantumSeed

end Cluster
