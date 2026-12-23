import Canon.Cluster.MutationFinite
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Data.Fintype.Pi

/-!
# Mutation classes of square integer matrices

The vocabulary of the proofs about skew-symmetric matrices of finite mutation class: reachability
by mutations, boundedness of the class, and the containment of a matrix as a principal submatrix
somewhere in the class.
-/

namespace Cluster.Quiv

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The square matrix is skew-symmetric, entry by entry. -/
def Skew {V : Type*} (A : Matrix V V ℤ) : Prop := ∀ i j, A j i = -A i j

/-- The matrix `B` is reached from `A` by finitely many mutations. -/
def Reach (A B : Matrix V V ℤ) : Prop :=
  Relation.ReflTransGen (fun X Y : Matrix V V ℤ => ∃ k : V, Y = matrixMutation id X k) A B

/-- No matrix reached from `A` has an entry of absolute value above `2`. -/
def BoundedTwo (A : Matrix V V ℤ) : Prop := ∀ B, Reach A B → ∀ i j, |B i j| ≤ 2

/-- Some matrix reached from `A` has `C` as the principal submatrix on an injective family of
indices. -/
def Contains (A : Matrix V V ℤ) {W : Type*} (C : Matrix W W ℤ) : Prop :=
  ∃ (B : Matrix V V ℤ) (f : W ↪ V), Reach A B ∧ B.submatrix f f = C

/-- The matrix after the mutations at the listed indices, the first one first. -/
def mutateList (A : Matrix V V ℤ) (ks : List V) : Matrix V V ℤ :=
  ks.foldl (matrixMutation id) A

/-- Every matrix reaches itself. -/
theorem Reach.refl (A : Matrix V V ℤ) : Reach A A := Relation.ReflTransGen.refl

/-- Reachability is transitive. -/
theorem Reach.trans {A B C : Matrix V V ℤ} (h : Reach A B) (h' : Reach B C) : Reach A C :=
  Relation.ReflTransGen.trans h h'

/-- A single mutation is a step of reachability. -/
theorem Reach.step (A : Matrix V V ℤ) (k : V) : Reach A (matrixMutation id A k) :=
  Relation.ReflTransGen.single ⟨k, rfl⟩

/-- Reachability is symmetric, since mutation at an index is an involution. -/
theorem Reach.symm {A B : Matrix V V ℤ} (h : Reach A B) : Reach B A := by
  induction h with
  | refl => exact Reach.refl A
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    refine Reach.trans ?_ ih
    have := Reach.step (matrixMutation id ‹Matrix V V ℤ› k) k
    rwa [matrixMutation_matrixMutation] at this

/-- A list of mutations gives a reachable matrix. -/
theorem reach_mutateList (A : Matrix V V ℤ) (ks : List V) : Reach A (mutateList A ks) := by
  induction ks generalizing A with
  | nil => exact Reach.refl A
  | cons k ks ih => exact (Reach.step A k).trans (ih _)

/-- Every reachable matrix is the result of a list of mutations. -/
theorem Reach.exists_list {A B : Matrix V V ℤ} (h : Reach A B) :
    ∃ ks, mutateList A ks = B := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    obtain ⟨ks, rfl⟩ := ih
    exact ⟨ks ++ [k], by simp [mutateList]⟩

/-- Finiteness of the mutation class passes along reachability. -/
theorem _root_.Cluster.IsMutationFinite.of_reach {A B : Matrix V V ℤ} (h : IsMutationFinite A)
    (hAB : Reach A B) : IsMutationFinite B :=
  h.subset fun _ hC => hAB.trans hC

/-- Boundedness by two passes along reachability. -/
theorem BoundedTwo.of_reach {A B : Matrix V V ℤ} (h : BoundedTwo A) (hAB : Reach A B) :
    BoundedTwo B := fun C hC => h C (hAB.trans hC)

/-- A class with all entries bounded by two is finite. -/
theorem BoundedTwo.isMutationFinite [Finite V] {A : Matrix V V ℤ} (h : BoundedTwo A) :
    IsMutationFinite A := by
  have hfin : (Set.pi Set.univ fun _ : V =>
      Set.pi Set.univ fun _ : V => Set.Icc (-2 : ℤ) 2).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset fun B hB => ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  exact fun i j => abs_le.1 (h B hB i j)

/-- A skew-symmetric matrix has zero diagonal. -/
theorem Skew.diag {V : Type*} {A : Matrix V V ℤ} (h : Skew A) (i : V) : A i i = 0 := by
  have := h i i; omega

/-- A mutation of a skew-symmetric matrix is skew-symmetric. -/
theorem Skew.mutate {A : Matrix V V ℤ} (h : Skew A) (k : V) :
    Skew (matrixMutation id A k) := by
  intro i j
  by_cases hk : i = k ∨ j = k
  · rw [matrixMutation_of_eq id A k j i hk.symm, matrixMutation_of_eq id A k i j hk, h i j]
  · rw [not_or] at hk
    rw [matrixMutation_of_ne id A k j i hk.2 hk.1, matrixMutation_of_ne id A k i j hk.1 hk.2]
    simp only [id, h i j, h k j, h i k, neg_neg]
    ring

/-- Skew-symmetry passes along reachability. -/
theorem Skew.of_reach {A B : Matrix V V ℤ} (h : Skew A) (hAB : Reach A B) : Skew B := by
  induction hAB with
  | refl => exact h
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    exact ih.mutate k

/-- A mutation at a chosen index commutes with the passage to a principal submatrix. -/
theorem submatrix_matrixMutation (f : W ↪ V) (A : Matrix V V ℤ) (k : W) :
    (matrixMutation id A (f k)).submatrix f f = matrixMutation id (A.submatrix f f) k := by
  ext i j
  by_cases hk : i = k ∨ j = k
  · rw [Matrix.submatrix_apply, matrixMutation_of_eq id A _ _ _ (hk.imp (congrArg f) (congrArg f)),
      matrixMutation_of_eq id _ k i j hk]
    rfl
  · rw [not_or] at hk
    rw [Matrix.submatrix_apply,
      matrixMutation_of_ne id A _ _ _ (fun h => hk.1 (f.injective h))
        (fun h => hk.2 (f.injective h)),
      matrixMutation_of_ne id _ k i j hk.1 hk.2]
    rfl

/-- Mutations of a principal submatrix lift to the whole matrix. -/
theorem Reach.lift (f : W ↪ V) {A : Matrix V V ℤ} {C : Matrix W W ℤ}
    (h : Reach (A.submatrix f f) C) : ∃ B, Reach A B ∧ B.submatrix f f = C := by
  induction h with
  | refl => exact ⟨A, Reach.refl A, rfl⟩
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    obtain ⟨B, hB, rfl⟩ := ih
    exact ⟨_, hB.trans (Reach.step B (f k)), submatrix_matrixMutation f B k⟩

/-- A principal submatrix of a matrix of bounded class has bounded class. -/
theorem BoundedTwo.submatrix {A : Matrix V V ℤ} (h : BoundedTwo A) (f : W ↪ V) :
    BoundedTwo (A.submatrix f f) := by
  intro C hC i j
  obtain ⟨B, hB, rfl⟩ := hC.lift f
  exact h B hB (f i) (f j)

/-- A principal submatrix of a matrix of finite class has finite class. -/
theorem _root_.Cluster.IsMutationFinite.submatrix {A : Matrix V V ℤ} (h : IsMutationFinite A)
    (f : W ↪ V) :
    IsMutationFinite (A.submatrix f f) := by
  refine (h.image fun B => B.submatrix f f).subset fun C hC => ?_
  obtain ⟨B, hB, rfl⟩ := Reach.lift f hC
  exact ⟨B, hB, rfl⟩

/-- Mutations commute with a bijective relabelling of the indices. -/
theorem Reach.reindex (e : V ≃ W) {A B : Matrix V V ℤ} (h : Reach A B) :
    Reach (Matrix.reindex e e A) (Matrix.reindex e e B) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    rw [← matrixMutation_reindex e]
    exact ih.trans (Reach.step _ (e k))

/-- Containment in the class only depends on the class. -/
theorem Contains.of_reach {A B : Matrix V V ℤ} {U : Type*} {C : Matrix U U ℤ}
    (h : Contains B C) (hAB : Reach A B) : Contains A C := by
  obtain ⟨B', f, hB', hC⟩ := h
  exact ⟨B', f, hAB.trans hB', hC⟩

/-- Containment in a principal submatrix gives containment in the whole matrix. -/
theorem Contains.of_submatrix {A : Matrix V V ℤ} (f : W ↪ V) {U : Type*} {C : Matrix U U ℤ}
    (h : Contains (A.submatrix f f) C) : Contains A C := by
  obtain ⟨B', g, hB', rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := hB'.lift f
  exact ⟨B, g.trans f, hB, rfl⟩

/-- Containment is transitive. -/
theorem Contains.trans {U : Type*} [DecidableEq U] {A : Matrix V V ℤ} {C : Matrix W W ℤ}
    {D : Matrix U U ℤ} (h : Contains A C) (h' : Contains C D) : Contains A D := by
  obtain ⟨B, f, hB, rfl⟩ := h
  exact (Contains.of_submatrix f h').of_reach hB

end Cluster.Quiv
