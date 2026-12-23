import Canon.Lemmas.Cluster.MutationFinite.Basic
import Mathlib.Tactic

/-!
# Acyclic parts and dominant parts of an exchange matrix

The vocabulary of the combinatorial half of the finite type criterion: skew-symmetrizable
matrices, parts of the index set on which the matrix is acyclic or its Cartan counterpart has a
positive vector sent to a positive vector, and mutations confined to a part of the index set.
-/

namespace Cluster.FiniteType

open Matrix

variable {ι : Type*}

/-- The signs of an exchange matrix are skew-symmetric and positive weights make it so. -/
def Symmetrizes (d : ι → ℤ) (B : Matrix ι ι ℤ) : Prop :=
  (∀ i, 0 < d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)

/-- The matrix is acyclic on `S`: some integer rank increases along every arrow within `S`. -/
def AcyclicOn (B : Matrix ι ι ℤ) (S : Finset ι) : Prop :=
  ∃ r : ι → ℤ, ∀ i ∈ S, ∀ j ∈ S, 0 < B i j → r i < r j

/-- The Cartan counterpart of the matrix on `S` sends some positive vector to a positive one. -/
def DominantOn (B : Matrix ι ι ℤ) (S : Finset ι) : Prop :=
  ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧ ∀ i ∈ S, ∑ j ∈ S, |(B i j : ℝ)| * z j < 2 * z i

/-- The two indices are joined by a nonzero entry within `S`. -/
def LinkOn (B : Matrix ι ι ℤ) (S : Finset ι) (i j : ι) : Prop :=
  i ∈ S ∧ j ∈ S ∧ B i j ≠ 0

/-- The two indices are joined by a chain of nonzero entries within `S`. -/
def ConnOn (B : Matrix ι ι ℤ) (S : Finset ι) : ι → ι → Prop :=
  Relation.ReflTransGen (LinkOn B S)

variable {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- A skew-symmetrizable matrix has zero diagonal. -/
theorem Symmetrizes.diag (h : Symmetrizes d B) (i : ι) : B i i = 0 := by
  have := h.2 i i
  have hd := h.1 i
  nlinarith

/-- An entry vanishes exactly when the transposed entry does. -/
theorem Symmetrizes.eq_zero_iff (h : Symmetrizes d B) (i j : ι) : B i j = 0 ↔ B j i = 0 := by
  have h1 := h.2 i j
  have hi := (h.1 i).ne'
  have hj := (h.1 j).ne'
  constructor <;> intro h0 <;> simp_all

/-- An entry is positive exactly when the transposed entry is negative. -/
theorem Symmetrizes.pos_iff (h : Symmetrizes d B) (i j : ι) : 0 < B i j ↔ B j i < 0 := by
  have h1 := h.2 i j
  have hi := h.1 i
  have hj := h.1 j
  constructor <;> intro h0 <;> nlinarith

/-- An entry is nonnegative exactly when the transposed entry is nonpositive. -/
theorem Symmetrizes.nonneg_iff (h : Symmetrizes d B) (i j : ι) : 0 ≤ B i j ↔ B j i ≤ 0 := by
  have := h.pos_iff j i
  omega

/-- Being joined within a smaller part gives being joined within the larger one. -/
theorem ConnOn.mono {S T : Finset ι} (hST : S ⊆ T) {i j : ι} (hij : ConnOn B S i j) :
    ConnOn B T i j := by
  induction hij with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact ih.tail ⟨hST hl.1, hST hl.2.1, hl.2.2⟩

/-- Being joined within `S` depends only on the entries in `S`. -/
theorem ConnOn.congr {B' : Matrix ι ι ℤ} {S : Finset ι}
    (hB : ∀ i ∈ S, ∀ j ∈ S, B' i j = B i j) {i j : ι} (hij : ConnOn B' S i j) :
    ConnOn B S i j := by
  induction hij with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih =>
    exact ih.tail ⟨hl.1, hl.2.1, by rw [← hB _ hl.1 _ hl.2.1]; exact hl.2.2⟩

variable [DecidableEq ι]

/-- Mutation keeps the symmetrizing weights. -/
theorem Symmetrizes.mutate (h : Symmetrizes d B) (k : ι) :
    Symmetrizes d (matrixMutation id B k) := by
  refine ⟨h.1, fun i j => ?_⟩
  by_cases hk : i = k ∨ j = k
  · rw [matrixMutation_of_eq id B k i j hk, matrixMutation_of_eq id B k j i hk.symm]
    linear_combination (-1 : ℤ) * h.2 i j
  · rw [not_or] at hk
    rw [matrixMutation_of_ne id B k i j hk.1 hk.2, matrixMutation_of_ne id B k j i hk.2 hk.1]
    simp only [id]
    have hi := h.1 i
    have hj := h.1 j
    have hkk := h.1 k
    have e := h.2 i j
    have e1 := h.2 i k
    have e2 := h.2 k j
    have a1 : d i * max (B i k) 0 = d k * max (-B k i) 0 := by
      rw [mul_max_of_nonneg _ _ hi.le, mul_max_of_nonneg _ _ hkk.le, e1]
      simp
    have a2 : d j * max (B j k) 0 = d k * max (-B k j) 0 := by
      have e2' := h.2 j k
      rw [mul_max_of_nonneg _ _ hj.le, mul_max_of_nonneg _ _ hkk.le, e2']
      simp
    refine mul_left_cancel₀ hkk.ne' ?_
    linear_combination d k * e + d k * B k j * a1 + d k * B k i * a2
      + d k * max (-B k j) 0 * e1 + d k * max (-B k i) 0 * h.2 j k

/-- A list of mutations keeps the symmetrizing weights. -/
theorem Symmetrizes.mutateList (h : Symmetrizes d B) (ks : List ι) :
    Symmetrizes d (Quiv.mutateList B ks) := by
  induction ks generalizing B with
  | nil => exact h
  | cons k ks ih => exact ih (h.mutate k)

/-- Two lists of mutations in succession. -/
theorem mutateList_append (B : Matrix ι ι ℤ) (ks ls : List ι) :
    Quiv.mutateList B (ks ++ ls) = Quiv.mutateList (Quiv.mutateList B ks) ls :=
  List.foldl_append

/-- A mutation at an index not linked to `i` leaves the entries in the row of `i` alone. -/
theorem mutate_apply_of_unlinked {k i j : ι} (hik : i ≠ k) (h1 : B i k = 0)
    (h2 : j = k → B i j = 0) : matrixMutation id B k i j = B i j := by
  by_cases hj : j = k
  · rw [matrixMutation_of_eq id B k i j (Or.inr hj), h2 hj, neg_zero]
  · rw [matrixMutation_of_ne id B k i j hik hj, h1]
    simp

/-- A mutation at an index not linked to `j` leaves the entries in the column of `j` alone. -/
theorem mutate_apply_of_unlinked' {k i j : ι} (hjk : j ≠ k) (h1 : B k j = 0)
    (h2 : i = k → B i j = 0) : matrixMutation id B k i j = B i j := by
  by_cases hi : i = k
  · rw [matrixMutation_of_eq id B k i j (Or.inl hi), h2 hi, neg_zero]
  · rw [matrixMutation_of_ne id B k i j hi hjk]
    simp [h1]

end Cluster.FiniteType
