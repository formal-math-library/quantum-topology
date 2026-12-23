import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite-dimensional graded vector spaces with a basis

A small model of the linear category of the finite-dimensional vector spaces over a field `E` that
are graded by a set `A`: an object is the list of the degrees of a basis, and a morphism is a matrix
whose entries between basis vectors of different degrees vanish.

## Main definitions

* `ComplementaryLemmas.ArithmeticTheory.GradedSpace E A`: this `E`-linear category.
-/

universe u w

open CategoryTheory

namespace ComplementaryLemmas.ArithmeticTheory

/-- A finite-dimensional graded vector space with a basis: the number of basis vectors and their
degrees. -/
structure GradedSpace (E : Type u) (A : Type w) where
  /-- The number of basis vectors. -/
  dim : ℕ
  /-- The degree of the `i`-th basis vector, for `i < dim`. -/
  deg : ℕ → A

namespace GradedSpace

variable {E : Type u} [Field E] {A : Type w}

/-- The matrices of the morphisms: their entries between vectors of different degrees vanish. -/
def homs (V W : GradedSpace E A) : Submodule E (ℕ → ℕ → E) where
  carrier := {M | ∀ i j, M i j ≠ 0 → i < V.dim ∧ j < W.dim ∧ V.deg i = W.deg j}
  zero_mem' _ _ h := (h rfl).elim
  add_mem' {M N} hM hN i j h := by
    by_cases h' : M i j = 0
    · refine hN i j fun h'' => h ?_
      simp [h', h'']
    · exact hM i j h'
  smul_mem' c M hM i j h := hM i j fun h' => h (by simp [h'])

/-- The matrices of the morphisms. -/
theorem mem_homs {V W : GradedSpace E A} {M : ℕ → ℕ → E} :
    M ∈ homs V W ↔ ∀ i j, M i j ≠ 0 → i < V.dim ∧ j < W.dim ∧ V.deg i = W.deg j :=
  Iff.rfl

/-- The matrix of the identity. -/
def one (V : GradedSpace E A) : homs V V :=
  ⟨fun i j => if i = j ∧ i < V.dim then 1 else 0, fun i j h => by
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨h, h, rfl⟩⟩

/-- The matrix of a composite. -/
def mul {V W X : GradedSpace E A} (M : homs V W) (N : homs W X) : homs V X :=
  ⟨fun i k => ∑ j ∈ Finset.range W.dim, M.1 i j * N.1 j k, fun i k h => by
    obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ := M.2 i j (left_ne_zero_of_mul h)
    have h₂ := N.2 j k (right_ne_zero_of_mul h)
    exact ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩⟩

/-- The entries of a composite. -/
theorem mul_apply {V W X : GradedSpace E A} (M : homs V W) (N : homs W X) (i k : ℕ) :
    (mul M N).1 i k = ∑ j ∈ Finset.range W.dim, M.1 i j * N.1 j k :=
  rfl

instance : Category (GradedSpace E A) where
  Hom V W := homs V W
  id V := one V
  comp M N := mul M N
  id_comp {V W} M := Subtype.ext <| funext fun i => funext fun k => by
    by_cases hi : i < V.dim
    · rw [mul_apply, Finset.sum_eq_single i (fun j _ h => by simp [one, h.symm])
        (fun h => (h (Finset.mem_range.2 hi)).elim)]
      simp [one, hi]
    · have : M.1 i k = 0 := by
        by_contra h
        exact hi (M.2 i k h).1
      rw [this, mul_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [one, hi]
  comp_id {V W} M := Subtype.ext <| funext fun i => funext fun k => by
    by_cases hk : k < W.dim
    · rw [mul_apply, Finset.sum_eq_single k (fun j _ h => by simp [one, h])
        (fun h => (h (Finset.mem_range.2 hk)).elim)]
      simp [one, hk]
    · have : M.1 i k = 0 := by
        by_contra h
        exact hk (M.2 i k h).2.1
      rw [this, mul_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ (j = k ∧ j < W.dim) := fun h => hk (h.1 ▸ h.2)
      simp [one, this]
  assoc {V W X Y} M N L := Subtype.ext <| funext fun i => funext fun l => by
    simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- The entries of the identity. -/
theorem id_apply (V : GradedSpace E A) (i j : ℕ) :
    (𝟙 V : V ⟶ V).1 i j = if i = j ∧ i < V.dim then 1 else 0 :=
  rfl

/-- The entries of a composite of morphisms. -/
theorem comp_apply {V W X : GradedSpace E A} (M : V ⟶ W) (N : W ⟶ X) (i k : ℕ) :
    (M ≫ N).1 i k = ∑ j ∈ Finset.range W.dim, M.1 i j * N.1 j k :=
  rfl

instance : Preadditive (GradedSpace E A) where
  homGroup V W := inferInstanceAs (AddCommGroup (homs V W))
  add_comp V W X M M' N := Subtype.ext <| funext fun i => funext fun k => by
    change ∑ j ∈ Finset.range W.dim, (M.1 i j + M'.1 i j) * N.1 j k = _ + _
    simp only [add_mul, Finset.sum_add_distrib, comp_apply]
  comp_add V W X M N N' := Subtype.ext <| funext fun i => funext fun k => by
    change ∑ j ∈ Finset.range W.dim, M.1 i j * (N.1 j k + N'.1 j k) = _ + _
    simp only [mul_add, Finset.sum_add_distrib, comp_apply]

instance : Linear E (GradedSpace E A) where
  homModule V W := inferInstanceAs (Module E (homs V W))
  smul_comp V W X c M N := Subtype.ext <| funext fun i => funext fun k => by
    change ∑ j ∈ Finset.range W.dim, (c * M.1 i j) * N.1 j k = c * _
    simp only [mul_assoc, Finset.mul_sum, comp_apply]
  comp_smul V W X M c N := Subtype.ext <| funext fun i => funext fun k => by
    change ∑ j ∈ Finset.range W.dim, M.1 i j * (c * N.1 j k) = c * _
    simp only [mul_left_comm _ c, Finset.mul_sum, comp_apply]

end GradedSpace

end ComplementaryLemmas.ArithmeticTheory
