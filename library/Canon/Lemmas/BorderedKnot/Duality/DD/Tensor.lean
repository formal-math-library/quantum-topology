/-
Matrices over the tensor product of two slice algebras.
-/
import Canon.Lemmas.BorderedKnot.CancellationModule
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Type DD structures as matrices

A type DD structure over two slice algebras is a square matrix with entries in their tensor
product.  The differential of the tensor product is a derivation, and an element given by two
states, total weights and exterior generators multiplies by adding these data.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.SliceAlgebra.IsData.elemOf_mul`: products of elements given by data.
* `BorderedKnot.SliceAlgebra.differential_elemOf`: their differential.
-/

open scoped TensorProduct

namespace BorderedKnot

open SliceState

namespace SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The slice algebra over the field with two elements. -/
noncomputable instance : Algebra (ZMod 2) (SliceAlgebra m k S) :=
  Algebra.ofModule smul_mul' mul_smul'

/-- Data of total weights and exterior generators that fit two states. -/
structure IsData (S : Finset ℕ) (x y : IdemState m k) (T : ℕ → ℕ) (J : Finset ℕ) : Prop where
  min_le : ∀ t, |countFrom x.1 t - countFrom y.1 t| + (if t ∈ J then 2 else 0) ≤ T t
  parity : ∀ t, Even ((T t : ℤ) - (countFrom x.1 t - countFrom y.1 t))
  support : ∀ t, t = 0 ∨ m < t → T t = 0
  gens_subset : J ⊆ S ∩ Finset.Icc 1 m

/-- The element between two states with total weights `T` and exterior generators `J`. -/
noncomputable def elemOf (x y : IdemState m k) (T : ℕ → ℕ) (J : Finset ℕ) : SliceAlgebra m k S :=
  ofOption (PureElement.ofData x y (fun t => T t - if t ∈ J then 2 else 0) J)

variable {x y z : IdemState m k} {T T' : ℕ → ℕ} {J J' : Finset ℕ}

/-- The monomial weights of data. -/
theorem IsData.monomial (h : IsData S x y T J) :
    (∀ t, |countFrom x.1 t - countFrom y.1 t| ≤ ((T t - if t ∈ J then 2 else 0 : ℕ) : ℤ)) ∧
      (∀ t, Even (((T t - if t ∈ J then 2 else 0 : ℕ) : ℤ) -
        (countFrom x.1 t - countFrom y.1 t))) ∧
      ∀ t, t = 0 ∨ m < t → (T t - if t ∈ J then 2 else 0) = 0 := by
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => by simp [h.support t ht]⟩
  all_goals have h1 := h.min_le t
  · have := abs_nonneg (countFrom x.1 t - countFrom y.1 t)
    split_ifs at h1 ⊢ <;> omega
  · have h2 := h.parity t
    have := abs_nonneg (countFrom x.1 t - countFrom y.1 t)
    rw [Int.even_iff] at h2 ⊢
    split_ifs at h1 ⊢ <;> omega

/-- Data add up. -/
theorem IsData.add (h : IsData S x y T J) (h' : IsData S y z T' J') :
    IsData S x z (fun t => T t + T' t) (J ∪ J') where
  min_le t := by
    have h1 := h.min_le t
    have h2 := h'.min_le t
    have h3 := abs_sub_le (countFrom x.1 t) (countFrom y.1 t) (countFrom z.1 t)
    push_cast
    by_cases a : t ∈ J <;> by_cases b : t ∈ J' <;> simp [a, b] at h1 h2 ⊢ <;> omega
  parity t := by
    have := (h.parity t).add (h'.parity t)
    rw [Int.even_iff] at this ⊢
    push_cast
    omega
  support t ht := by simp [h.support t ht, h'.support t ht]
  gens_subset := Finset.union_subset h.gens_subset h'.gens_subset

/-- Elements with data multiply by adding them. -/
theorem IsData.elemOf_mul (h : IsData S x y T J) (h' : IsData S y z T' J') :
    (elemOf x y T J * elemOf y z T' J' : SliceAlgebra m k S) =
      if Disjoint J J' then elemOf x z (fun t => T t + T' t) (J ∪ J') else 0 := by
  classical
  simp only [elemOf, ofOption_mul_ofOption]
  set W := fun t => T t - if t ∈ J then 2 else 0
  set W' := fun t => T' t - if t ∈ J' then 2 else 0
  obtain ⟨m1, p1, s1⟩ := h.monomial
  obtain ⟨m2, p2, s2⟩ := h'.monomial
  have key := PureElement.map_bind_mul (PureElement.ofData (S := S) x y W J)
    (PureElement.ofData (S := S) y z W' J')
  rw [PureElement.map_ofData x y W J m1 p1 s1 h.gens_subset,
    PureElement.map_ofData y z W' J' m2 p2 s2 h'.gens_subset] at key
  by_cases hd : Disjoint J J'
  swap
  · rw [if_neg hd, Option.map_eq_none_iff.1 (key.trans ?_)]
    · rfl
    simp only [SlicePure.keep]
    split_ifs <;> simp [SlicePure.mul, hd]
  rw [if_pos hd]
  refine congrArg ofOption (PureElement.option_ext (key.trans ?_))
  obtain ⟨m3, p3, s3⟩ := (h.add h').monomial
  rw [PureElement.map_ofData x z _ (J ∪ J') m3 p3 s3 (h.add h').gens_subset]
  have hW : (fun t => W t + W' t) =
      fun t => T t + T' t - if t ∈ J ∪ J' then 2 else 0 := funext fun t => by
    have h1 := h.min_le t
    have h2 := h'.min_le t
    have := abs_nonneg (countFrom x.1 t - countFrom y.1 t)
    have := abs_nonneg (countFrom y.1 t - countFrom z.1 t)
    have hnot : t ∈ J → t ∉ J' := fun a => Finset.disjoint_left.1 hd a
    simp only [W, W']
    by_cases a : t ∈ J
    · simp [a, hnot a] at h1 h2 ⊢
      omega
    · by_cases b : t ∈ J' <;> simp [a, b] at h1 h2 ⊢
      all_goals omega
  have hcard : ∀ u v : IdemState m k, u.1.card = v.1.card :=
    fun u v => u.card.trans v.card.symm
  simp only [SlicePure.keep]
  by_cases v1 : Vanishes m x.1 y.1 W
  · simp only [v1, if_true, Option.bind_none]
    rw [if_pos]
    exact hW ▸ v1.add_right x.le y.le (hcard x y) m1 m2
  by_cases v2 : Vanishes m y.1 z.1 W'
  · simp only [v1, v2, if_true, if_false, Option.bind_none, Option.bind_some]
    rw [if_pos]
    exact hW ▸ v2.add_left y.le z.le (hcard y z) m1 m2
  simp only [v1, v2, if_false, Option.bind_some, SlicePure.mul, hd, and_self, if_true,
    SlicePure.keep, hW]

/-- The differential of an element with data keeps the total weights. -/
theorem IsData.differential_elemOf (h : IsData S x y T J) :
    (differential (elemOf x y T J) : SliceAlgebra m k S) =
      ∑ j ∈ J, elemOf x y T (J.erase j) := by
  classical
  simp only [elemOf]
  rw [differential_ofOption _ J fun p hp => ?_]
  swap
  · simp only [Option.mem_def, PureElement.ofData] at hp
    split_ifs at hp
    cases hp
    exact subset_rfl
  refine Finset.sum_congr rfl fun j hj => congrArg ofOption (PureElement.option_ext ?_)
  have h' : IsData S x y T (J.erase j) := by
    refine ⟨fun t => ?_, h.parity, h.support, (Finset.erase_subset _ _).trans h.gens_subset⟩
    have h1 := h.min_le t
    by_cases a : t ∈ J.erase j
    · simp [a, Finset.mem_of_mem_erase a] at h1 ⊢
      exact h1
    · simp only [a, if_false] at h1 ⊢
      split_ifs at h1 <;> omega
  obtain ⟨m1, p1, s1⟩ := h.monomial
  obtain ⟨m2, p2, s2⟩ := h'.monomial
  rw [PureElement.map_bind_deriv, PureElement.map_ofData x y _ J m1 p1 s1 h.gens_subset,
    PureElement.map_ofData x y _ _ m2 p2 s2 h'.gens_subset]
  have hW : SlicePure.raise j (fun t => T t - if t ∈ J then 2 else 0) =
      fun t => T t - if t ∈ J.erase j then 2 else 0 := funext fun t => by
    have h1 := h.min_le t
    have := abs_nonneg (countFrom x.1 t - countFrom y.1 t)
    by_cases e : t = j
    · subst e
      simp [SlicePure.raise, hj] at h1 ⊢
      omega
    · by_cases a : t ∈ J <;> simp [SlicePure.raise, Finset.mem_erase, e, a] at h1 ⊢
  simp only [SlicePure.keep, SlicePure.deriv]
  by_cases v : Vanishes m x.1 y.1 fun t => T t - if t ∈ J then 2 else 0
  · simp only [v, if_true, Option.bind_none]
    rw [if_pos]
    rw [← hW]
    rcases v with v | ⟨i, l, hil, hlm, hi, hl, hrun⟩
    · exact Or.inl v
    · refine Or.inr ⟨i, l, hil, hlm, hi, hl, fun t ht ht' => ⟨(hrun t ht ht').1, ?_⟩⟩
      have := (hrun t ht ht').2
      simp only [SlicePure.raise] at this ⊢
      omega
  · simp only [v, if_false, Option.bind_some]
    rw [SlicePure.deriv, if_pos hj]
    simp only [SlicePure.keep, hW]

end SliceAlgebra

namespace DD

open SliceAlgebra

variable {m₂ k₂ m k : ℕ} {S₂ S : Finset ℕ}

/-- The coefficients of a type DD structure. -/
abbrev Tensor (m₂ k₂ : ℕ) (S₂ : Finset ℕ) (m k : ℕ) (S : Finset ℕ) : Type :=
  SliceAlgebra m₂ k₂ S₂ ⊗[ZMod 2] SliceAlgebra m k S

/-- The differential of the tensor product. -/
noncomputable def dTensor : Tensor m₂ k₂ S₂ m k S →ₗ[ZMod 2] Tensor m₂ k₂ S₂ m k S :=
  (differential : SliceAlgebra m₂ k₂ S₂ →ₗ[ZMod 2] _).rTensor _ +
    (differential : SliceAlgebra m k S →ₗ[ZMod 2] _).lTensor _

/-- The differential of an elementary tensor. -/
theorem dTensor_tmul (a : SliceAlgebra m₂ k₂ S₂) (b : SliceAlgebra m k S) :
    dTensor (a ⊗ₜ[ZMod 2] b) = differential a ⊗ₜ b + a ⊗ₜ differential b := by
  simp [dTensor]

end DD

end BorderedKnot
