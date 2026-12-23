/-
Taylor sequences of functionals as formal functions on the graded space of the fields.
-/
import Canon.Lemmas.FieldTheory.BV.FormalFunctions.Shuffles
import Canon.Lemmas.FieldTheory.BV.FunctionProduct
import Canon.Lemmas.FieldTheory.BVBFV.Product

/-!
# Functionals as formal functions on the fields

A Taylor sequence of functionals has values on finite lists of homogeneous smooth fields.  With the
sign of the opposite order these are the coefficients of a formal function on the graded space of
the fields, and the product of Taylor sequences is the product of formal functions.

## Main definitions

* `BVTheory.fieldSpace`: the graded space of the smooth fields.
* `BVTheory.fieldFunction`: the formal function of a Taylor sequence.

## Main results

* `BVTheory.fieldFunction_jetMul`: products.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Finset
open BVBFV (GradedSpace)
open QuantisationTheory.BVBFV (partList partItems partPositions)

noncomputable section

universe u

namespace BVTheory

section Sign

variable {W : GradedSpace}

/-- The sign of putting homogeneous vectors in the opposite order. -/
def reversalSign : List W.Point → ℝ
  | [] => 1
  | x :: l => BVBFV.koszulSign ℝ (W.degree x.1) (W.listDegree l) * reversalSign l

/-- The sign for a concatenation. -/
theorem reversalSign_append (l l' : List W.Point) : reversalSign (l ++ l') =
    reversalSign l * reversalSign l' * BVBFV.koszulSign ℝ (W.listDegree l) (W.listDegree l') := by
  induction l with
  | nil => simp [reversalSign, GradedSpace.listDegree]
  | cons x l ih =>
    rw [List.cons_append, reversalSign, reversalSign, ih, BVBFV.listDegree_append,
      BVBFV.listDegree_cons, BVBFV.koszulSign_add_left, BVBFV.koszulSign_add_right]
    ring

/-- The sign does not depend on the order. -/
theorem reversalSign_perm {l l' : List W.Point} (h : l.Perm l') :
    reversalSign l = reversalSign l' := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [reversalSign, reversalSign, ih, GradedSpace.listDegree, (h.map _).sum_eq]
    rfl
  | swap x y l =>
    simp only [reversalSign, BVBFV.listDegree_cons, BVBFV.koszulSign_add_right]
    rw [BVBFV.koszulSign_comm (W.degree x.1) (W.degree y.1)]
    ring
  | trans _ _ h1 h2 => exact h1.trans h2

end Sign

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

variable (E : FieldBundle n M) in
/-- The smooth fields with components of degree `p` alone. -/
def fieldsOfDegree (p : ℤ) : Submodule ℝ (M → Fin E.size → ℝ) where
  carrier := {φ | ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ ∧ E.projectField φ = φ ∧
    ∀ x a, E.degree a ≠ p → φ x a = 0}
  add_mem' := by
    rintro φ ψ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨h1.add k1, funext fun x => ?_, fun x a ha => ?_⟩
    · exact (Matrix.mulVec_add _ _ _).trans (congrArg₂ (· + ·) (congrFun h2 x) (congrFun k2 x))
    · rw [Pi.add_apply, Pi.add_apply, h3 x a ha, k3 x a ha, add_zero]
  zero_mem' := ⟨contMDiff_const, funext fun x => Matrix.mulVec_zero _, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c φ ⟨h1, h2, h3⟩
    refine ⟨contMDiff_pi_space.2 fun a => contMDiff_const.mul (contMDiff_pi_space.1 h1 a),
      funext fun x => ?_, fun x a ha => ?_⟩
    · exact (Matrix.mulVec_smul _ _ _).trans (congrArg (c • ·) (congrFun h2 x))
    · rw [Pi.smul_apply, Pi.smul_apply, h3 x a ha, smul_zero]

variable (E : FieldBundle n M) in
/-- The graded space of the smooth fields: a part for every degree, whose coordinates have the
opposite degree. -/
def fieldSpace : GradedSpace.{u} where
  Index := ULift ℤ
  space p := fieldsOfDegree E p.down
  degree p := -p.down

variable {E : FieldBundle n M} {k l : ℕ}

/-- A homogeneous vector of the graded space of fields, as a field. -/
def toField (φ : (fieldSpace E).Point) : M → Fin E.size → ℝ :=
  φ.2.1

/-- The tensor product of fields. -/
def fieldProduct (φ : Fin k → (fieldSpace E).Point) : Kernel E k :=
  fun x α => ∏ i, toField (φ i) (x i) (α i)

/-- The **formal function of a Taylor sequence** on the graded space of the fields: on
`[φ₁, …, φₖ]` it is the value on `φ₁ ⊗ ⋯ ⊗ φₖ`, with the sign of the opposite order. -/
def fieldFunction (A : Jet E) (l : List (fieldSpace E).Point) : ℝ :=
  reversalSign l * A l.length (fieldProduct l.get)

/-- The value on a numbered list. -/
theorem fieldFunction_ofFn (A : Jet E) (φ : Fin k → (fieldSpace E).Point) :
    fieldFunction A (List.ofFn φ) = reversalSign (List.ofFn φ) * A k (fieldProduct φ) := by
  have h (l : List (fieldSpace E).Point) {k : ℕ} (hk : k = l.length) :
      A l.length (fieldProduct l.get) = A k (fieldProduct fun i => l.get (Fin.cast hk i)) := by
    subst hk
    rfl
  rw [fieldFunction, h _ (List.length_ofFn (f := φ)).symm]
  refine congrArg (fun ψ => _ * A k (fieldProduct ψ)) (funext fun i => ?_)
  simp

/-- Tensor products of smooth fields are smooth. -/
theorem isSmoothKernel_fieldProduct (φ : Fin k → (fieldSpace E).Point) :
    IsSmoothKernel (fieldProduct φ) :=
  contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun i _ =>
    (contMDiff_pi_space.1 (φ i).2.2.1 (α i)).comp (contMDiff_pow_apply i)

/-- Permuted factors of a tensor product of fields. -/
theorem reindex_fieldProduct (φ : Fin k → (fieldSpace E).Point) (π : Equiv.Perm (Fin k)) :
    reindex π (fieldProduct φ) = (∏ i, ∏ j, if i < j ∧ π j < π i then
      (-1 : ℝ) ^ ((fieldSpace E).degree (φ i).1 * (fieldSpace E).degree (φ j).1) else 1) •
        fieldProduct (φ ∘ π.symm) := by
  funext x α
  have h0 : ∏ i, toField ((φ ∘ π.symm) i) (x i) (α i) = ∏ i, toField (φ i) (x (π i)) (α (π i)) :=
    (Equiv.prod_comp π _).symm.trans (by simp)
  rw [reindex, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, fieldProduct, fieldProduct, h0]
  by_cases h : ∃ i, toField (φ i) (x (π i)) (α (π i)) = 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (f := fun i => toField (φ i) (x (π i)) (α (π i))) (mem_univ i) hi]
    simp only [mul_zero]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ i) hi)
  · have h1 (i : Fin k) : E.degree (α (π i)) = (φ i).1.down := by
      by_contra h2
      exact h ⟨i, (φ i).2.2.2.2 _ _ h2⟩
    refine congrArg (· * _) (prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_)
    rw [h1, h1, ← neg_mul_neg]
    rfl

/-- The degree of the letters of a tensor product of fields. -/
theorem wordDegree_of_fieldProduct_ne_zero {φ : Fin k → (fieldSpace E).Point} {x : Fin k → M}
    {α : Fin k → Fin E.size} (h : fieldProduct φ x α ≠ 0) :
    E.wordDegree α = -(fieldSpace E).listDegree (List.ofFn φ) := by
  have h1 (i : Fin k) : E.degree (α i) = (φ i).1.down := by
    by_contra h2
    exact h (Finset.prod_eq_zero (mem_univ i) ((φ i).2.2.2.2 _ _ h2))
  rw [GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => (h1 i).trans (neg_neg _).symm

/-- The tensor product of two functionals on a tensor product of fields. -/
theorem tensor_fieldProduct {F : Functional E k} {G : Functional E l} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    (φ : Fin (k + l) → (fieldSpace E).Point) (r : ℝ) :
    tensor F G (r • fieldProduct φ) = r * BVBFV.koszulSign ℝ
      ((fieldSpace E).listDegree (List.ofFn fun i => φ (Fin.castAdd l i)))
      ((fieldSpace E).listDegree (List.ofFn fun i => φ (Fin.natAdd k i))) *
        (F (fieldProduct fun i => φ (Fin.castAdd l i)) *
          G (fieldProduct fun i => φ (Fin.natAdd k i))) := by
  set φ₁ := fun i => φ (Fin.castAdd l i)
  set φ₂ := fun i => φ (Fin.natAdd k i)
  set c := BVBFV.koszulSign ℝ ((fieldSpace E).listDegree (List.ofFn φ₁))
    ((fieldSpace E).listDegree (List.ofFn φ₂))
  have hs (x : Fin k → M) (α : Fin k → Fin E.size) :
      tensorSlice x α (r • fieldProduct φ) = (r * c * fieldProduct φ₁ x α) • fieldProduct φ₂ := by
    funext y β
    have h1 : fieldProduct φ (Fin.append x y) (Fin.append α β) =
        fieldProduct φ₁ x α * fieldProduct φ₂ y β := by
      simp only [fieldProduct, Fin.prod_univ_add, Fin.append_left, Fin.append_right, φ₁, φ₂]
    simp only [tensorSlice, Pi.smul_apply, smul_eq_mul, h1]
    by_cases h2 : fieldProduct φ₁ x α = 0
    · simp [h2]
    by_cases h3 : fieldProduct φ₂ y β = 0
    · simp [h3]
    rw [wordDegree_of_fieldProduct_ne_zero h2, wordDegree_of_fieldProduct_ne_zero h3, neg_mul_neg,
      ← Int.cast_negOnePow]
    simp only [c, BVBFV.koszulSign]
    ring
  rw [tensor_apply]
  simp only [hs, hG.map_smul _ _ ((isAdmissible_iff hGc).2 (isSmoothKernel_fieldProduct φ₂))]
  have h4 : (fun x α => r * c * fieldProduct φ₁ x α * G (fieldProduct φ₂)) =
      (r * c * G (fieldProduct φ₂)) • fieldProduct φ₁ :=
    funext fun x => funext fun α => mul_right_comm _ _ _
  rw [h4, hF.map_smul _ _ ((isAdmissible_iff hFc).2 (isSmoothKernel_fieldProduct φ₁))]
  ring

/-- **The product of Taylor sequences is the product of formal functions** of the fields. -/
theorem fieldFunction_jetMul {A B : Jet E}
    (hA : ∀ k, IsDistribution (A k) ∧ IsCompact (distSupport (A k)))
    (hB : ∀ k, IsDistribution (B k) ∧ IsCompact (distSupport (B k))) :
    fieldFunction (jetMul A B) = BVBFV.mul (fieldFunction A) (fieldFunction B) := by
  funext l
  rw [BVBFV.mul, QuantisationTheory.BVBFV.sum_splits_eq_sum_parts l
    fun S T => fieldFunction A S * fieldFunction B T, ← sum_antidiagonal_partOf, fieldFunction,
    jetMul, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨⟨a, b⟩, hp⟩ := p
  have h : a + b = l.length := mem_antidiagonal.1 hp
  rw [castFunctional, shuffleProduct, mul_sum]
  refine sum_congr rfl fun π hπ => ?_
  let φ : Fin (a + b) → (fieldSpace E).Point := fun i => l.get (Fin.cast h i)
  have hφ : castKernel h.symm (fieldProduct l.get) = fieldProduct φ := by
    funext x α
    exact Fintype.prod_equiv (finCongr h.symm) _ _ fun i => rfl
  have hmono : StrictMono (π.symm ∘ Fin.castAdd b) ∧ StrictMono (π.symm ∘ Fin.natAdd a) := by
    simpa [shuffles] using hπ
  have h0 : partPositions (partOf h π) false =
      List.ofFn fun j => Fin.cast h (π.symm (Fin.castAdd b j)) :=
    partPositions_eq_ofFn (fun i j hij => hmono.1 hij) fun i => partOf_eq_false_iff
  have h1 : partPositions (partOf h π) true =
      List.ofFn fun j => Fin.cast h (π.symm (Fin.natAdd a j)) :=
    partPositions_eq_ofFn (fun i j hij => hmono.2 hij) fun i => partOf_eq_true_iff
  have hsign := prod_inversions_shuffle hπ fun i => (fieldSpace E).degree (φ i).1
  rw [partList, partList, partItems, partItems, h0, h1, List.map_ofFn, List.map_ofFn,
    List.map_ofFn, List.map_ofFn]
  refine (congrArg (fun s => _ * tensor (A a) (B b) (reindex π s)) hφ).trans ?_
  rw [reindex_fieldProduct, tensor_fieldProduct (hA a).1 (hA a).2 (hB b).1 (hB b).2, hsign,
    fieldFunction_ofFn, fieldFunction_ofFn]
  have h2 : reversalSign l = reversalSign
      ((List.ofFn fun i => φ (π.symm (Fin.castAdd b i))) ++
        List.ofFn fun i => φ (π.symm (Fin.natAdd a i))) := by
    refine reversalSign_perm ?_
    rw [← List.ofFn_fin_append, show Fin.append (fun i => φ (π.symm (Fin.castAdd b i)))
      (fun i => φ (π.symm (Fin.natAdd a i))) = φ ∘ π.symm from
        funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i]
    refine List.Perm.trans ?_ (Equiv.Perm.ofFn_comp_perm π.symm φ).symm
    rw [show List.ofFn φ = l from (List.ofFn_congr h.symm l.get).symm.trans l.ofFn_get]
  rw [h2, reversalSign_append]
  have h3 (s t x u v : ℝ) {c : ℝ} (hc : c * c = 1) :
      s * t * c * (x * c * (u * v)) = x * (s * u * (t * v)) := by
    linear_combination s * t * x * u * v * hc
  exact h3 _ _ _ _ _ (BVBFV.koszulSign_mul_self _ _)

end BVTheory
