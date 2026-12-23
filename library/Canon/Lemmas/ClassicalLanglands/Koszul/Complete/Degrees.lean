import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Degrees of polynomials and good filtrations

The variables of a polynomial ring have integral degrees. This file bounds the degrees of the
monomials of products and determinants, and the action of such polynomials on a good filtration.

## Main definitions

* `Koszul.below`: the polynomials whose monomials have at most a given degree.
-/

open MvPolynomial
open scoped Pointwise

noncomputable section

namespace Koszul

variable {n : ℕ} {A : Type*} [CommRing A] {β : Fin n → ℤ}

variable (A β) in
/-- The polynomials whose monomials have at most the degree `w`. -/
def below (w : ℤ) : Submodule A (MvPolynomial (Fin n) A) :=
  restrictSupport A {γ | Finsupp.weight β γ ≤ w}

/-- The degrees of the monomials. -/
theorem mem_below_iff {w : ℤ} {P : MvPolynomial (Fin n) A} :
    P ∈ below A β w ↔ ∀ γ ∈ P.support, Finsupp.weight β γ ≤ w := .rfl

/-- The submodules grow with the bound. -/
theorem below_mono : Monotone (below A β) := fun _ _ h =>
  restrictSupport_mono A fun _ hγ => le_trans hγ h

/-- The degrees add up in a product. -/
theorem mul_mem_below {v w : ℤ} {P Q : MvPolynomial (Fin n) A} (hP : P ∈ below A β v)
    (hQ : Q ∈ below A β w) : P * Q ∈ below A β (v + w) := by
  have h : {γ : Fin n →₀ ℕ | Finsupp.weight β γ ≤ v} +
      {γ : Fin n →₀ ℕ | Finsupp.weight β γ ≤ w} ⊆ {γ | Finsupp.weight β γ ≤ v + w} := by
    rintro _ ⟨γ, hγ, δ, hδ, rfl⟩
    rw [Set.mem_ofPred, map_add]
    exact add_le_add hγ hδ
  exact restrictSupport_mono A h ((restrictSupport_add A _ _).ge (Submodule.mul_mem_mul hP hQ))

/-- The unit has the degree zero. -/
theorem one_mem_below : (1 : MvPolynomial (Fin n) A) ∈ below A β 0 :=
  (monomial_mem_restrictSupport A).2 (Or.inl (by simp))

/-- The degree of a variable. -/
theorem X_mem_below (i : Fin n) : (X i : MvPolynomial (Fin n) A) ∈ below A β (β i) :=
  (monomial_mem_restrictSupport A).2 (Or.inl (by simp [Finsupp.weight_single]))

section Det

variable {ι : Type*} {s : Finset ι} {f g : ι → MvPolynomial (Fin n) A} {a b : ℤ}

/-- The degree of a product. -/
theorem prod_mem_below (hf : ∀ i ∈ s, f i ∈ below A β a) :
    ∏ i ∈ s, f i ∈ below A β (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_below
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add_one, add_one_mul,
      add_comm]
    exact mul_mem_below (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- Factors that change by terms of low degree change the product by terms of low degree. -/
theorem prod_add_sub_prod_mem_below (hf : ∀ i ∈ s, f i ∈ below A β a)
    (hg : ∀ i ∈ s, g i ∈ below A β b) (ha : 0 ≤ a) (hb : b ≤ a) :
    ∏ i ∈ s, (f i + g i) - ∏ i ∈ s, f i ∈ below A β (s.card * a + b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₁ := mul_mem_below (add_mem (hf i (by simp)) (below_mono hb (hg i (by simp))))
      (ih (fun j hj => hf j (by simp [hj])) fun j hj => hg j (by simp [hj]))
    have h₂ := mul_mem_below (hg i (by simp))
      (prod_mem_below (s := s) fun j hj => hf j (by simp [hj]))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    convert add_mem (below_mono ?_ h₁) (below_mono ?_ h₂) using 1
    · ring
    all_goals
      push_cast
      linarith

variable {r : ℕ} {S T : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) A)}

/-- The degree of a determinant. -/
theorem det_mem_below (hS : ∀ i j, S i j ∈ below A β a) : S.det ∈ below A β (r * a) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := prod_mem_below (s := Finset.univ) fun i _ => hS (σ i) i
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Units.smul_def]
  exact zsmul_mem h _

/-- Entries that change by terms of low degree change the determinant by terms of low degree. -/
theorem det_add_sub_det_mem_below (hS : ∀ i j, S i j ∈ below A β a)
    (hT : ∀ i j, T i j ∈ below A β b) (ha : 0 ≤ a) (hb : b ≤ a) :
    (S + T).det - S.det ∈ below A β (r * a + b) := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := prod_add_sub_prod_mem_below (s := Finset.univ) (fun i _ => hS (σ i) i)
    (fun i _ => hT (σ i) i) ha hb
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← smul_sub, Units.smul_def]
  exact zsmul_mem h _

end Det

variable {M : Type*} [AddCommGroup M] [Module (MvPolynomial (Fin n) A) M] {K : ℤ → AddSubgroup M}
  {m : ℤ} {x : M}

/-- A polynomial raises a good filtration by at most its degree. -/
theorem IsGood.smul_mem_of_mem_below (hK : IsGood A β K) {w : ℤ} {P : MvPolynomial (Fin n) A}
    (hP : P ∈ below A β w) (hx : x ∈ K m) : P • x ∈ K (m + w) := by
  rw [P.as_sum, Finset.sum_smul]
  exact sum_mem fun γ hγ => hK.monotone (add_le_add_right (hP hγ) m)
    (hK.smul_mem (isWeightedHomogeneous_monomial β γ _ rfl) hx)

/-- An element of `K m` is a combination of the generators, up to elements of low degree. -/
theorem exists_sub_sum_smul_mem {r : ℕ} {e : Fin r → M} {d : Fin r → ℤ}
    (he : ∀ m, ∀ x ∈ K m, ∃ P : Fin r → MvPolynomial (Fin n) A,
      (∀ l, IsWeightedHomogeneous β (P l) (m - d l)) ∧ x - ∑ l, P l • e l ∈ K (m - 1))
    (hx : x ∈ K m) (N : ℕ) : ∃ P : Fin r → MvPolynomial (Fin n) A,
      (∀ l, P l ∈ below A β (m - d l)) ∧ x - ∑ l, P l • e l ∈ K (m - N) := by
  induction N with
  | zero => exact ⟨0, by simp, by simpa using hx⟩
  | succ N ih =>
    obtain ⟨P, hP, hPx⟩ := ih
    obtain ⟨Q, hQ, hQx⟩ := he _ _ hPx
    refine ⟨P + Q, fun l => add_mem (hP l) fun γ hγ => ?_, ?_⟩
    · have h := hQ l (mem_support_iff.1 hγ)
      exact h.trans_le (by lia)
    · rw [Nat.cast_add_one, ← sub_sub]
      convert hQx using 1
      simp [add_smul, Finset.sum_add_distrib, sub_sub]

end Koszul
