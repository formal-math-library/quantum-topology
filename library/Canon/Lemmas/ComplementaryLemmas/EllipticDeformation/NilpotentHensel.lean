import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Operations

/-!
# Systems of polynomial equations over a nilpotent ideal

As many polynomial equations as variables, which hold at zero modulo a nilpotent ideal and whose
Jacobian matrix at zero is invertible, have exactly one solution in the ideal.

## Main results

* `ComplementaryLemmas.EllipticDeformation.existsUnique_zero`
-/

open MvPolynomial

namespace ComplementaryLemmas.EllipticDeformation

variable {A ι : Type*} [CommRing A] {m I : Ideal A}

theorem eval_sub_eval_mem {x y : ι → A} (h : ∀ i, x i - y i ∈ I) (P : MvPolynomial ι A) :
    eval x P - eval y P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval_C, eval_C, sub_self]; exact I.zero_mem
  | add P Q hP hQ =>
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, eval_X, eval_X]
    have h1 : eval x P * x i - eval y P * y i =
        (eval x P - eval y P) * x i + eval y P * (x i - y i) := by ring
    rw [h1]
    exact I.add_mem (I.mul_mem_right _ hP) (I.mul_mem_left _ (h i))

variable [Fintype ι] [DecidableEq ι]

/-- The linear part of a polynomial near zero. -/
theorem eval_add_sub_mem (hI : I ≤ m) (P : MvPolynomial ι A) {z h : ι → A} (hz : ∀ i, z i ∈ m)
    (hh : ∀ i, h i ∈ I) :
    eval (z + h) P - eval z P - ∑ i, eval 0 (pderiv i P) * h i ∈ m * I := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have h1 := (m * I).add_mem hP hQ
    convert h1 using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X P j hP =>
    have h1 : eval (z + h) P - eval z P ∈ I := eval_sub_eval_mem (fun i => by simpa using hh i) P
    have h2 : eval (z + h) P - eval 0 P ∈ m :=
      eval_sub_eval_mem (fun i => by simpa using m.add_mem (hz i) (hI (hh i))) P
    have h3 := (m * I).add_mem (Ideal.mul_mem_mul (hz j) h1) (Ideal.mul_mem_mul h2 (hh j))
    convert h3 using 1
    have h4 (i : ι) : eval 0 (pderiv i (P * X j)) * h i = if i = j then eval 0 P * h j else 0 := by
      split_ifs with hij
      · subst hij
        simp
      · simp [pderiv_X_of_ne (Ne.symm hij)]
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_ite_eq' Finset.univ j,
      if_pos (Finset.mem_univ j)]
    simp only [map_mul, eval_X, Pi.add_apply]
    ring

/-- **As many equations as variables, with invertible Jacobian matrix, have exactly one solution in
a nilpotent ideal.** -/
theorem existsUnique_zero (hm : IsNilpotent m) {G : ι → MvPolynomial ι A}
    (h0 : ∀ j, eval 0 (G j) ∈ m)
    (hJ : IsUnit (Matrix.of fun j i => eval 0 (pderiv i (G j))).det) :
    ∃! z : ι → A, (∀ i, z i ∈ m) ∧ ∀ j, eval z (G j) = 0 := by
  set J : Matrix ι ι A := Matrix.of fun j i => eval 0 (pderiv i (G j)) with hJdef
  obtain ⟨N, hN⟩ := hm
  have hmul (K : Matrix ι ι A) {n : ℕ} {x : ι → A} (hx : ∀ i, x i ∈ m ^ n) (i : ι) :
      K.mulVec x i ∈ m ^ n :=
    Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hx j)
  have key {n : ℕ} {z h : ι → A} (hz : ∀ i, z i ∈ m) (hh : ∀ i, h i ∈ m ^ (n + 1)) (j : ι) :
      eval (z + h) (G j) - eval z (G j) - J.mulVec h j ∈ m ^ (n + 1 + 1) := by
    rw [pow_succ' m (n + 1)]
    exact eval_add_sub_mem (Ideal.pow_le_self n.succ_ne_zero) (G j) hz hh
  have hex (n : ℕ) : ∃ z : ι → A, (∀ i, z i ∈ m) ∧ ∀ j, eval z (G j) ∈ m ^ (n + 1) := by
    induction n with
    | zero => exact ⟨0, fun _ => m.zero_mem, fun j => by rw [zero_add, pow_one]; exact h0 j⟩
    | succ n ih =>
      obtain ⟨z, hz, hzG⟩ := ih
      have hh := hmul J⁻¹ hzG
      refine ⟨z + -(J⁻¹.mulVec fun j => eval z (G j)), fun i => ?_, fun j => ?_⟩
      · exact m.add_mem (hz i) (m.neg_mem (Ideal.pow_le_self n.succ_ne_zero (hh i)))
      · have h1 := key hz (h := -(J⁻¹.mulVec fun j => eval z (G j)))
          (fun i => neg_mem (hh i)) j
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ,
          Matrix.one_mulVec, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel] at h1
        exact h1
  obtain ⟨z, hz, hzG⟩ := hex N
  have h1 : m ^ (N + 1) = ⊥ := by rw [pow_succ, hN, Ideal.zero_eq_bot, Ideal.bot_mul]
  refine ⟨z, ⟨hz, fun j => by simpa [h1] using hzG j⟩, fun w ⟨hw, hwG⟩ => ?_⟩
  have huniq (n : ℕ) : ∀ i, (w - z) i ∈ m ^ (n + 1) := by
    induction n with
    | zero => exact fun i => by rw [zero_add, pow_one]; exact m.sub_mem (hw i) (hz i)
    | succ n ih =>
      have h2 (j : ι) : J.mulVec (w - z) j ∈ m ^ (n + 1 + 1) := by
        have h3 := key hz ih j
        have h4 : eval z (G j) = 0 := by simpa [h1] using hzG j
        rw [add_sub_cancel, hwG, h4, sub_zero, zero_sub, neg_mem_iff] at h3
        exact h3
      have h5 := hmul J⁻¹ h2
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ, Matrix.one_mulVec] at h5
  funext i
  have h6 := huniq N i
  rw [h1, Ideal.mem_bot] at h6
  exact sub_eq_zero.1 h6

end ComplementaryLemmas.EllipticDeformation
