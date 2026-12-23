import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.SizeAlgebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Symmetric functions of the dots

In the quiver Hecke algebra of `n` strands the symmetric polynomials in the dots are central, and
every dot is a root of the monic polynomial `∏ₐ (t - Xₐ)` of degree `n`. Its lower coefficients are
nilpotent wherever all dots are.
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open Canon.KLR Canon.KLR.SizeAlgebra

universe u v

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {n : ℕ}

omit [Fintype I] in
open scoped IsMulCommutative in
/-- Polynomials in the dots, as a map of algebras from a commutative polynomial ring. -/
lemma exists_aeval_dots (P : Canon.KLRParameters D k) (n : ℕ) :
    ∃ ψ : MvPolynomial (Fin n) k →ₐ[k] SizeAlgebra P n,
      (∀ a : Fin n, ψ (MvPolynomial.X a) = X P (a : ℕ)) ∧
      ∀ u, ψ u ∈ Algebra.adjoin k (Set.range (X (n := n) P)) := by
  have hc : IsMulCommutative (Algebra.adjoin k (Set.range (X (n := n) P))) :=
    Algebra.isMulCommutative_adjoin k (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact (commute_X a b).eq)
  let g : Fin n → Algebra.adjoin k (Set.range (X (n := n) P)) :=
    fun a => ⟨X P (a : ℕ), Algebra.subset_adjoin ⟨(a : ℕ), rfl⟩⟩
  exact ⟨(Algebra.adjoin k (Set.range (X (n := n) P))).val.comp (MvPolynomial.aeval g),
    fun a => by simp [g], fun u => (MvPolynomial.aeval g u).2⟩

omit [Fintype I] in
/-- A dot commutes with the idempotent of a sequence. -/
lemma commute_X_E (a : ℕ) (l : List I) : Commute (X (n := n) P a) (E P l) :=
  funext fun ν => by
    show x P ν.1 a * E (n := n) P l ν = E (n := n) P l ν * x P ν.1 a
    rw [E]
    split_ifs with h
    · exact x_mul_e P a _
    · rw [mul_zero, zero_mul]

/-- The sum of the dots on the strands of a crossing commutes with it. -/
lemma commute_T_add {a : ℕ} (h : a + 1 < n) :
    Commute (T (n := n) P a) (X P a + X P (a + 1)) := by
  show T (n := n) P a * _ = _ * T P a
  rw [mul_add, add_mul, X_mul_T h, X_succ_mul_T h]
  abel

/-- The product of the dots on the strands of a crossing commutes with it. -/
lemma commute_T_mul {a : ℕ} (h : a + 1 < n) :
    Commute (T (n := n) P a) (X P a * X P (a + 1)) := by
  show T (n := n) P a * _ = _ * T P a
  rw [mul_assoc (X P a), X_succ_mul_T h, mul_sub, ← mul_assoc (X P a), X_mul_T h, add_mul,
    mul_assoc (T P a), (commute_X (a + 1) a).eq, (commute_X_sameColour a a).eq]
  abel

/-- The coefficients of `∏ₐ (t - Xₐ)` commute with every crossing. -/
lemma commute_T_coeff (ψ : MvPolynomial (Fin n) k →ₐ[k] SizeAlgebra P n)
    (hψ : ∀ a : Fin n, ψ (MvPolynomial.X a) = X P (a : ℕ)) {a : ℕ} (h : a + 1 < n) (j : ℕ) :
    Commute (T P a)
      (ψ ((∏ b : Fin n, (Polynomial.X - Polynomial.C
        (MvPolynomial.X b : MvPolynomial (Fin n) k))).coeff j)) := by
  let S : Subalgebra k (MvPolynomial (Fin n) k) :=
    (Subalgebra.centralizer k {T (n := n) P a}).comap ψ
  have hS : ∀ u, u ∈ S ↔ Commute (T P a) (ψ u) := fun u => by
    simp [S, Subalgebra.mem_centralizer_iff, Commute, SemiconjBy]
  let L := Polynomial.lifts (S.val : S →+* MvPolynomial (Fin n) k)
  have hC : ∀ u ∈ S, Polynomial.C u ∈ L := fun u hu =>
    Polynomial.C_mem_lifts (S.val : S →+* MvPolynomial (Fin n) k) (⟨u, hu⟩ : S)
  have hX : (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) ∈ L := Polynomial.X_mem_lifts _
  let p : Fin n := ⟨a, by omega⟩
  let q : Fin n := ⟨a + 1, h⟩
  have hq : q ∈ Finset.univ.erase p :=
    Finset.mem_erase.2 ⟨by simp [p, q, Fin.ext_iff], Finset.mem_univ _⟩
  have hmem : (∏ b : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X b :
      MvPolynomial (Fin n) k))) ∈ L := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase _ _ hq, ← mul_assoc]
    refine mul_mem ?_ (prod_mem fun b hb => ?_)
    · rw [show (Polynomial.X - Polynomial.C (MvPolynomial.X p)) *
          (Polynomial.X - Polynomial.C (MvPolynomial.X q)) = Polynomial.X * Polynomial.X +
          Polynomial.C (-(MvPolynomial.X p + MvPolynomial.X q)) * Polynomial.X +
          Polynomial.C (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n) k) by
        simp only [map_neg, map_add, map_mul]; ring]
      refine add_mem (add_mem (mul_mem hX hX) (mul_mem (hC _ ?_) hX)) (hC _ ?_)
      · refine neg_mem ((hS _).2 ?_)
        rw [map_add, hψ, hψ]
        exact commute_T_add h
      · rw [hS, map_mul, hψ, hψ]
        exact commute_T_mul h
    · rw [sub_eq_add_neg, ← map_neg]
      refine add_mem hX (hC _ (neg_mem ((hS _).2 ?_)))
      rw [hψ]
      simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, p, q] at hb
      exact commute_T_X hb.2.1 hb.1
  obtain ⟨u, hu⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
  rw [← hu]
  exact (hS _).1 u.2

/-- The dots satisfy a monic equation of degree `n` with central coefficients in the algebra they
generate, nilpotent wherever all dots are. -/
theorem exists_central_dots (n : ℕ) : ∃ c : Fin n → SizeAlgebra P n,
    (∀ j r, Commute (c j) r) ∧
    (∀ j, c j ∈ Algebra.adjoin k (Set.range (X (n := n) P))) ∧
    (∀ (B : Type (max u v)) [Ring B] [Algebra k B] (f : SizeAlgebra P n →ₐ[k] B),
      (∀ a, IsNilpotent (f (X P a))) → ∀ j, IsNilpotent (f (c j))) ∧
    ∀ b < n, X P b ^ n = ∑ j : Fin n, c j * X P b ^ (j : ℕ) := by
  obtain ⟨ψ, hψ, hmem⟩ := exists_aeval_dots P n
  set p : Polynomial (MvPolynomial (Fin n) k) :=
    ∏ b : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X b)) with hp
  refine ⟨fun j => -ψ (p.coeff j), fun j r => (Commute.neg_left ?_), fun j => neg_mem (hmem _),
    fun B _ _ f hf j => ?_, fun b hb => ?_⟩
  · induction r using SizeAlgebra.induction with
    | algebraMap c => exact (Algebra.commutes c _).symm
    | E l =>
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem _) (by
        rintro _ ⟨a, rfl⟩
        exact (commute_X_E a l).symm)).symm
    | X a h =>
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem _) (by
        rintro _ ⟨b, rfl⟩
        exact commute_X a b)).symm
    | T a h => exact (commute_T_coeff ψ hψ h j).symm
    | add a b ha hb => exact ha.add_right hb
    | mul a b ha hb => exact ha.mul_right hb
  · have key : ∀ u, IsNilpotent
        (f.comp ψ (u - MvPolynomial.C (MvPolynomial.constantCoeff u))) := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C r => simp
      | add u w hu hw =>
        rw [map_add, map_add, add_sub_add_comm, map_add]
        exact Commute.isNilpotent_add ((Commute.all _ _).map (f.comp ψ)) hu hw
      | mul_X u a _ =>
        simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
        refine Commute.isNilpotent_mul_left ?_ ?_
        · exact (Commute.all u (MvPolynomial.X a)).map (f.comp ψ)
        · rw [AlgHom.comp_apply, hψ]
          exact hf _
    have h0 : MvPolynomial.constantCoeff (p.coeff j) = (0 : k) := by
      rw [← Polynomial.coeff_map, hp, Polynomial.map_prod]
      simp [Polynomial.coeff_X_pow, j.2.ne]
    have := key (p.coeff j)
    rw [h0, map_zero, sub_zero, AlgHom.comp_apply] at this
    rw [map_neg]
    exact this.neg
  · have hd : p.natDegree = n := by
      rw [hp, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hm : p.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have h0 : p.eval (MvPolynomial.X ⟨b, hb⟩) = 0 := by
      rw [hp, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨b, hb⟩) (by simp)
    rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ,
      show p.coeff n = 1 by rw [← hm.coeff_natDegree, hd], one_mul] at h0
    have h1 := congrArg ψ h0
    rw [map_add, map_sum, map_pow, map_zero, hψ, add_eq_zero_iff_neg_eq] at h1
    rw [← h1, Finset.sum_range, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, hψ, neg_mul]

end FloerLinks.Webster.QuiverHecke

end
