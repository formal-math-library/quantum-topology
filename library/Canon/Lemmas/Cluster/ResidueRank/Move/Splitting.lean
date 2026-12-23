/-
Block variables split in two, and coefficients of products of determinants.
-/
import Canon.Lemmas.Cluster.ResidueRank.Symmetrisation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Splitting the variables of the blocks

A bijection of each block of variables with the union of two blocks makes a polynomial a polynomial
in the second sort of variables over those in the first. We compute coefficients of products of
determinants of one-variable polynomials, the signed sum of a monomial and the factorisation of a
Vandermonde determinant.

## Main results

* `Cluster.ResidueRank.alternation_monomial`: the signed sum of a monomial is a product of
  determinants.
* `Cluster.ResidueRank.coeff_prod_det`: coefficients of products of determinants.
* `Cluster.ResidueRank.exists_det_vandermonde_eq`: the factorisation.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {R : Type*} [CommRing R]

/-- The coefficient of a product of polynomials in distinct variables. -/
theorem coeff_prod_aeval {σ : Type*} [Fintype σ] (g : σ → Polynomial R) (d : σ →₀ ℕ) :
    coeff d (∏ v, Polynomial.aeval (X v : MvPolynomial σ R) (g v)) = ∏ v, (g v).coeff (d v) := by
  classical
  set t : σ → Finset ℕ := fun v => Finset.range (max ((g v).natDegree) (d v) + 1)
  have h1 : ∀ v, Polynomial.aeval (X v : MvPolynomial σ R) (g v) =
      ∑ i ∈ t v, monomial (Finsupp.single v i) ((g v).coeff i) := fun v => by
    rw [Polynomial.aeval_eq_sum_range' (n := max ((g v).natDegree) (d v) + 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
  simp only [h1]
  rw [Finset.prod_univ_sum]
  simp only [← monomial_sum_prod, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single (fun v => d v : σ → ℕ)]
  · rw [if_pos]
    exact Finsupp.univ_sum_single d
  · intro p _ hp
    refine if_neg fun h => hp (funext fun v => ?_)
    rw [← h, Finset.sum_apply']
    simp [Finsupp.single_apply]
  · intro h
    exact absurd (Fintype.mem_piFinset.2 fun v => Finset.mem_range.2 (by omega)) h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → ℕ}

/-- A product over the blocks of determinants of one-variable polynomials, entry `(r, c)` in the
variable `r`, has as coefficients the products of the determinants of the coefficients. -/
theorem coeff_prod_det (g : ∀ k, Fin (β k) → Fin (β k) → Polynomial R) (d : Var β →₀ ℕ) :
    coeff d (∏ k, (Matrix.of fun r c =>
        Polynomial.aeval (X ⟨k, r⟩ : MvPolynomial (Var β) R) (g k r c)).det) =
      ∏ k, (Matrix.of fun r c => (g k r c).coeff (d ⟨k, r⟩)).det := by
  simp only [Matrix.det_apply', Fintype.prod_sum, Finset.prod_mul_distrib, coeff_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show (∏ k, ((Equiv.Perm.sign (e k) : ℤ) : MvPolynomial (Var β) R)) =
      C (∏ k, ((Equiv.Perm.sign (e k) : ℤ) : R)) by simp [map_prod], coeff_C_mul]
  congr 1
  simp only [Matrix.of_apply]
  have h1 : ∀ k, ∏ c, Polynomial.aeval (X ⟨k, e k c⟩ : MvPolynomial (Var β) R) (g k (e k c) c) =
      ∏ r, Polynomial.aeval (X ⟨k, r⟩ : MvPolynomial (Var β) R) (g k r ((e k).symm r)) := fun k =>
    Fintype.prod_equiv (e k) _ _ fun c => by rw [Equiv.symm_apply_apply]
  have h2 : ∀ k, ∏ c, (g k (e k c) c).coeff (d ⟨k, e k c⟩) =
      ∏ r, (g k r ((e k).symm r)).coeff (d ⟨k, r⟩) := fun k =>
    Fintype.prod_equiv (e k) _ _ fun c => by rw [Equiv.symm_apply_apply]
  simp only [h1, h2, ← Fintype.prod_sigma']
  exact coeff_prod_aeval (fun v => g v.1 v.2 ((e v.1).symm v.2)) d

/-- The signed sum of a monomial is the product of the determinants of powers. -/
theorem alternation_monomial {K : Type*} [Field K] (u : Var β →₀ ℕ) :
    alternation K β (monomial u 1) = ∏ k, (Matrix.of fun r c : Fin (β k) =>
      (X ⟨k, r⟩ : MvPolynomial (Var β) K) ^ u ⟨k, c⟩).det := by
  simp only [alternation_apply, Matrix.det_apply', Fintype.prod_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_eq_C_mul, blockSign, map_prod]
  simp only [map_intCast]
  congr 1
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun v => pow_zero _, map_prod,
    ← Finset.univ_sigma_univ, Finset.prod_sigma]
  simp [Equiv.sigmaCongrRight]

section Split

variable {μ κ n : ι → ℕ} (f : ∀ k, Fin (μ k) ⊕ Fin (κ k) ≃ Fin (n k))

/-- The variables of two sorts as the variables of their union. -/
def splitEquiv : Var μ ⊕ Var κ ≃ Var n :=
  (Equiv.sigmaSumDistrib (fun k => Fin (μ k)) fun k => Fin (κ k)).symm.trans
    (Equiv.sigmaCongrRight f)

omit [Fintype ι] [DecidableEq ι] in
/-- The first sort. -/
@[simp]
theorem splitEquiv_inl (k : ι) (a : Fin (μ k)) :
    splitEquiv f (Sum.inl ⟨k, a⟩) = ⟨k, f k (Sum.inl a)⟩ :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The second sort. -/
@[simp]
theorem splitEquiv_inr (k : ι) (b : Fin (κ k)) :
    splitEquiv f (Sum.inr ⟨k, b⟩) = ⟨k, f k (Sum.inr b)⟩ :=
  rfl

/-- A polynomial as a polynomial in the second sort over those in the first. -/
def splitVars (K : Type*) [CommRing K] :
    MvPolynomial (Var n) K →ₐ[K] MvPolynomial (Var κ) (MvPolynomial (Var μ) K) :=
  aeval fun v => ((splitEquiv f).symm v).elim (fun a => C (X a)) X

omit [Fintype ι] [DecidableEq ι] in
/-- A variable of the first sort is a constant. -/
@[simp]
theorem splitVars_X_inl {K : Type*} [CommRing K] (k : ι) (a : Fin (μ k)) :
    splitVars f K (X ⟨k, f k (Sum.inl a)⟩) = C (X ⟨k, a⟩) := by
  rw [splitVars, aeval_X, ← splitEquiv_inl, Equiv.symm_apply_apply, Sum.elim_inl]

omit [Fintype ι] [DecidableEq ι] in
/-- A variable of the second sort is a variable. -/
@[simp]
theorem splitVars_X_inr {K : Type*} [CommRing K] (k : ι) (b : Fin (κ k)) :
    splitVars f K (X ⟨k, f k (Sum.inr b)⟩) = X ⟨k, b⟩ := by
  rw [splitVars, aeval_X, ← splitEquiv_inr, Equiv.symm_apply_apply, Sum.elim_inr]

omit [DecidableEq ι] in
/-- A coefficient is a coefficient of a coefficient. -/
theorem coeff_splitVars {K : Type*} [CommRing K] (d : Var n →₀ ℕ) (p : MvPolynomial (Var n) K) :
    coeff d p = coeff (Finsupp.equivFunOnFinite.symm fun a => d (splitEquiv f (Sum.inl a)))
      (coeff (Finsupp.equivFunOnFinite.symm fun b => d (splitEquiv f (Sum.inr b)))
        (splitVars f K p)) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, coeff_add, hp, hq]
  | monomial u c =>
    have h : splitVars f K (monomial u c) =
        monomial (Finsupp.equivFunOnFinite.symm fun b => u (splitEquiv f (Sum.inr b)))
          (monomial (Finsupp.equivFunOnFinite.symm fun a => u (splitEquiv f (Sum.inl a))) c) := by
      rw [splitVars, aeval_monomial, Finsupp.prod_fintype _ _ fun v => pow_zero _,
        ← Fintype.prod_equiv (splitEquiv f) _ _ fun v => rfl, Fintype.prod_sum_type]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      conv_rhs => rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ fun v => pow_zero _,
        Finsupp.prod_fintype _ _ fun v => pow_zero _]
      simp [IsScalarTower.algebraMap_apply K (MvPolynomial (Var μ) K)
        (MvPolynomial (Var κ) (MvPolynomial (Var μ) K)), algebraMap_eq, map_prod, mul_assoc]
    rw [h, coeff_monomial, coeff_monomial]
    by_cases hu : u = d
    · subst hu
      simp
    · rw [if_neg hu]
      split_ifs with hb
      · rw [coeff_monomial, if_neg]
        intro ha
        refine hu (Finsupp.ext fun v => ?_)
        obtain ⟨w | w, rfl⟩ := (splitEquiv f).surjective v
        · simpa using DFunLike.congr_fun ha w
        · simpa using DFunLike.congr_fun hb w
      · rw [coeff_zero]

end Split

/-- **A Vandermonde determinant of two blocks of variables.** -/
theorem exists_det_vandermonde_eq {p q r : ℕ} (f : Fin p ⊕ Fin q ≃ Fin r) (x : Fin r → R) :
    ∃ ε : ℤˣ, (Matrix.vandermonde x).det =
      (ε : ℤ) * ((Matrix.vandermonde fun a => x (f (Sum.inl a))).det *
        (Matrix.vandermonde fun b => x (f (Sum.inr b))).det *
          ∏ b, ∏ a, (x (f (Sum.inr b)) - x (f (Sum.inl a)))) := by
  obtain rfl : p + q = r := by simpa using Fintype.card_congr f
  set π : Equiv.Perm (Fin (p + q)) := finSumFinEquiv.symm.trans f
  refine ⟨Equiv.Perm.sign π, ?_⟩
  have h : (Matrix.vandermonde (x ∘ π)).det = ((Equiv.Perm.sign π : ℤ) : R) *
      (Matrix.vandermonde x).det :=
    Matrix.det_permute π (Matrix.vandermonde x)
  have h1 : (Matrix.vandermonde fun a => x (f (Sum.inl a))).det *
      (Matrix.vandermonde fun b => x (f (Sum.inr b))).det *
        ∏ b, ∏ a, (x (f (Sum.inr b)) - x (f (Sum.inl a))) =
      (Matrix.vandermonde (x ∘ π)).det := by
    simp only [Matrix.det_vandermonde, ← Finset.filter_lt_eq_Ioi, Finset.prod_filter,
      Fin.prod_univ_add, Finset.prod_mul_distrib, Function.comp_apply, π, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    rw [Finset.prod_comm (f := fun b a => x (f (Sum.inr b)) - x (f (Sum.inl a)))]
    have e1 : ∀ (a : Fin p) (b : Fin q), Fin.castAdd q a < Fin.natAdd p b := fun a b =>
      Fin.lt_def.2 (by simp; omega)
    have e2 : ∀ (a : Fin p) (b : Fin q), ¬Fin.natAdd p b < Fin.castAdd q a := fun a b =>
      lt_asymm (e1 a b)
    have e3 : ∀ a a' : Fin p, Fin.castAdd q a < Fin.castAdd q a' ↔ a < a' := fun a a' => Iff.rfl
    simp only [e1, e2, if_true, if_false, Fin.natAdd_lt_natAdd_iff, Finset.prod_const_one,
      e3]
    ring
  rw [h1, h, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_mul]

end Cluster.ResidueRank

end
