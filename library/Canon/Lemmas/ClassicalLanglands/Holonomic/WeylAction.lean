import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Modules over the Weyl algebra through their operators

A module over the `n`-th Weyl algebra is a vector space with commuting operators `X i` and
commuting operators `D i` satisfying `[D i, X j] = δ i j`. This file records such a pair of
families as `WeylAction`, the symbol map `WeylAction.op` sending a polynomial in `2n` variables
to the normally ordered operator, and its commutation rules with the generators.

Working with the operators keeps these lemmas independent of the presentation of the algebra.
-/

noncomputable section

open MvPolynomial

variable (k : Type*) [Field k] (n : ℕ) (M : Type*) [AddCommGroup M] [Module k M]

/-- Operators `X i`, `D i` on a vector space satisfying the relations of the Weyl algebra. -/
structure WeylAction where
  /-- The action of the coordinate `x_i`. -/
  X : Fin n → Module.End k M
  /-- The action of the derivation `∂_i`. -/
  D : Fin n → Module.End k M
  commute_X : ∀ i j, Commute (X i) (X j)
  commute_D : ∀ i j, Commute (D i) (D j)
  commutator : ∀ i j, D i * X j - X j * D i = if i = j then 1 else 0

namespace WeylAction

variable {k n M} (W : WeylAction k n M)

/-- The algebra map from polynomials to an algebra given by pairwise commuting elements. -/
def commutingEval {σ : Type*} {A : Type*} [Ring A] [Algebra k A] (T : σ → A)
    (h : ∀ i j, Commute (T i) (T j)) : MvPolynomial σ k →ₐ[k] A :=
  haveI := Algebra.isMulCommutative_adjoin k (s := Set.range T)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  open scoped IsMulCommutative in
  (Algebra.adjoin k (Set.range T)).val.comp
    (aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

@[simp]
theorem commutingEval_X {σ : Type*} {A : Type*} [Ring A] [Algebra k A] (T : σ → A)
    (h : ∀ i j, Commute (T i) (T j)) (i : σ) : commutingEval (k := k) T h (MvPolynomial.X i) = T i := by
  simp [commutingEval]

/-- A polynomial in the coordinates, acting on the module. -/
def xPoly : MvPolynomial (Fin n) k →ₐ[k] Module.End k M := commutingEval W.X W.commute_X

/-- A polynomial in the derivations, acting on the module. -/
def dPoly : MvPolynomial (Fin n) k →ₐ[k] Module.End k M := commutingEval W.D W.commute_D

@[simp]
theorem xPoly_X (i : Fin n) : W.xPoly (MvPolynomial.X i) = W.X i := commutingEval_X _ _ i

@[simp]
theorem dPoly_X (i : Fin n) : W.dPoly (MvPolynomial.X i) = W.D i := commutingEval_X _ _ i

/-- `[∂_i, f] = ∂f/∂x_i` as operators. -/
theorem D_commutator_xPoly (i : Fin n) (f : MvPolynomial (Fin n) k) :
    W.D i * W.xPoly f - W.xPoly f * W.D i = W.xPoly (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, map_zero,
      ← Algebra.commutes, sub_self]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, ← hp, ← hq]; abel
  | mul_X p j hp =>
    have h : W.D i * (W.xPoly p * W.X j) - W.xPoly p * W.X j * W.D i =
        (W.D i * W.xPoly p - W.xPoly p * W.D i) * W.X j +
          W.xPoly p * (W.D i * W.X j - W.X j * W.D i) := by noncomm_ring
    rw [map_mul, xPoly_X, h, hp, W.commutator, pderiv_mul, map_add, map_mul, map_mul, xPoly_X,
      pderiv_X, Pi.single_apply]
    congr 2
    rcases eq_or_ne i j with rfl | hne
    · simp only [↓reduceIte, map_one]
    · simp only [if_neg hne, if_neg hne.symm, map_zero]

/-- `[g(∂), x_i] = (∂g/∂ξ_i)(∂)` as operators. -/
theorem dPoly_commutator_X (i : Fin n) (g : MvPolynomial (Fin n) k) :
    W.dPoly g * W.X i - W.X i * W.dPoly g = W.dPoly (pderiv i g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, map_zero,
      ← Algebra.commutes, sub_self]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, ← hp, ← hq]; abel
  | mul_X p j hp =>
    have h : W.dPoly p * W.D j * W.X i - W.X i * (W.dPoly p * W.D j) =
        W.dPoly p * (W.D j * W.X i - W.X i * W.D j) +
          (W.dPoly p * W.X i - W.X i * W.dPoly p) * W.D j := by noncomm_ring
    rw [map_mul, dPoly_X, h, hp, W.commutator, pderiv_mul, map_add, map_mul, map_mul, dPoly_X,
      pderiv_X, Pi.single_apply, add_comm]
    congr 2
    rcases eq_or_ne i j with rfl | hne
    · simp only [↓reduceIte, map_one]
    · simp only [if_neg hne.symm, map_zero]

/-- The normally ordered operator of a polynomial in the `x_i` and `ξ_i`: the coordinates are
written to the left of the derivations. -/
def op : MvPolynomial (Fin n ⊕ Fin n) k →ₗ[k] Module.End k M :=
  (basisMonomials _ k).constr k fun s =>
    W.xPoly (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 1) *
      W.dPoly (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).2 1)

/-- The monomial splits into its part in the coordinates and its part in the derivations. -/
theorem rename_monomial_mul_rename_monomial (s : Fin n ⊕ Fin n →₀ ℕ) :
    rename Sum.inl (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 (1 : k)) *
      rename Sum.inr (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).2 1) = monomial s 1 := by
  rw [rename_monomial, rename_monomial, monomial_mul, one_mul]
  congr 2
  ext (i | i) <;>
    simp [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range]

theorem op_monomial (a b : Fin n →₀ ℕ) :
    W.op (rename Sum.inl (monomial a 1) * rename Sum.inr (monomial b 1)) =
      W.xPoly (monomial a 1) * W.dPoly (monomial b 1) := by
  have h := rename_monomial_mul_rename_monomial (k := k)
    (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b))
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  have h' := (basisMonomials (Fin n ⊕ Fin n) k).constr_basis k (fun s =>
    W.xPoly (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 1) *
      W.dPoly (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).2 1))
    (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b))
  rw [coe_basisMonomials] at h'
  rw [op, h', Equiv.apply_symm_apply]

@[simp]
theorem op_mul (f g : MvPolynomial (Fin n) k) :
    W.op (rename Sum.inl f * rename Sum.inr g) = W.xPoly f * W.dPoly g := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | monomial b e =>
      have hc : monomial a c = c • monomial a (1 : k) := by simp [smul_monomial]
      have he : monomial b e = e • monomial b (1 : k) := by simp [smul_monomial]
      rw [hc, he]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, op_monomial]
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

/-- A linear property of polynomials in `x` and `ξ` need only be checked on products
`f(x) g(ξ)`. -/
theorem induction_product {P : MvPolynomial (Fin n ⊕ Fin n) k → Prop}
    (hadd : ∀ p q, P p → P q → P (p + q))
    (hmul : ∀ f g, P (rename Sum.inl f * rename Sum.inr g))
    (p : MvPolynomial (Fin n ⊕ Fin n) k) : P p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    have h : monomial s c = rename Sum.inl (c • monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 1) *
        rename Sum.inr (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).2 1) := by
      rw [map_smul, smul_mul_assoc, rename_monomial_mul_rename_monomial, smul_monomial,
        smul_eq_mul, mul_one]
    exact h ▸ hmul _ _
  | add p q hp hq => exact hadd p q hp hq

@[simp]
theorem op_one : W.op 1 = 1 := by simpa using W.op_mul 1 1

@[simp]
theorem op_C (c : k) : W.op (MvPolynomial.C c) = c • 1 := by
  rw [← mul_one (MvPolynomial.C c), MvPolynomial.C_mul', map_smul, op_one]

theorem op_X_inl_mul (i : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) k) :
    W.op (MvPolynomial.X (Sum.inl i) * p) = W.X i * W.op p := by
  induction p using induction_product with
  | hadd p q hp hq => simp only [mul_add, map_add, hp, hq]
  | hmul f g =>
    rw [← mul_assoc, ← rename_X Sum.inl i, ← map_mul, op_mul, op_mul, map_mul, xPoly_X, mul_assoc]

theorem op_mul_X_inr (i : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) k) :
    W.op (p * MvPolynomial.X (Sum.inr i)) = W.op p * W.D i := by
  induction p using induction_product with
  | hadd p q hp hq => simp only [add_mul, map_add, hp, hq]
  | hmul f g =>
    rw [mul_assoc, ← rename_X Sum.inr i, ← map_mul, op_mul, op_mul, map_mul, dPoly_X, mul_assoc]

theorem D_commutator_op (i : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) k) :
    W.D i * W.op p - W.op p * W.D i = W.op (pderiv (Sum.inl i) p) := by
  induction p using induction_product with
  | hadd p q hp hq => simp only [map_add, mul_add, add_mul, ← hp, ← hq]; abel
  | hmul f g =>
    have h0 : pderiv (Sum.inl i) (rename Sum.inr g : MvPolynomial (Fin n ⊕ Fin n) k) = 0 := by
      classical
      refine pderiv_eq_zero_of_notMem_vars fun h => ?_
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename Sum.inr g h)
      exact Sum.inr_ne_inl hj
    have hc : Commute (W.D i) (W.dPoly g) := by
      rw [← W.dPoly_X i]; exact (Commute.all _ _).map W.dPoly
    rw [pderiv_mul, h0, mul_zero, add_zero, pderiv_rename Sum.inl_injective, op_mul, op_mul,
      ← D_commutator_xPoly, mul_assoc (W.xPoly f), ← hc.eq]
    noncomm_ring

theorem op_commutator_X (i : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) k) :
    W.op p * W.X i - W.X i * W.op p = W.op (pderiv (Sum.inr i) p) := by
  induction p using induction_product with
  | hadd p q hp hq => simp only [map_add, mul_add, add_mul, ← hp, ← hq]; abel
  | hmul f g =>
    have h0 : pderiv (Sum.inr i) (rename Sum.inl f : MvPolynomial (Fin n ⊕ Fin n) k) = 0 := by
      classical
      refine pderiv_eq_zero_of_notMem_vars fun h => ?_
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename Sum.inl f h)
      exact Sum.inl_ne_inr hj
    have hc : Commute (W.X i) (W.xPoly f) := by
      rw [← W.xPoly_X i]; exact (Commute.all _ _).map W.xPoly
    rw [pderiv_mul, h0, zero_mul, zero_add, pderiv_rename Sum.inr_injective, op_mul, op_mul,
      ← dPoly_commutator_X, ← mul_assoc (W.X i), hc.eq]
    noncomm_ring

/-- The operator of a monomial, peeled one variable at a time: multiplying a polynomial by a
variable changes the operator by composing with a generator. -/
theorem X_mul_op (i : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) k) :
    W.X i * W.op p = W.op (MvPolynomial.X (Sum.inl i) * p) := (W.op_X_inl_mul i p).symm

theorem D_mul_op (i : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) k) :
    W.D i * W.op p = W.op (p * MvPolynomial.X (Sum.inr i) + pderiv (Sum.inl i) p) := by
  rw [map_add, op_mul_X_inr, ← D_commutator_op]; abel

/-- A polynomial all of whose partial derivatives vanish is constant (characteristic zero). -/
theorem eq_C_of_pderiv_eq_zero [CharZero k] {σ : Type*} {p : MvPolynomial σ k}
    (h : ∀ i, pderiv i p = 0) : p = MvPolynomial.C (coeff 0 p) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [← hs]
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra! hcon
      exact hs (Finsupp.ext fun i => by simp [hcon i])
    have := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
    rw [h i, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (Nat.cast_add_one_ne_zero _)

end WeylAction
