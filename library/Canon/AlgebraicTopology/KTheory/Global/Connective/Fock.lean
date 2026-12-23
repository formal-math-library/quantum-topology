import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The symmetric algebra of `ℂⁿ` with its invariant inner product

`GlobalKTheory.Fock n` is the polynomial ring in `n` variables, that is the symmetric algebra of
the complexification of `ℝⁿ`, with the inner product in which monomials are orthogonal and
`X ^ α` has squared norm `α!`. Multiplication by `X i` is adjoint to `∂ / ∂X i`; this gives the
invariance under real orthogonal substitutions and the product formula for polynomials in
disjoint sets of variables.
-/

noncomputable section

open MvPolynomial
open scoped ComplexConjugate InnerProductSpace Matrix

namespace GlobalKTheory

/-- The symmetric algebra of `ℂⁿ`, as polynomials in `n` variables. -/
def Fock (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

namespace Fock

variable {n p k : ℕ}

instance : CommRing (Fock n) := inferInstanceAs (CommRing (MvPolynomial (Fin n) ℂ))

instance : Algebra ℂ (Fock n) := inferInstanceAs (Algebra ℂ (MvPolynomial (Fin n) ℂ))

/-- An element of the symmetric algebra as a polynomial. -/
def poly : Fock n ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ := AlgEquiv.refl

/-- The factorial `α!` of a multi-index. -/
def weight (α : Fin n →₀ ℕ) : ℝ := ∏ i, ((α i).factorial : ℝ)

/-- The factorial of a multi-index is positive. -/
theorem weight_pos (α : Fin n →₀ ℕ) : 0 < weight α :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)

/-- Raising the `i`-th exponent by one multiplies the factorial by `α i + 1`. -/
theorem weight_single_add (i : Fin n) (α : Fin n →₀ ℕ) :
    weight (Finsupp.single i 1 + α) = ((α i : ℝ) + 1) * weight α := by
  classical
  rw [weight, weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · rw [Finsupp.add_apply, Finsupp.single_eq_same, add_comm, Nat.factorial_succ]
    push_cast
    ring
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), zero_add]

/-- The sum `∑ α! · conj (f_α) · g_α` over the support of `f`. -/
def pairing (f g : MvPolynomial (Fin n) ℂ) : ℂ :=
  ∑ α ∈ f.support, (weight α : ℂ) * (conj (coeff α f) * coeff α g)

/-- The pairing as a sum over any finite set containing the support of its first argument. -/
theorem pairing_eq_sum {f : MvPolynomial (Fin n) ℂ} (g : MvPolynomial (Fin n) ℂ)
    {s : Finset (Fin n →₀ ℕ)} (hs : f.support ⊆ s) :
    pairing f g = ∑ α ∈ s, (weight α : ℂ) * (conj (coeff α f) * coeff α g) := by
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [notMem_support_iff.1 hα, map_zero, zero_mul, mul_zero]

/-- Multiplication by `X i` is adjoint to differentiation in the `i`-th variable. -/
theorem pairing_X_mul (i : Fin n) (f g : MvPolynomial (Fin n) ℂ) :
    pairing (X i * f) g = pairing f (pderiv i g) := by
  rw [pairing, support_X_mul, Finset.sum_map, pairing]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [addLeftEmbedding_apply, coeff_X_mul, weight_single_add, coeff_pderiv, add_comm α]
  push_cast
  ring

/-- Pairing with `1` reads off the constant coefficient. -/
theorem pairing_one_left (g : MvPolynomial (Fin n) ℂ) : pairing 1 g = constantCoeff g := by
  classical
  rw [pairing_eq_sum _ (s := {0}) support_one.subset, Finset.sum_singleton, constantCoeff_eq]
  simp [weight]

/-- The pairing is additive in its first argument. -/
theorem pairing_add_left (f g h : MvPolynomial (Fin n) ℂ) :
    pairing (f + g) h = pairing f h + pairing g h := by
  classical
  rw [pairing_eq_sum _ (MvPolynomial.support_add (p := f) (q := g)),
    pairing_eq_sum _ (Finset.subset_union_left (s₂ := g.support)),
    pairing_eq_sum _ (Finset.subset_union_right (s₁ := f.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [coeff_add, map_add]
  ring

/-- The pairing is conjugate linear in its first argument. -/
theorem pairing_smul_left (c : ℂ) (f g : MvPolynomial (Fin n) ℂ) :
    pairing (c • f) g = conj c * pairing f g := by
  rw [pairing_eq_sum _ support_smul, pairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [coeff_smul, smul_eq_mul, map_mul]
  ring

/-- The pairing is linear in its second argument. -/
theorem pairing_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : MvPolynomial (Fin n) ℂ) (g : ι → MvPolynomial (Fin n) ℂ) :
    pairing f (∑ a ∈ s, c a • g a) = ∑ a ∈ s, c a * pairing f (g a) := by
  simp only [pairing, coeff_sum, coeff_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The pairing is an inner product. -/
@[reducible] def core (n : ℕ) : InnerProductSpace.Core ℂ (Fock n) where
  inner f g := pairing (poly f) (poly g)
  conj_inner_symm f g := by
    classical
    show conj (pairing (poly g) (poly f)) = pairing (poly f) (poly g)
    rw [pairing_eq_sum _ (Finset.subset_union_right (s₁ := (poly f).support)),
      pairing_eq_sum _ (Finset.subset_union_left (s₂ := (poly g).support)), map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  re_inner_nonneg f := by
    show 0 ≤ (pairing (poly f) (poly f)).re
    rw [pairing, Complex.re_sum]
    refine Finset.sum_nonneg fun α _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (weight_pos α).le (Complex.normSq_nonneg _)
  add_left f g h := pairing_add_left f g h
  smul_left f g c := pairing_smul_left c f g
  definite f hf := by
    have hsum : ∑ α ∈ (poly f).support, weight α * Complex.normSq (coeff α (poly f)) = 0 := by
      have h := congrArg Complex.re hf
      simp only [pairing, Complex.re_sum, Complex.zero_re] at h
      rw [← h]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine poly.injective (MvPolynomial.ext _ _ fun α => ?_)
    rw [map_zero, coeff_zero]
    by_contra hα
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun β _ =>
      mul_nonneg (weight_pos β).le (Complex.normSq_nonneg _)).1 hsum α (mem_support_iff.2 hα)
    exact hα (Complex.normSq_eq_zero.1 (mul_eq_zero.1 h |>.resolve_left (weight_pos α).ne'))

instance : NormedAddCommGroup (Fock n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core n)

instance : InnerProductSpace ℂ (Fock n) := InnerProductSpace.ofCore (core n).toCore

/-- The inner product is the pairing. -/
theorem inner_eq_pairing (f g : Fock n) : ⟪f, g⟫_ℂ = pairing (poly f) (poly g) := rfl

/-- The substitution of `∑ j, A j i • X j` for `X i`. -/
def subst (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => ∑ j, C (A j i : ℂ) * X j

/-- The substitution by the identity matrix. -/
theorem subst_one : subst (1 : Matrix (Fin n) (Fin n) ℝ) = AlgHom.id ℂ _ := by
  classical
  refine algHom_ext fun i => ?_
  simp [subst, Matrix.one_apply, apply_ite (fun r : ℝ => C (r : ℂ))]

/-- Substitution respects matrix products. -/
theorem subst_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    subst (A * B) = (subst A).comp (subst B) := by
  refine algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, subst, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum,
    MvPolynomial.algebraMap_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Chain rule for a substitution. -/
theorem pderiv_subst (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (g : MvPolynomial (Fin n) ℂ) :
    pderiv i (subst A g) = ∑ j, (A i j : ℂ) • subst A (pderiv j g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add f g hf hg => simp only [map_add, hf, hg, smul_add, Finset.sum_add_distrib]
  | mul_X f l hf =>
    simp only [map_mul, subst, aeval_X] at hf ⊢
    rw [pderiv_mul, hf]
    simp only [map_sum, pderiv_mul, pderiv_X, map_add, map_mul, aeval_X,
      Pi.single_apply, apply_ite (aeval fun i => ∑ j, C (A j i : ℂ) * X j), map_zero,
      smul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul,
      smul_mul_assoc]
    simp [smul_eq_C_mul, mul_comm]

/-- A real orthogonal substitution preserves the pairing. -/
theorem pairing_subst {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : MvPolynomial (Fin n) ℂ) : pairing (subst A f) (subst A g) = pairing f g := by
  classical
  induction f using MvPolynomial.induction_on generalizing g with
  | C c =>
    rw [show (C c : MvPolynomial (Fin n) ℂ) = c • 1 by rw [smul_eq_C_mul, mul_one], map_smul,
      map_one, pairing_smul_left, pairing_smul_left, pairing_one_left, pairing_one_left]
    congr 1
    induction g using MvPolynomial.induction_on with
    | C d => simp [subst]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f l _ => simp [subst]
  | add f f' hf hf' => simp only [map_add, pairing_add_left, hf, hf']
  | mul_X f i hf =>
    have hAA : ∀ j, ∑ a, A a i * A a j = if i = j then 1 else 0 := fun j => by
      have := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hA) i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    rw [mul_comm f, pairing_X_mul, ← hf, map_mul, subst, aeval_X, Finset.sum_mul, ← subst]
    have hsum : ∀ s : Finset (Fin n), pairing (∑ a ∈ s, C (A a i : ℂ) * X a * subst A f)
        (subst A g) = ∑ a ∈ s, (A a i : ℂ) * pairing (subst A f) (pderiv a (subst A g)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [pairing]
      | insert a s ha hs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, pairing_add_left, hs, mul_assoc,
          ← smul_eq_C_mul, pairing_smul_left, pairing_X_mul, Complex.conj_ofReal]
    rw [hsum Finset.univ]
    simp only [pderiv_subst, pairing_sum_right, Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Complex.ofReal_sum, hAA, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The index of a variable of the first summand of `ℝⁿ ⊕ ℝᵖ ≅ ℝᵏ`. -/
def inlIdx (h : n + p = k) (i : Fin n) : Fin k := Fin.cast h (Fin.castAdd p i)

/-- The index of a variable of the second summand of `ℝⁿ ⊕ ℝᵖ ≅ ℝᵏ`. -/
def inrIdx (h : n + p = k) (j : Fin p) : Fin k := Fin.cast h (Fin.natAdd n j)

/-- A derivative kills what does not involve its variable. -/
theorem pderiv_rename_of_notMem (e : Fin p → Fin k) {a : Fin k} (ha : ∀ j, e j ≠ a)
    (g : MvPolynomial (Fin p) ℂ) : pderiv a (rename e g) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem => ?_
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename e g hmem)
  exact ha j hj

/-- The pairing of products in disjoint variables is the product of the pairings. -/
theorem pairing_rename_mul (h : n + p = k) (f f' : MvPolynomial (Fin n) ℂ)
    (g g' : MvPolynomial (Fin p) ℂ) :
    pairing (rename (inlIdx h) f * rename (inrIdx h) g)
      (rename (inlIdx h) f' * rename (inrIdx h) g') = pairing f f' * pairing g g' := by
  have hl : Function.Injective (inlIdx (p := p) h) := fun a b hab =>
    Fin.castAdd_injective n p (Fin.cast_injective h hab)
  have hr : Function.Injective (inrIdx (n := n) h) := fun a b hab =>
    Fin.natAdd_injective p n (Fin.cast_injective h hab)
  have hne : ∀ (i : Fin n) (j : Fin p), inlIdx h i ≠ inrIdx h j := fun i j hij => by
    have := congrArg Fin.val hij
    simp only [inlIdx, inrIdx, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hC : ∀ {q} (c : ℂ), (C c : MvPolynomial (Fin q) ℂ) = c • 1 := fun c => by
    rw [smul_eq_C_mul, mul_one]
  induction f using MvPolynomial.induction_on generalizing f' with
  | C c =>
    rw [hC, map_smul, smul_mul_assoc, map_one, one_mul, pairing_smul_left, pairing_smul_left,
      mul_assoc, pairing_one_left]
    congr 1
    induction g using MvPolynomial.induction_on generalizing g' with
    | C d =>
      rw [hC, map_smul, map_one, pairing_smul_left, pairing_smul_left, pairing_one_left,
        pairing_one_left, map_mul, constantCoeff_rename, constantCoeff_rename]
      ring
    | add g₁ g₂ h₁ h₂ => simp only [map_add, pairing_add_left, h₁, h₂, mul_add]
    | mul_X g j hg =>
      rw [map_mul, rename_X, mul_comm (rename (inrIdx h) g), mul_comm g, pairing_X_mul,
        pairing_X_mul, ← hg, pderiv_mul,
        pderiv_rename_of_notMem _ (fun i => hne i j), zero_mul, zero_add, pderiv_rename hr]
  | add f₁ f₂ h₁ h₂ => simp only [map_add, add_mul, pairing_add_left, h₁, h₂]
  | mul_X f i hf =>
    rw [map_mul, rename_X, mul_comm (rename (inlIdx h) f), mul_comm f, mul_assoc, pairing_X_mul,
      pairing_X_mul, ← hf, pderiv_mul, pderiv_rename_of_notMem _ (fun j => (hne i j).symm),
      mul_zero, add_zero, pderiv_rename hl]

/-- The algebra map induced by a matrix on the symmetric algebra. -/
def act (A : Matrix (Fin n) (Fin n) ℝ) : Fock n →ₐ[ℂ] Fock n :=
  subst A

/-- The identity matrix acts as the identity. -/
theorem act_one : act (1 : Matrix (Fin n) (Fin n) ℝ) = AlgHom.id ℂ _ := subst_one

/-- The action respects matrix products. -/
theorem act_mul (A B : Matrix (Fin n) (Fin n) ℝ) : act (A * B) = (act A).comp (act B) :=
  subst_mul A B

/-- A real orthogonal matrix acts by an isometry. -/
theorem inner_act {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : Fock n) : ⟪act A f, act A g⟫_ℂ = ⟪f, g⟫_ℂ :=
  pairing_subst hA _ _

/-- The map induced on symmetric algebras by an injection of variables. -/
def incl (e : Fin n → Fin k) : Fock n →ₐ[ℂ] Fock k :=
  rename e

/-- The multiplication `Sym(ℂⁿ) × Sym(ℂᵖ) → Sym(ℂᵏ)`, bilinear. -/
def mulMap (h : n + p = k) : Fock n →ₗ[ℂ] Fock p →ₗ[ℂ] Fock k :=
  (LinearMap.mul ℂ (Fock k)).compl₁₂ (incl (inlIdx h)).toLinearMap (incl (inrIdx h)).toLinearMap

/-- The multiplication of two elements. -/
theorem mulMap_apply (h : n + p = k) (f : Fock n) (g : Fock p) :
    mulMap h f g = incl (inlIdx h) f * incl (inrIdx h) g := rfl

/-- The inner product of products is the product of the inner products. -/
theorem inner_mulMap (h : n + p = k) (f f' : Fock n) (g g' : Fock p) :
    ⟪mulMap h f g, mulMap h f' g'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ :=
  pairing_rename_mul h f f' g g'

/-- The polynomials of degree at most `j`. -/
def degreeLE (n j : ℕ) : Submodule ℂ (Fock n) where
  carrier := {f | (poly f).totalDegree ≤ j}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_add] at hf hg ⊢
    exact (totalDegree_add _ _).trans (max_le hf hg)
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, map_smul] at hf ⊢
    exact (totalDegree_smul_le _ _).trans hf

/-- Membership in `degreeLE`. -/
theorem mem_degreeLE {j : ℕ} {f : Fock n} : f ∈ degreeLE n j ↔ (poly f).totalDegree ≤ j :=
  Iff.rfl

/-- The unit has degree zero. -/
theorem one_mem_degreeLE (j : ℕ) : (1 : Fock n) ∈ degreeLE n j := by
  rw [mem_degreeLE, map_one, totalDegree_one]
  exact Nat.zero_le j

end Fock

end GlobalKTheory
