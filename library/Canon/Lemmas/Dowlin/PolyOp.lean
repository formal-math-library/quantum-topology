/-
Matrices of polynomials as operators on monomial generators.
-/
import Canon.Lemmas.Homology.MonomialGenerators
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Matrices of polynomials as operators on monomial generators

A matrix of polynomials in variables indexed by `ι`, with rows indexed by `σ` and columns by `τ`,
acts from the free module on the generators `U^m x`, `x : σ`, to that on the generators `U^m y`,
`y : τ`, over the coefficient ring (`MvPolynomial.polyOp`).  This turns the product of matrices
into composition, the scalar matrix of a variable into `MonomialGenerators.mulVar`, and putting
variables to zero in the entries into `MonomialGenerators.killVar`.  A matrix that is homogeneous
for gradings of the generators maps the pieces `MonomialGenerators.piece` to each other.

## Main declarations

* `MvPolynomial.polyOp`, `MvPolynomial.killHom`, `MvPolynomial.IsShift`.
* `MvPolynomial.polyOp_mul`, `MvPolynomial.killVar_comp_polyOp`,
  `MvPolynomial.polyOp_mem_piece`.
-/

open Finset MonomialGenerators

namespace MvPolynomial

variable {k : Type*} [CommRing k] {ι σ τ υ : Type*}

/-- The linear map sending the monomial `U^e` to the generator `U^(m + e) y`. -/
noncomputable def generatorMap (y : τ) (m : ι → ℕ) :
    MvPolynomial ι k →ₗ[k] ((τ × (ι → ℕ)) →₀ k) :=
  (basisMonomials ι k).constr k fun e => Finsupp.single (y, m + ⇑e) 1

/-- The value of `generatorMap` on a monomial. -/
theorem generatorMap_monomial (y : τ) (m : ι → ℕ) (e : ι →₀ ℕ) (c : k) :
    generatorMap y m (monomial e c) = Finsupp.single (y, m + ⇑e) c := by
  have h : monomial e c = c • basisMonomials ι k e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, generatorMap, Module.Basis.constr_basis, Finsupp.smul_single_one]

section Op

variable [Fintype τ]

/-- The operator of a matrix of polynomials on monomial generators, rows indexed by the source. -/
noncomputable def polyOp (M : Matrix σ τ (MvPolynomial ι k)) :
    ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((τ × (ι → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun p => ∑ y, generatorMap y p.2 (M p.1 y)

/-- The value of `polyOp` on a generator. -/
theorem polyOp_single (M : Matrix σ τ (MvPolynomial ι k)) (x : σ) (m : ι → ℕ) (c : k) :
    polyOp M (Finsupp.single (x, m) c) = c • ∑ y, generatorMap y m (M x y) := by
  rw [polyOp, Finsupp.linearCombination_single]

omit [Fintype τ] in
/-- Two linear maps out of the monomial generators agree if they agree on generators. -/
theorem polyOp_ext {f g : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((τ × (ι → ℕ)) →₀ k)}
    (h : ∀ x m, f (Finsupp.single (x, m) 1) = g (Finsupp.single (x, m) 1)) : f = g :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p.1 p.2)

/-- `polyOp` is additive. -/
theorem polyOp_add (M N : Matrix σ τ (MvPolynomial ι k)) :
    polyOp (M + N) = polyOp M + polyOp N :=
  polyOp_ext fun x m => by
    rw [LinearMap.add_apply, polyOp_single, polyOp_single, polyOp_single, ← smul_add,
      ← sum_add_distrib]
    simp only [Matrix.add_apply, map_add]

/-- The operator of the zero matrix is zero. -/
theorem polyOp_zero : polyOp (0 : Matrix σ τ (MvPolynomial ι k)) = 0 :=
  polyOp_ext fun x m => by simp [polyOp_single]

/-- `polyOp` commutes with negation. -/
theorem polyOp_neg (M : Matrix σ τ (MvPolynomial ι k)) : polyOp (-M) = -polyOp M :=
  polyOp_ext fun x m => by simp [polyOp_single, map_neg, sum_neg_distrib]

/-- **Products of matrices compose**, in the order of application. -/
theorem polyOp_mul [Fintype υ] (M : Matrix σ τ (MvPolynomial ι k))
    (N : Matrix τ υ (MvPolynomial ι k)) : polyOp (M * N) = polyOp N ∘ₗ polyOp M := by
  have key : ∀ (y : τ) (m : ι → ℕ) (P : MvPolynomial ι k),
      polyOp N (generatorMap y m P) = ∑ z, generatorMap z m (P * N y z) := by
    intro y m P
    induction P using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [generatorMap_monomial, polyOp_single, smul_sum]
      refine sum_congr rfl fun z _ => ?_
      induction N y z using MvPolynomial.induction_on' with
      | monomial f d =>
        rw [generatorMap_monomial, monomial_mul, generatorMap_monomial, Finsupp.smul_single,
          smul_eq_mul, Finsupp.coe_add, add_assoc]
      | add p q hp hq => rw [map_add, smul_add, hp, hq, mul_add, map_add]
    | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨x, m⟩ := p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, polyOp_single, one_smul, map_sum, key,
    Matrix.mul_apply]
  exact sum_comm

end Op

/-- The operator of the identity matrix is the identity. -/
theorem polyOp_one [Fintype σ] [DecidableEq σ] :
    polyOp (1 : Matrix σ σ (MvPolynomial ι k)) = LinearMap.id :=
  polyOp_ext fun x m => by
    rw [polyOp_single, one_smul, Fintype.sum_eq_single x fun y hy => by
      rw [Matrix.one_apply_ne (Ne.symm hy), map_zero]]
    rw [Matrix.one_apply_eq, ← C_1, ← monomial_zero', generatorMap_monomial,
      Finsupp.coe_zero, add_zero, LinearMap.id_apply]

section Kill

variable [DecidableEq ι]

/-- The operator of a variable is multiplication by it. -/
theorem polyOp_X_smul_one [Fintype σ] [DecidableEq σ] (j : ι) :
    polyOp ((X j : MvPolynomial ι k) • (1 : Matrix σ σ (MvPolynomial ι k))) = mulVar k σ j :=
  polyOp_ext fun x m => by
    rw [polyOp_single, one_smul, Fintype.sum_eq_single x fun y hy => by
      rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hy), smul_zero, map_zero]]
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, X, generatorMap_monomial,
      mulVar_single, Finsupp.single_eq_pi_single]

/-- The operators of matrices commute with the variables. -/
theorem mulVar_comp_polyOp [Fintype σ] [Fintype τ] (M : Matrix σ τ (MvPolynomial ι k)) (j : ι) :
    mulVar k τ j ∘ₗ polyOp M = polyOp M ∘ₗ mulVar k σ j := by
  classical
  rw [← polyOp_X_smul_one, ← polyOp_X_smul_one, ← polyOp_mul, ← polyOp_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-- The endomorphism putting the variables of `Z` to zero. -/
noncomputable def killHom (Z : Finset ι) : MvPolynomial ι k →+* MvPolynomial ι k :=
  (aeval fun i => if i ∈ Z then 0 else X i).toRingHom

/-- `killHom` keeps the monomials free of `Z` and kills the others. -/
theorem killHom_monomial (Z : Finset ι) (e : ι →₀ ℕ) (c : k) :
    killHom Z (monomial e c) = if ∀ i ∈ Z, e i = 0 then monomial e c else 0 := by
  show aeval _ (monomial e c) = _
  rw [aeval_monomial, monomial_eq]
  split_ifs with h
  · congr 1
    refine Finsupp.prod_congr fun i hi => ?_
    rw [if_neg fun hZ => Finsupp.mem_support_iff.1 hi (h i hZ)]
  · push Not at h
    obtain ⟨i, hiZ, hi⟩ := h
    rw [Finsupp.prod, prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by rw [if_pos hiZ,
      zero_pow hi]), mul_zero]

/-- Killing twice is killing the union. -/
theorem killHom_killHom (Z Z' : Finset ι) (P : MvPolynomial ι k) :
    killHom Z' (killHom Z P) = killHom (Z ∪ Z') P := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    simp only [killHom_monomial, Finset.mem_union, or_imp, forall_and]
    split_ifs with h₁ h₂ h₃ <;> simp_all [killHom_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Putting a variable to zero in the generators and in the entries agree. -/
theorem killVar_comp_polyOp [Fintype σ] [Fintype τ] (M : Matrix σ τ (MvPolynomial ι k)) (j : ι) :
    killVar k τ j ∘ₗ polyOp M = polyOp (M.map (killHom {j})) ∘ₗ killVar k σ j := by
  have key : ∀ (y : τ) (m : ι → ℕ) (P : MvPolynomial ι k), killVar k τ j (generatorMap y m P) =
      if m j = 0 then generatorMap y m (killHom {j} P) else 0 := by
    intro y m P
    induction P using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [generatorMap_monomial, killVar_single, killHom_monomial, apply_ite (generatorMap y m),
        generatorMap_monomial, map_zero]
      simp only [Finset.mem_singleton, forall_eq, Pi.add_apply]
      split_ifs <;> first | rfl | omega
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]; split_ifs <;> simp
  refine polyOp_ext fun x m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, polyOp_single, one_smul, map_sum,
    killVar_single]
  simp only [key]
  split_ifs with h
  · rw [polyOp_single, one_smul]
    rfl
  · rw [map_zero, sum_const_zero]

end Kill

/-- The matrix raises the grading by `δ` when a variable lowers it by one: every monomial of the
entry at `x`, `y` has total degree `g' y - g x - δ`. -/
def IsShift [Fintype ι] (g : σ → ℤ) (g' : τ → ℤ) (δ : ℤ) (M : Matrix σ τ (MvPolynomial ι k)) :
    Prop :=
  ∀ x y e, coeff e (M x y) ≠ 0 → g' y - ∑ i, (e i : ℤ) = g x + δ

section Shift

variable [Fintype ι] {g : σ → ℤ} {g' : τ → ℤ} {g'' : υ → ℤ} {δ δ' : ℤ}

/-- Sums of shifts are shifts. -/
theorem IsShift.add {M N : Matrix σ τ (MvPolynomial ι k)} (hM : IsShift g g' δ M)
    (hN : IsShift g g' δ N) : IsShift g g' δ (M + N) := fun x y e h => by
  rw [Matrix.add_apply, coeff_add] at h
  by_cases hm : coeff e (M x y) = 0
  · rw [hm, zero_add] at h
    exact hN x y e h
  · exact hM x y e hm

/-- Products of shifts are shifts. -/
theorem IsShift.mul [Fintype τ] {M : Matrix σ τ (MvPolynomial ι k)}
    {N : Matrix τ υ (MvPolynomial ι k)} (hM : IsShift g g' δ M) (hN : IsShift g' g'' δ' N) :
    IsShift g g'' (δ + δ') (M * N) := fun x z e h => by
  classical
  rw [Matrix.mul_apply, coeff_sum] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hy
  obtain ⟨⟨a, b⟩, hab, h'⟩ := exists_ne_zero_of_sum_ne_zero hy
  rw [Finset.mem_antidiagonal] at hab
  have h1 := hM x y a (left_ne_zero_of_mul h')
  have h2 := hN y z b (right_ne_zero_of_mul h')
  have : (∑ i, (e i : ℤ)) = ∑ i, (a i : ℤ) + ∑ i, (b i : ℤ) := by
    rw [← hab, ← sum_add_distrib]
    simp
  omega

variable [DecidableEq ι]

/-- Killing variables keeps shifts. -/
theorem IsShift.killHom {M : Matrix σ τ (MvPolynomial ι k)} (hM : IsShift g g' δ M)
    (Z : Finset ι) : IsShift g g' δ (M.map (MvPolynomial.killHom Z)) := fun x y e h => by
  refine hM x y e fun h0 => h ?_
  rw [Matrix.map_apply]
  suffices ∀ P : MvPolynomial ι k,
      coeff e (MvPolynomial.killHom Z P) = if ∀ i ∈ Z, e i = 0 then coeff e P else 0 by
    rw [this, h0, ite_self]
  intro P
  induction P using MvPolynomial.induction_on' with
  | monomial f c =>
    rw [killHom_monomial]
    by_cases hf : f = e
    · subst hf
      split_ifs <;> simp
    · split_ifs <;> simp [hf]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]; split_ifs <;> simp

/-- A shift free of the variables of `Z` maps pieces to pieces. -/
theorem polyOp_mem_piece [Fintype σ] [Fintype τ] {M : Matrix σ τ (MvPolynomial ι k)}
    (hM : IsShift g g' δ M) (Z : Finset ι) (hZ : M.map (MvPolynomial.killHom Z) = M) (a : ℤ)
    {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ piece k (fun p : σ × (ι → ℕ) => g p.1 - ∑ i, (p.2 i : ℤ)) Z a) :
    polyOp M c ∈ piece k (fun p : τ × (ι → ℕ) => g' p.1 - ∑ i, (p.2 i : ℤ)) Z (a + δ) := by
  rw [mem_piece] at hc
  rw [← Finsupp.sum_single c, map_finsuppSum]
  refine Submodule.sum_mem _ fun p hp => ?_
  obtain ⟨hpZ, hpa⟩ := hc p (Finsupp.mem_support_iff.1 hp)
  dsimp only
  rw [polyOp_single]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => ?_)
  rw [← support_sum_monomial_coeff (M p.1 y), map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [generatorMap_monomial]
  refine Finsupp.single_mem_supported _ _ ⟨fun i hi => ?_, ?_⟩
  · by_contra hne
    have h0 : M p.1 y = MvPolynomial.killHom Z (M p.1 y) := (congrFun₂ hZ p.1 y).symm
    refine mem_support_iff.1 he ?_
    rw [h0, ← support_sum_monomial_coeff (M p.1 y), map_sum, coeff_sum]
    refine sum_eq_zero fun f _ => ?_
    rw [killHom_monomial]
    split_ifs with hf
    · rw [coeff_monomial, if_neg]
      rintro rfl
      exact hne (by simp [hpZ i hi, hf i hi])
    · exact coeff_zero _
  · have := hM p.1 y e (mem_support_iff.1 he)
    simp only [Pi.add_apply, Nat.cast_add, sum_add_distrib] at *
    omega

end Shift

end MvPolynomial
