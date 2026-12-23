import Canon.FieldTheory.Galois.Resolvent
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.ComputeDegree

open Polynomial UniqueFactorizationMonoid

namespace Polynomial

section FactorizationType

variable {K : Type*} [Field K] [DecidableEq K]

/-- `X²` has one irreducible factor, of degree `1` and multiplicity `2`.
Catalogue: nt-def-factorization-type-of-a-polynomial. -/
theorem factorizationType_X_sq : factorizationType (X ^ 2 : K[X]) = {(1, 2)} := by
  have h : normalizedFactors (X ^ 2 : K[X]) = X ::ₘ {X} := by
    rw [normalizedFactors_pow, normalizedFactors_irreducible irreducible_X,
      monic_X.normalize_eq_self, two_nsmul, Multiset.singleton_add]
  rw [factorizationType, h, Multiset.dedup_cons_of_mem (Multiset.mem_singleton_self X),
    Multiset.dedup_singleton, Multiset.map_singleton, Multiset.count_cons_self,
    Multiset.count_singleton_self, natDegree_X]

/-- Characterisation: for `f ≠ 0`, `∑ (degree × multiplicity)` over the factorization type is
`deg f`. Catalogue: nt-def-factorization-type-of-a-polynomial. -/
theorem sum_factorizationType (f : K[X]) (hf : f ≠ 0) :
    ((factorizationType f).map fun d => d.1 * d.2).sum = f.natDegree := by
  have hdeg : f.natDegree = ((normalizedFactors f).map natDegree).sum := by
    rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors f)]
    exact natDegree_eq_of_degree_eq
      (degree_eq_degree_of_associated (prod_normalizedFactors hf).symm)
  rw [hdeg, Finset.sum_multiset_map_count (normalizedFactors f), Finset.sum_eq_multiset_sum,
    Multiset.toFinset_val, factorizationType, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun g _ => ?_
  simp [Nat.mul_comm]

/-- Degenerate: a constant (including `0`) has the empty factorization type.
Catalogue: nt-def-factorization-type-of-a-polynomial. -/
theorem factorizationType_C (c : K) : factorizationType (C c) = 0 := by
  by_cases hc : c = 0
  · simp [factorizationType, hc]
  · simp [factorizationType, normalizedFactors_of_isUnit (isUnit_C.mpr (IsUnit.mk0 c hc))]

/-- Characterisation: a monic irreducible `p` has factorization type `{(deg p, 1)}`.
Catalogue: nt-def-factorization-type-of-a-polynomial. -/
theorem factorizationType_of_irreducible {p : K[X]} (hp : Irreducible p) (hm : p.Monic) :
    factorizationType p = {(p.natDegree, 1)} := by
  rw [factorizationType, normalizedFactors_irreducible hp, hm.normalize_eq_self,
    Multiset.dedup_singleton, Multiset.map_singleton, Multiset.count_singleton_self]

/-- Characterisation: the product of two distinct monic irreducibles `p, q` has factorization type
`{(deg p, 1), (deg q, 1)}`. Catalogue: nt-def-factorization-type-of-a-polynomial. -/
theorem factorizationType_mul_of_irreducible {p q : K[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hpm : p.Monic) (hqm : q.Monic) (hpq : p ≠ q) :
    factorizationType (p * q) = (p.natDegree, 1) ::ₘ {(q.natDegree, 1)} := by
  have h : normalizedFactors (p * q) = p ::ₘ {q} := by
    rw [normalizedFactors_mul hp.ne_zero hq.ne_zero, normalizedFactors_irreducible hp,
      normalizedFactors_irreducible hq, hpm.normalize_eq_self, hqm.normalize_eq_self,
      Multiset.singleton_add]
  rw [factorizationType, h, Multiset.dedup_cons_of_notMem (by simpa using hpq),
    Multiset.dedup_singleton]
  simp [hpq, hpq.symm]

end FactorizationType

section Resolvent

variable {L ι : Type*} [CommRing L] [Fintype ι] [DecidableEq ι]

/-- Degenerate: with no roots (`n = 0`), `t = 0` and `F(X, t) = X`.
Catalogue: nt-con-galois-resolvent. -/
theorem galoisResolvent_fin_zero (α : Fin 0 → L) : galoisResolvent α = X := by
  simp [galoisResolvent, resolventLinearForm]

/-- For one root `a`, `t = a t₁` and `F(X, t) = X − a t₁`.
Catalogue: nt-con-galois-resolvent. -/
theorem galoisResolvent_fin_one (a : L) :
    galoisResolvent (fun _ : Fin 1 => a) = X - C (MvPolynomial.C a * MvPolynomial.X 0) := by
  simp [galoisResolvent, resolventLinearForm, Equiv.Perm.default_eq]

/-- Characterisation: `F(X, t)` is monic in `X` of degree `n!`.
Catalogue: nt-con-galois-resolvent. -/
theorem galoisResolvent_monic_natDegree [Nontrivial L] (α : ι → L) :
    (galoisResolvent α).Monic ∧ (galoisResolvent α).natDegree = (Fintype.card ι).factorial := by
  constructor
  · exact monic_prod_of_monic _ _ fun τ _ => monic_X_sub_C _
  · rw [galoisResolvent, natDegree_prod_of_monic _ _
      fun (τ : Equiv.Perm ι) _ => monic_X_sub_C (MvPolynomial.rename ⇑τ (resolventLinearForm α))]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      smul_eq_mul, mul_one]

/-- Characterisation: every conjugate `τ·t = ∑ αᵢ t_{τ(i)}` is a root of `F(X, t)`.
Catalogue: nt-con-galois-resolvent. -/
theorem isRoot_galoisResolvent (α : ι → L) (τ : Equiv.Perm ι) :
    (galoisResolvent α).IsRoot (MvPolynomial.rename τ (resolventLinearForm α)) := by
  rw [galoisResolvent, IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ τ) (by rw [eval_sub, eval_X, eval_C, sub_self])

/-- Characterisation: `F(X, t)` does not depend on the order in which the roots are listed,
i.e. `galoisResolvent (α ∘ π) = galoisResolvent α` for every permutation `π`.
Catalogue: nt-con-galois-resolvent. -/
theorem galoisResolvent_comp_perm (α : ι → L) (π : Equiv.Perm ι) :
    galoisResolvent (α ∘ π) = galoisResolvent α := by
  have ht : resolventLinearForm (α ∘ π) = MvPolynomial.rename ⇑π⁻¹ (resolventLinearForm α) := by
    simp only [resolventLinearForm, map_sum, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_X, Function.comp_apply]
    exact Eq.trans (by simp)
      (Equiv.sum_comp π fun x => MvPolynomial.C (α x) * MvPolynomial.X (π⁻¹ x))
  unfold galoisResolvent
  rw [ht]
  refine Fintype.prod_equiv (Equiv.mulRight π⁻¹) _ _ fun τ => ?_
  simp

end Resolvent

/-- Characterisation: when the roots lie in `K` itself, `X − t` (`t = ∑ αᵢ tᵢ`) is an admissible
factor. Catalogue: nt-con-direct-algorithm-for-computing-a-galois-group-via-the-resolv. -/
theorem isResolventFactor_X_sub_linearForm {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (α : ι → K) : IsResolventFactor K α (X - C (resolventLinearForm α)) := by
  refine ⟨monic_X_sub_C _, irreducible_X_sub_C _, ?_⟩
  have hmap : MvPolynomial.map (algebraMap K K) = RingHom.id (MvPolynomial ι K) :=
    RingHom.ext fun p => by simp [MvPolynomial.map_id]
  have h1 : MvPolynomial.rename ⇑(1 : Equiv.Perm ι) (resolventLinearForm α) =
      resolventLinearForm α := by simp
  rw [hmap, Polynomial.map_id]
  calc X - C (resolventLinearForm α)
      = X - C (MvPolynomial.rename ⇑(1 : Equiv.Perm ι) (resolventLinearForm α)) := by rw [h1]
    _ ∣ galoisResolvent α := Finset.dvd_prod_of_mem
        (fun τ : Equiv.Perm ι => X - C (MvPolynomial.rename τ (resolventLinearForm α)))
        (Finset.mem_univ 1)

/-- Non-instance: for `n ≥ 2` roots in `K` the whole resolvent, a product of `n! ≥ 2` linear
factors, is not an admissible choice (it is reducible). Catalogue:
nt-con-direct-algorithm-for-computing-a-galois-group-via-the-resolv. -/
theorem not_isResolventFactor_galoisResolvent {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) (α : ι → K) :
    ¬ IsResolventFactor K α (galoisResolvent α) := by
  rintro ⟨-, hirr, -⟩
  have hprod : galoisResolvent α =
      (X - C (MvPolynomial.rename ⇑(1 : Equiv.Perm ι) (resolventLinearForm α))) *
        ∏ τ ∈ (Finset.univ : Finset (Equiv.Perm ι)).erase 1,
          (X - C (MvPolynomial.rename ⇑τ (resolventLinearForm α))) :=
    (Finset.mul_prod_erase _ (fun τ : Equiv.Perm ι =>
      X - C (MvPolynomial.rename τ (resolventLinearForm α))) (Finset.mem_univ 1)).symm
  rcases hirr.isUnit_or_isUnit hprod with h | h
  · exact not_isUnit_X_sub_C _ h
  · have hdeg := natDegree_eq_zero_of_isUnit h
    rw [natDegree_prod_of_monic _ _ fun (τ : Equiv.Perm ι) _ =>
      monic_X_sub_C (MvPolynomial.rename ⇑τ (resolventLinearForm α))] at hdeg
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem, Finset.mem_univ, Finset.card_univ, Fintype.card_perm] at hdeg
    have h2 := Nat.factorial_le hι
    rw [Nat.factorial_two] at h2
    omega

/-- On the factor `X − (t₁ + 2t₂)` the algorithm outputs the trivial group, the Galois
group of the split polynomial `(x − 1)(x − 2)`. Catalogue:
nt-con-direct-algorithm-for-computing-a-galois-group-via-the-resolv. -/
theorem resolventStabilizer_X_sub_linearForm :
    resolventStabilizer (X - C (resolventLinearForm ![(1 : ℚ), 2])) = ⊥ := by
  rw [eq_bot_iff]
  intro τ hτ
  have hτ' : (X - C (resolventLinearForm ![(1 : ℚ), 2])).map (MvPolynomial.rename τ).toRingHom =
      X - C (resolventLinearForm ![(1 : ℚ), 2]) := hτ
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, sub_right_inj, C_inj] at hτ'
  have key := congrArg (MvPolynomial.eval fun i : Fin 2 => ((i : ℕ) : ℚ)) hτ'
  have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rw [Subgroup.mem_bot]
  rcases hcases (τ 0) with h0 | h0 <;> rcases hcases (τ 1) with h1 | h1 <;>
    norm_num [MvPolynomial.eval_rename, resolventLinearForm, Fin.sum_univ_two, h0, h1] at key
  exact Equiv.ext fun i => by rcases hcases i with rfl | rfl <;> simp [h0, h1]

/-- Characterisation: the whole resolvent is fixed by every `τ ∈ S_n` (its coefficients are
symmetric), so the output is `S_n` when `F` itself is irreducible. Catalogue:
nt-con-direct-algorithm-for-computing-a-galois-group-via-the-resolv. -/
theorem resolventStabilizer_galoisResolvent {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (α : ι → F) : resolventStabilizer (galoisResolvent α) = ⊤ := by
  rw [eq_top_iff]
  intro τ _
  show (galoisResolvent α).map (MvPolynomial.rename τ).toRingHom = galoisResolvent α
  rw [galoisResolvent, Polynomial.map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp

/-- `5` is prime, for the field structure on `ZMod 5`. -/
local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `X³ + X + 1` is irreducible over `F₂`. -/
theorem irreducible_cubic_zmodTwo : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  have hm : (X ^ 3 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have hd : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have h := (mem_roots hm.ne_zero).1 hx
  clear hx
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at h
  revert x
  decide

/-- `X² + 1` is irreducible over `F₃`. -/
theorem irreducible_quadratic_zmodThree : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hm : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by monicity!
  have hd : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have h := (mem_roots hm.ne_zero).1 hx
  clear hx
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at h
  revert x
  decide

/-- `X² + X + 1` is irreducible over `F₅`. -/
theorem irreducible_quadratic_zmodFive : Irreducible (X ^ 2 + X + 1 : (ZMod 5)[X]) := by
  have hm : (X ^ 2 + X + 1 : (ZMod 5)[X]).Monic := by monicity!
  have hd : (X ^ 2 + X + 1 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have h := (mem_roots hm.ne_zero).1 hx
  clear hx
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at h
  revert x
  decide

/-- The data of Example 8.27 exist for `n = 3`: `f₁ = X³ + X + 1` (irreducible mod 2),
`f₂ = X³ + X ≡ X (X² + 1)` mod 3, `f₃ = X³ + X² + X ≡ X (X² + X + 1)` mod 5.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
theorem SymmetricGroupConstruction.nonempty_three : Nonempty (SymmetricGroupConstruction 3) := by
  have hX2 : (X : (ZMod 3)[X]) ≠ X ^ 2 + 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X, show (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!] at this
    omega
  have hX5 : (X ^ 2 + X + 1 : (ZMod 5)[X]) ≠ X := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X, show (X ^ 2 + X + 1 : (ZMod 5)[X]).natDegree = 2 by compute_degree!] at this
    omega
  refine ⟨{ f₁ := X ^ 3 + X + 1, f₂ := X ^ 3 + X, f₃ := X ^ 3 + X ^ 2 + X,
            monic₁ := by monicity!, monic₂ := by monicity!, monic₃ := by monicity!,
            natDegree₁ := by compute_degree!, natDegree₂ := by compute_degree!,
            natDegree₃ := by compute_degree!,
            factorizationType_mod_two := ?_, factorizationType_mod_three := ?_,
            factorizationType_mod_five := ?_ }⟩
  · have hmap : (X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = X ^ 3 + X + 1 := by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [hmap, factorizationType_of_irreducible irreducible_cubic_zmodTwo (by monicity!),
      show (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 by compute_degree!]
  · have hmap : (X ^ 3 + X : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X * (X ^ 2 + 1) := by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
      ring
    rw [hmap, factorizationType_mul_of_irreducible irreducible_X irreducible_quadratic_zmodThree
      monic_X (by monicity!) hX2, natDegree_X,
      show (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!]
    rfl
  · have hmap : (X ^ 3 + X ^ 2 + X : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
        (X ^ 2 + X + 1) * X := by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
      ring
    refine ⟨{(1, 1)}, ?_, Or.inl rfl, by simp⟩
    rw [hmap, factorizationType_mul_of_irreducible irreducible_quadratic_zmodFive irreducible_X
      (by monicity!) monic_X hX5, natDegree_X,
      show (X ^ 2 + X + 1 : (ZMod 5)[X]).natDegree = 2 by compute_degree!]

/-- Condition (a) for Milne's `n = 3` data: `X³ + X + 1` has factorization type `{(3, 1)}`
mod 2 (it is irreducible over `F₂`).
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
theorem factorizationType_map_zmodTwo_cubic :
    factorizationType ((X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = {(3, 1)} := by
  have hmap : (X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = X ^ 3 + X + 1 := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rw [hmap, factorizationType_of_irreducible irreducible_cubic_zmodTwo (by monicity!),
    show (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 by compute_degree!]

/-- Condition (b) for Milne's `n = 3` data: `X³ + X ≡ X (X² + 1)` mod 3 has factorization type
`{(1, 1), (2, 1)}`.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
theorem factorizationType_map_zmodThree_cubic :
    factorizationType ((X ^ 3 + X : ℤ[X]).map (Int.castRingHom (ZMod 3))) =
      {(1, 1), (3 - 1, 1)} := by
  have hX2 : (X : (ZMod 3)[X]) ≠ X ^ 2 + 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X, show (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!] at this
    omega
  have hmap : (X ^ 3 + X : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X * (X ^ 2 + 1) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    ring
  rw [hmap, factorizationType_mul_of_irreducible irreducible_X irreducible_quadratic_zmodThree
    monic_X (by monicity!) hX2, natDegree_X,
    show (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!]
  rfl

/-- Condition (c) for Milne's `n = 3` data: `X³ + X² + X ≡ (X² + X + 1) X` mod 5 has
factorization type `(2, 1) :: {(1, 1)}`.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
theorem factorizationType_map_zmodFive_cubic :
    ∃ s : Multiset (ℕ × ℕ),
      factorizationType ((X ^ 3 + X ^ 2 + X : ℤ[X]).map (Int.castRingHom (ZMod 5))) =
          (2, 1) ::ₘ s ∧
        (Multiset.card s = 1 ∨ Multiset.card s = 2) ∧ ∀ d ∈ s, Odd d.1 ∧ d.2 = 1 := by
  have hX5 : (X ^ 2 + X + 1 : (ZMod 5)[X]) ≠ X := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X, show (X ^ 2 + X + 1 : (ZMod 5)[X]).natDegree = 2 by compute_degree!] at this
    omega
  have hmap : (X ^ 3 + X ^ 2 + X : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
      (X ^ 2 + X + 1) * X := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    ring
  refine ⟨{(1, 1)}, ?_, Or.inl rfl, by simp⟩
  rw [hmap, factorizationType_mul_of_irreducible irreducible_quadratic_zmodFive irreducible_X
    (by monicity!) monic_X hX5, natDegree_X,
    show (X ^ 2 + X + 1 : (ZMod 5)[X]).natDegree = 2 by compute_degree!]

/-- Witness: Milne's data for `n = 3` as an explicit term: `f₁ = X³ + X + 1` (irreducible
mod 2), `f₂ = X³ + X ≡ X (X² + 1)` mod 3, `f₃ = X³ + X² + X ≡ X (X² + X + 1)` mod 5; `n = 3` is
the smallest `n` for which such data exist.
Original citation: Milne, Algebraic Number Theory, Example 8.27.
See more: Conrad, Recognizing Galois groups S_n and A_n, §1 and Theorem 2.1.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
noncomputable def symmetricGroupConstructionThree : SymmetricGroupConstruction 3 where
  f₁ := X ^ 3 + X + 1
  f₂ := X ^ 3 + X
  f₃ := X ^ 3 + X ^ 2 + X
  monic₁ := by monicity!
  monic₂ := by monicity!
  monic₃ := by monicity!
  natDegree₁ := by compute_degree!
  natDegree₂ := by compute_degree!
  natDegree₃ := by compute_degree!
  factorizationType_mod_two := factorizationType_map_zmodTwo_cubic
  factorizationType_mod_three := factorizationType_map_zmodThree_cubic
  factorizationType_mod_five := factorizationType_map_zmodFive_cubic

/-- Non-instance: no data exist for `n ≤ 2`, since (c) forces `deg f₃ ≥ 2 + 1`.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
theorem SymmetricGroupConstruction.isEmpty_of_le_two {n : ℕ} (hn : n ≤ 2) :
    IsEmpty (SymmetricGroupConstruction n) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨s, hs, hcard, hodd⟩ := D.factorizationType_mod_five
  have hmon := D.monic₃.map (Int.castRingHom (ZMod 5))
  have hsum := sum_factorizationType _ hmon.ne_zero
  simp only [hs, Multiset.map_cons, Multiset.sum_cons, D.monic₃.natDegree_map, D.natDegree₃]
    at hsum
  have hpos : 1 ≤ (s.map fun d => d.1 * d.2).sum := by
    obtain ⟨d, hd⟩ : ∃ d, d ∈ s := Multiset.card_pos_iff_exists_mem.mp (by omega)
    have h1 : 1 ≤ d.1 * d.2 := by
      obtain ⟨ho, h2⟩ := hodd d hd
      rw [h2, mul_one]
      exact ho.pos
    exact h1.trans
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun d : ℕ × ℕ => d.1 * d.2) hd))
  omega

/-- Characterisation: `f = −15 f₁ + 10 f₂ + 6 f₃` is monic of degree `n`.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
theorem SymmetricGroupConstruction.monic_polynomial {n : ℕ} (D : SymmetricGroupConstruction n) :
    D.polynomial.Monic ∧ D.polynomial.natDegree = n := by
  have hle : D.polynomial.natDegree ≤ n := by
    unfold SymmetricGroupConstruction.polynomial
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_ <;>
      refine (natDegree_C_mul_le _ _).trans (le_of_eq ?_)
    exacts [D.natDegree₁, D.natDegree₂, D.natDegree₃]
  have c₁ : D.f₁.coeff n = 1 := by
    have h := D.monic₁.coeff_natDegree
    rwa [D.natDegree₁] at h
  have c₂ : D.f₂.coeff n = 1 := by
    have h := D.monic₂.coeff_natDegree
    rwa [D.natDegree₂] at h
  have c₃ : D.f₃.coeff n = 1 := by
    have h := D.monic₃.coeff_natDegree
    rwa [D.natDegree₃] at h
  have hc : D.polynomial.coeff n = 1 := by
    simp only [SymmetricGroupConstruction.polynomial, coeff_add, coeff_C_mul, c₁, c₂, c₃]
    norm_num
  have hdeg : D.polynomial.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hc], hdeg⟩

/-- Characterisation: `f ≡ f₁ mod 2`, `f ≡ f₂ mod 3` and `f ≡ f₃ mod 5`.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
theorem SymmetricGroupConstruction.polynomial_map_mod {n : ℕ} (D : SymmetricGroupConstruction n) :
    D.polynomial.map (Int.castRingHom (ZMod 2)) = D.f₁.map (Int.castRingHom (ZMod 2)) ∧
      D.polynomial.map (Int.castRingHom (ZMod 3)) = D.f₂.map (Int.castRingHom (ZMod 3)) ∧
      D.polynomial.map (Int.castRingHom (ZMod 5)) = D.f₃.map (Int.castRingHom (ZMod 5)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : Int.castRingHom (ZMod 2) (-15) = 1 := by decide
    have h₂ : Int.castRingHom (ZMod 2) 10 = 0 := by decide
    have h₃ : Int.castRingHom (ZMod 2) 6 = 0 := by decide
    rw [SymmetricGroupConstruction.polynomial, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_C, h₁, h₂, h₃]
    simp only [C_1, C_0, one_mul, zero_mul, add_zero]
  · have h₁ : Int.castRingHom (ZMod 3) (-15) = 0 := by decide
    have h₂ : Int.castRingHom (ZMod 3) 10 = 1 := by decide
    have h₃ : Int.castRingHom (ZMod 3) 6 = 0 := by decide
    rw [SymmetricGroupConstruction.polynomial, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_C, h₁, h₂, h₃]
    simp only [C_1, C_0, one_mul, zero_mul, zero_add, add_zero]
  · have h₁ : Int.castRingHom (ZMod 5) (-15) = 0 := by decide
    have h₂ : Int.castRingHom (ZMod 5) 10 = 0 := by decide
    have h₃ : Int.castRingHom (ZMod 5) 6 = 1 := by decide
    rw [SymmetricGroupConstruction.polynomial, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_C, h₁, h₂, h₃]
    simp only [C_1, C_0, one_mul, zero_mul, zero_add]

/-- Agreement: Mathlib's `MvPolynomial.esymm (Fin r) A k` is Milne's `S_k`, the sum over the
`k`-element subsets `{i₁ < ⋯ < i_k}` of `X_{i₁} ⋯ X_{i_k}`; in particular `S₁ = ∑ Xᵢ`,
`S₂ = ∑_{i<j} Xᵢ Xⱼ` and `S_r = X₁ ⋯ X_r`.
Original citation: Milne, Algebraic Number Theory, p. 25.
See more: Conrad, Symmetric polynomials, §1 (definition; s_k after (1.1)); Randal-Williams,
Characteristic classes and K-theory; Bauer, Characteristic classes in topology, geometry, and
algebra.
Catalogue: nt-def-elementary-symmetric-polynomials. -/
theorem esymm_agreement (A : Type*) [CommRing A] (r : ℕ) :
    (∀ k, MvPolynomial.esymm (Fin r) A k =
        ∑ t ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ t, MvPolynomial.X i) ∧
      MvPolynomial.esymm (Fin r) A 1 = ∑ i, MvPolynomial.X i ∧
      MvPolynomial.esymm (Fin r) A 2 =
        ∑ i, ∑ j ∈ Finset.Ioi i, MvPolynomial.X i * MvPolynomial.X j ∧
      MvPolynomial.esymm (Fin r) A r = ∏ i, MvPolynomial.X i := by
  refine ⟨fun k => rfl, MvPolynomial.esymm_one _ _, ?_, ?_⟩
  · rw [MvPolynomial.esymm, Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ => ({x.1, x.2} : Finset (Fin r))) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at h
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact Finset.card_pair h.ne
    · rintro ⟨a, b⟩ h ⟨c, d⟩ h' he
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at h h'
      have ha : a ∈ ({c, d} : Finset (Fin r)) := he ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({c, d} : Finset (Fin r)) :=
        he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hc : c ∈ ({a, b} : Finset (Fin r)) := he ▸ Finset.mem_insert_self c {d}
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      have hac : a = c ∧ b = d := by
        simp only [Fin.ext_iff, Fin.lt_def] at ha hb hc h h' ⊢
        omega
      obtain ⟨rfl, rfl⟩ := hac
      rfl
    · intro s hs
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨⟨x, y⟩, by simpa using h, rfl⟩
      · exact ⟨⟨y, x⟩, by simpa using h, Finset.pair_comm y x⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at h
      rw [Finset.prod_pair h.ne]
  · have h : Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin r))
    rw [MvPolynomial.esymm, h, Finset.sum_singleton]

/-- Agreement: Mathlib's `MvPolynomial.IsSymmetric P` (`rename σ P = P` for all `σ`) is Milne's
condition `P(X_{σ(1)}, …, X_{σ(r)}) = P(X₁, …, X_r)` for every `σ ∈ Sym_r`, the substitution
`Xᵢ ↦ X_{σ(i)}` written as evaluation.
Original citation: Milne, Algebraic Number Theory, p. 25.
See more: Conrad, Symmetric polynomials, §1 (definition; s_k after (1.1)); Randal-Williams,
Characteristic classes and K-theory; Bauer, Characteristic classes in topology, geometry, and
algebra.
Catalogue: nt-def-symmetric-polynomial. -/
theorem isSymmetric_agreement {A : Type*} [CommRing A] {r : ℕ} (P : MvPolynomial (Fin r) A) :
    P.IsSymmetric ↔
      ∀ σ : Equiv.Perm (Fin r), MvPolynomial.aeval (fun i => MvPolynomial.X (σ i)) P = P :=
  forall_congr' fun σ => by rw [MvPolynomial.rename_eq_aeval]; rfl

end Polynomial
