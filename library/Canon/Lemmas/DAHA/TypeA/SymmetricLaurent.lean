/-
Symmetric Laurent polynomials as invariants of the symmetric group.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Torus
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Symmetric Laurent polynomials

The algebra `DAHA.TypeA.symmetricLaurent` is cut out by the exchanges of neighbouring variables.
It consists of the invariants of all permutations of the variables, which are the quotients of the
symmetric polynomials by the powers of the product of the variables.

## Main results

* `DAHA.TypeA.mem_symmetricLaurent_iff_forall_perm`
* `DAHA.TypeA.mem_symmetricLaurent_iff_exists_isSymmetric`
-/

open MvPolynomial (aeval)

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {f : Laurent K n}

/-- A submonoid with the exchanges of neighbours contains every permutation. -/
theorem mem_of_forall_swap_mem {S : Submonoid (Equiv.Perm (Fin (n + 1)))}
    (h : ∀ i : Fin n, Equiv.swap i.castSucc i.succ ∈ S) (σ : Equiv.Perm (Fin (n + 1))) : σ ∈ S := by
  have hS : ⊤ ≤ S := by
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hS (Submonoid.mem_top σ)

theorem coeff_simpleSwap_apply (i : Fin n) (f : Laurent K n) (a : Exponent n) :
    (simpleSwap i f).coeff a = f.coeff (a ∘ Equiv.swap i.castSucc i.succ) := by
  simp [simpleSwap, AddMonoidAlgebra.domCongr, swapExponent]

/-- **The symmetric Laurent polynomials are the invariants of the symmetric group**: a Laurent
polynomial is one of `DAHA.TypeA.symmetricLaurent` exactly when no permutation of the variables
changes it. -/
theorem mem_symmetricLaurent_iff_forall_perm :
    f ∈ symmetricLaurent K n ↔
      ∀ (σ : Equiv.Perm (Fin (n + 1))) (a : Exponent n), f.coeff (a ∘ σ) = f.coeff a := by
  rw [mem_symmetricLaurent]
  constructor
  · intro h
    let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {σ | ∀ a : Exponent n, f.coeff (a ∘ σ) = f.coeff a}
        one_mem' := fun _ => rfl
        mul_mem' := fun {σ τ} hσ hτ a => (hτ (a ∘ σ)).trans (hσ a) }
    exact mem_of_forall_swap_mem (S := S) fun i a => by rw [← coeff_simpleSwap_apply, h i]
  · intro h i
    ext a
    rw [coeff_simpleSwap_apply, h]

/-- The coefficients of a polynomial as a Laurent polynomial. -/
theorem coeff_aeval_mon (p : MvPolynomial (Fin (n + 1)) K) (d : Fin (n + 1) →₀ ℕ) :
    (aeval (fun j => (mon (eps j) : Laurent K n)) p).coeff (fun j => (d j : ℤ)) = p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    have h : (fun j => (s j : ℤ)) = (fun j => (d j : ℤ)) ↔ s = d :=
      ⟨fun h => Finsupp.ext fun j => by simpa using congrFun h j, fun h => by rw [h]⟩
    simp only [aeval_monomial_eq_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      MvPolynomial.coeff_monomial, h]
  | add p q hp hq => simp [hp, hq]

theorem simpleSwap_aeval (i : Fin n) (p : MvPolynomial (Fin (n + 1)) K) :
    simpleSwap i (aeval (fun j => (mon (eps j) : Laurent K n)) p) =
      aeval (fun j => (mon (eps j) : Laurent K n))
        (MvPolynomial.rename (Equiv.swap i.castSucc i.succ) p) := by
  rw [MvPolynomial.aeval_rename]
  refine DFunLike.congr_fun (f := (simpleSwap i).toAlgHom.comp (aeval _))
    (MvPolynomial.algHom_ext fun j => ?_) p
  have h : (Pi.single j 1 : Exponent n) ∘ Equiv.swap i.castSucc i.succ =
      Pi.single (Equiv.swap i.castSucc i.succ j) 1 := by
    funext l
    simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
  simp [simpleSwap, mon, swapExponent, eps, h]

/-- **The symmetric Laurent polynomials are the quotients of the symmetric polynomials** by the
powers of the product of the variables. -/
theorem mem_symmetricLaurent_iff_exists_isSymmetric :
    f ∈ symmetricLaurent K n ↔ ∃ (m : ℕ) (p : MvPolynomial (Fin (n + 1)) K), p.IsSymmetric ∧
      aeval (fun j => mon (eps j)) p = f * (∏ j, mon (eps j)) ^ m := by
  have hu (i : Fin n) : simpleSwap i (∏ j, mon (eps j) : Laurent K n) = ∏ j, mon (eps j) := by
    have h := simpleSwap_aeval (K := K) i (∏ j, MvPolynomial.X j)
    simpa only [map_prod, MvPolynomial.aeval_X, MvPolynomial.rename_X,
      Equiv.prod_comp (Equiv.swap i.castSucc i.succ) fun j => (mon (eps j) : Laurent K n)] using h
  have hpow (m : ℕ) : (∏ j, mon (eps j) : Laurent K n) ^ m = mon fun _ => m := by
    rw [← Finset.prod_pow, prod_mon_pow]
    refine congrArg mon (funext fun j => ?_)
    simp [eps, Pi.single_apply]
  have key (f : Laurent K n) : ∃ (m : ℕ) (p : MvPolynomial (Fin (n + 1)) K),
      aeval (fun j => mon (eps j)) p = f * (∏ j, mon (eps j)) ^ m := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add f g hf hg =>
      obtain ⟨m, p, hp⟩ := hf
      obtain ⟨l, q, hq⟩ := hg
      refine ⟨m + l, p * (∏ j, MvPolynomial.X j) ^ l + q * (∏ j, MvPolynomial.X j) ^ m, ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.aeval_X, hp, hq]
      ring
    | single a c =>
      refine ⟨Finset.univ.sup fun j => (a j).natAbs,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j =>
          (a j + (Finset.univ.sup fun j => (a j).natAbs : ℕ)).toNat) c, ?_⟩
      rw [aeval_monomial_eq_single, hpow, mon, AddMonoidAlgebra.single_mul_single, mul_one]
      refine congrArg (AddMonoidAlgebra.single · c) (funext fun j => ?_)
      have h := Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)
      rw [Finsupp.equivFunOnFinite_symm_apply_apply, Pi.add_apply]
      omega
  rw [mem_symmetricLaurent]
  constructor
  · intro h
    obtain ⟨m, p, hp⟩ := key f
    let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {σ | MvPolynomial.rename σ p = p}
        one_mem' := MvPolynomial.rename_id_apply p
        mul_mem' := fun {σ τ} hσ hτ => by
          rw [Set.mem_ofPred_eq, Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, hτ, hσ] }
    refine ⟨m, p, mem_of_forall_swap_mem (S := S) fun i => MvPolynomial.ext _ _ fun d => ?_, hp⟩
    rw [← coeff_aeval_mon, ← simpleSwap_aeval, hp, map_mul, map_pow, hu, h i, ← hp,
      coeff_aeval_mon]
  · rintro ⟨m, p, hp, h⟩ i
    have h1 := simpleSwap_aeval (K := K) i p
    rw [hp, h, map_mul, map_pow, hu] at h1
    refine IsUnit.mul_right_cancel (IsUnit.of_mul_eq_one (mon fun _ => -(m : ℤ)) ?_) h1
    rw [hpow, mon, mon, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
    exact congrArg (AddMonoidAlgebra.single · 1) (funext fun _ => add_neg_cancel _)

end DAHA.TypeA
