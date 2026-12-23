/-
Separation of monomial factors and of ranks over rational functions in the roots of `q` and `t`.
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Generic parameters

Here `u` and `v` are the variables of the field of rational functions over `ℚ`.

## Main results

* `DAHA.TypeA.monomial_factor_unique`: a monomial times a polynomial in `u^m`, `v²` with constant
  term `1` determines both.
* `DAHA.TypeA.eval₂Hom_variables_injective`: `u` and `v` are independent over `ℤ`.
* `DAHA.TypeA.sum_sq_pow_ne_zero`: `1 + t + ⋯ + t^n ≠ 0`.
* `DAHA.TypeA.eq_of_eval_rank_ge`: a polynomial in `a` over `ℤ[q][t, t⁻¹]` is determined by its
  values at `a = -t^N` for all large `N`.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- The substitution `q = X^m`, `t = Y²`. -/
def powerSubst (m : ℕ) : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℚ :=
  eval₂Hom (Int.castRingHom _) ![X 0 ^ m, X 1 ^ 2]

/-- The coefficients of a substituted polynomial. -/
theorem coeff_powerSubst {m : ℕ} (hm : 0 < m) (p : MvPolynomial (Fin 2) ℤ) (d : Fin 2 →₀ ℕ) :
    coeff (Finsupp.single 0 (m * d 0) + Finsupp.single 1 (2 * d 1)) (powerSubst m p) =
      ((coeff d p : ℤ) : ℚ) := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial b c =>
    have hb : powerSubst m (monomial b c) =
        monomial (Finsupp.single 0 (m * b 0) + Finsupp.single 1 (2 * b 1)) (c : ℚ) := by
      rw [powerSubst, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        show Int.castRingHom (MvPolynomial (Fin 2) ℚ) c = MvPolynomial.C (c : ℚ) from
          (map_intCast _ c).symm]
      rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul, ← pow_mul,
        X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one, mul_one]
    rw [hb, coeff_monomial, coeff_monomial]
    by_cases h : b = d
    · simp [h]
    · rw [if_neg h, if_neg fun h' => h ?_]
      · simp
      · ext i
        fin_cases i
        · exact Nat.eq_of_mul_eq_mul_left hm (by simpa using congrArg (fun f => f 0) h')
        · exact Nat.eq_of_mul_eq_mul_left two_pos (by simpa using congrArg (fun f => f 1) h')

/-- The substitution keeps the constant term. -/
theorem coeff_zero_powerSubst {m : ℕ} (hm : 0 < m) (p : MvPolynomial (Fin 2) ℤ) :
    coeff 0 (powerSubst m p) = ((coeff 0 p : ℤ) : ℚ) := by
  simpa using coeff_powerSubst hm p 0

/-- The substitution is injective. -/
theorem powerSubst_injective {m : ℕ} (hm : 0 < m) : Function.Injective (powerSubst m) :=
  fun p p' h => MvPolynomial.ext p p' fun d => by
    have h1 := coeff_powerSubst hm p d
    rw [h, coeff_powerSubst hm p' d] at h1
    exact_mod_cast h1.symm

variable {u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
include hu hv

/-- The value of an integer polynomial at `q = u^m`, `t = v²`. -/
theorem eval₂_eq_algebraMap_powerSubst (m : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    eval₂ (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ)))
        ![((u ^ m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2]
        p =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (powerSubst m p) := by
  refine RingHom.congr_fun (f := eval₂Hom _ _) (g := (algebraMap (MvPolynomial (Fin 2) ℚ)
    (FractionRing (MvPolynomial (Fin 2) ℚ))).comp (powerSubst m)) ?_ p
  refine MvPolynomial.ringHom_ext (fun r => by simp [powerSubst]) fun i => ?_
  fin_cases i <;> simp [powerSubst, hu, hv]

/-- A monomial times a polynomial in `q = u^m`, `t = v²` with non-zero constant term determines its
two exponents and the polynomial. -/
theorem monomial_factor_unique_of_ne_zero {m : ℕ} (hm : 0 < m) {a b a' b' : ℤ}
    {p p' : MvPolynomial (Fin 2) ℤ} (hp : coeff 0 p ≠ 0) (hp' : coeff 0 p' ≠ 0)
    (h : ((u ^ a * v ^ b : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)) *
        eval₂ (Int.castRingHom _)
          ![((u ^ m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
            FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2]
          p =
      ((u ^ a' * v ^ b' : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)) *
        eval₂ (Int.castRingHom _)
          ![((u ^ m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
            FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2]
          p') :
    a = a' ∧ b = b' ∧ p = p' := by
  simp only [eval₂_eq_algebraMap_powerSubst hu hv] at h
  set A := powerSubst m p
  set B := powerSubst m p'
  have hA : coeff 0 A ≠ 0 := by simp [A, coeff_zero_powerSubst hm, hp]
  have hB : coeff 0 B ≠ 0 := by simp [B, coeff_zero_powerSubst hm, hp']
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (a - a') ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨i', hi'⟩ : ∃ i : ℕ, (i : ℤ) = (a' - a) ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨j, hj⟩ : ∃ i : ℕ, (i : ℤ) = (b - b') ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  obtain ⟨j', hj'⟩ : ∃ i : ℕ, (i : ℤ) = (b' - b) ⊔ 0 := ⟨_, Int.toNat_of_nonneg le_sup_right⟩
  have e1 : u ^ (i : ℤ) * v ^ (j : ℤ) =
      u ^ ((i : ℤ) - a) * v ^ ((j : ℤ) - b) * (u ^ a * v ^ b) := by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]; congr 2 <;> ring
  have e2 : u ^ (i' : ℤ) * v ^ (j' : ℤ) =
      u ^ ((i : ℤ) - a) * v ^ ((j : ℤ) - b) * (u ^ a' * v ^ b') := by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    congr 2 <;> omega
  have hpoly : monomial (Finsupp.single 0 i + Finsupp.single 1 j) (1 : ℚ) * A =
      monomial (Finsupp.single 0 i' + Finsupp.single 1 j') (1 : ℚ) * B := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 2) ℚ)) ?_
    have hmon : ∀ i j : ℕ, algebraMap _ (FractionRing (MvPolynomial (Fin 2) ℚ))
        (monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) (1 : ℚ)) =
          ((u ^ (i : ℤ) * v ^ (j : ℤ) : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
            FractionRing (MvPolynomial (Fin 2) ℚ)) := fun i j => by
      simp [hu, hv, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul]
    rw [map_mul, map_mul, hmon, hmon, e1, e2, Units.val_mul (_ * _), Units.val_mul (_ * _),
      mul_assoc, mul_assoc, h]
  have hle : ∀ {d d' : Fin 2 →₀ ℕ} {A B : MvPolynomial (Fin 2) ℚ}, coeff 0 A ≠ 0 →
      monomial d 1 * A = monomial d' 1 * B → d' ≤ d := fun {d d' A B} hA h => by
    have h' := congrArg (coeff d) h
    rw [coeff_monomial_mul', coeff_monomial_mul', if_pos le_rfl, tsub_self, one_mul] at h'
    by_contra hne
    rw [if_neg hne] at h'
    exact hA h'
  have hd := le_antisymm (hle hA hpoly) (hle hB hpoly.symm)
  rw [hd] at hpoly
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hd
  simp at h0 h1
  exact ⟨by omega, by omega, powerSubst_injective hm
    (mul_left_cancel₀ (monomial_eq_zero.not.2 one_ne_zero) hpoly)⟩

/-- A monomial times a polynomial in `q = u^m`, `t = v²` with constant term `1` determines its two
exponents and the polynomial. -/
theorem monomial_factor_unique {m : ℕ} (hm : 0 < m) {a b a' b' : ℤ}
    {p p' : MvPolynomial (Fin 2) ℤ} (hp : coeff 0 p = 1) (hp' : coeff 0 p' = 1)
    (h : ((u ^ a * v ^ b : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)) *
        eval₂ (Int.castRingHom _)
          ![((u ^ m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
            FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2]
          p =
      ((u ^ a' * v ^ b' : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)) *
        eval₂ (Int.castRingHom _)
          ![((u ^ m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
            FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2]
          p') :
    a = a' ∧ b = b' ∧ p = p' :=
  monomial_factor_unique_of_ne_zero hu hv hm (hp ▸ one_ne_zero) (hp' ▸ one_ne_zero) h

/-- No nonzero integer polynomial vanishes at the variables. -/
theorem eval₂Hom_variables_injective :
    Function.Injective (eval₂Hom (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ)))
      ![(u : FractionRing (MvPolynomial (Fin 2) ℚ)), (v : _)]) := by
  have h : ∀ p : MvPolynomial (Fin 2) ℤ,
      eval₂Hom (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ)))
        ![(u : FractionRing (MvPolynomial (Fin 2) ℚ)), (v : _)] p =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.map (Int.castRingHom ℚ) p) :=
    fun p => RingHom.congr_fun (f := eval₂Hom _ _)
      (g := (algebraMap (MvPolynomial (Fin 2) ℚ) _).comp (MvPolynomial.map (Int.castRingHom ℚ)))
      (MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp [hu, hv]) p
  intro p p' hp
  rw [h, h] at hp
  exact MvPolynomial.map_injective _ Int.cast_injective (IsFractionRing.injective _ _ hp)

omit hu hv in
/-- A family at which no nonzero integer polynomial vanishes is algebraically independent. -/
theorem algebraicIndependent_of_injective {K : Type*} [Field K] {x : Fin 2 → K}
    (h : Function.Injective (eval₂Hom (Int.castRingHom K) x)) : AlgebraicIndependent ℤ x := by
  rw [algebraicIndependent_iff_injective_aeval]
  have he : (aeval x : MvPolynomial (Fin 2) ℤ → K) = eval₂Hom (Int.castRingHom K) x :=
    funext fun p => by rw [aeval_def, algebraMap_int_eq, coe_eval₂Hom]
  rw [he]
  exact h

omit hu in
/-- The sum `1 + t + ⋯ + t^n` is not zero for `t = v²`. -/
theorem sum_sq_pow_ne_zero (n : ℕ) :
    ∑ j : Fin (n + 1), ((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (j : ℕ) ≠ 0 := by
  rw [hv]
  simp only [← map_pow, ← map_sum]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => ?_
  have := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) h
  simp at this
  exact Nat.cast_add_one_ne_zero n this

omit hu in
/-- The square of `v` is not `1`. -/
theorem sq_ne_one : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2 ≠ 1 := by
  rw [hv, ← map_pow]
  intro h
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℚ))
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) _ (h.trans (map_one _).symm))
  simp at this

omit hu hv in
/-- A polynomial in `a` over `ℤ[q][t, t⁻¹]` is determined by its values at `a = -t^(n+1)` for
the `n` from any rank `n₀` on. -/
theorem eq_of_eval_rank_ge (n₀ : ℕ) {F G : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (h : ∀ n : ℕ, n₀ ≤ n → F.eval (-LaurentPolynomial.T ((n : ℤ) + 1)) =
      G.eval (-LaurentPolynomial.T ((n : ℤ) + 1))) :
    F = G := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective
    (f := fun k : ℕ =>
      (-LaurentPolynomial.T (((k + n₀ : ℕ) : ℤ) + 1) : LaurentPolynomial (Polynomial ℤ)))
    fun k l hkl => ?_))
  · rintro _ ⟨k, rfl⟩
    exact h (k + n₀) (by omega)
  · have h' := AddMonoidAlgebra.single_left_injective (R := Polynomial ℤ) one_ne_zero
      (neg_injective hkl)
    omega

omit hu hv in
/-- A polynomial in `a` over `ℤ[q][t, t⁻¹]` is determined by its values at `a = -t^(n+1)` for
`n ≥ 1`. -/
theorem eq_of_eval_rank {F G : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (h : ∀ n : ℕ, 1 ≤ n → F.eval (-LaurentPolynomial.T ((n : ℤ) + 1)) =
      G.eval (-LaurentPolynomial.T ((n : ℤ) + 1))) :
    F = G :=
  eq_of_eval_rank_ge 1 h

end DAHA.TypeA
