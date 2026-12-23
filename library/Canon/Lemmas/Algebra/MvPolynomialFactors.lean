/-
Factors of multivariate polynomials.
-/
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Factors of multivariate polynomials

## Main results

* `MvPolynomial.dvd_of_prime_of_forall_eval_eq_zero`: over an algebraically closed field a
  polynomial that vanishes on the zero set of a prime polynomial is divisible by it.
* `MvPolynomial.irreducible_of_isHomogeneous_two`: a primitive form of degree 2 that is no product
  of two linear forms is irreducible.
* `MvPolynomial.aeval_update_eq_self_of_dvd`: a substitution of one variable fixes the factors of
  a nonzero polynomial free of that variable.
* `MvPolynomial.eval_add_eval_neg`, `MvPolynomial.eval_smul_of_isHomogeneous`: parity and scaling.
-/

namespace MvPolynomial

variable {σ R K : Type*}

/-- Over an algebraically closed field, a polynomial that vanishes on the zero set of a prime
polynomial is divisible by it. -/
theorem dvd_of_prime_of_forall_eval_eq_zero [Finite σ] [Field K] [IsAlgClosed K]
    {f p : MvPolynomial σ K} (hf : Prime f) (h : ∀ x : σ → K, eval x f = 0 → eval x p = 0) :
    f ∣ p := by
  have hI : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have hp : p ∈ vanishingIdeal K (zeroLocus K (Ideal.span {f})) := fun x hx => by
    rw [aeval_eq_eval]
    exact h x (by simpa [aeval_eq_eval] using hx f (Ideal.mem_span_singleton_self f))
  rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hp
  exact Ideal.mem_span_singleton.1 hp

section CommRing

variable [CommRing R]

/-- Substituting for one variable fixes a polynomial free of that variable. -/
theorem aeval_update_eq_self [DecidableEq σ] {p : MvPolynomial σ R} {i : σ}
    (hp : p.degreeOf i = 0) (q : MvPolynomial σ R) :
    aeval (Function.update X i q) p = p := by
  conv_rhs => rw [← aeval_X_left_apply p]
  refine eval₂Hom_congr' rfl (fun j hj _ => Function.update_of_ne ?_ _ _) rfl
  rintro rfl
  obtain ⟨d, hd, hj⟩ := (mem_vars_iff_mem_support _).1 hj
  exact Finsupp.mem_support_iff.1 hj
    (Nat.le_zero.1 ((monomial_le_degreeOf j hd).trans hp.le))

/-- Substituting a constant for a variable gives a polynomial free of that variable. -/
theorem degreeOf_aeval_update_C [DecidableEq σ] (p : MvPolynomial σ R) (i : σ) (c : R) :
    (aeval (Function.update X i (C c)) p).degreeOf i = 0 := by
  refine Nat.le_zero.1 ((degreeOf_le_iff).2 fun d hd => ?_)
  by_contra h
  replace h : i ∈ (aeval (Function.update X i (C c)) p).vars :=
    (mem_vars_iff_mem_support _).2 ⟨d, hd, Finsupp.mem_support_iff.2 fun h0 => h h0.le⟩
  obtain ⟨j, -, hj⟩ := mem_vars_bind₁ (Function.update X i (C c)) p h
  by_cases hji : j = i
  · subst hji
    simp at hj
  · rw [Function.update_of_ne hji] at hj
    rcases subsingleton_or_nontrivial R with hR | hR
    · simp [Subsingleton.elim (X j : MvPolynomial σ R) 0] at hj
    · rw [vars_X, Finset.mem_singleton] at hj
      exact hji hj.symm

variable [IsDomain R]

/-- A substitution of one variable fixes the factors of a nonzero polynomial free of that
variable. -/
theorem aeval_update_eq_self_of_dvd [DecidableEq σ] {p q : MvPolynomial σ R} {i : σ} (hq : q ≠ 0)
    (h : p ∣ q) (hd : q.degreeOf i = 0) (r : MvPolynomial σ R) :
    aeval (Function.update X i r) p = p := by
  obtain ⟨s, rfl⟩ := h
  refine aeval_update_eq_self ?_ r
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)] at hd
  omega

omit [IsDomain R] in
/-- A form of degree 1 is a linear form. -/
theorem exists_eq_sum_of_isHomogeneous_one [Fintype σ] {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous 1) : ∃ a : σ → R, p = ∑ i, C (a i) * X i := by
  have h : p ∈ Submodule.span R (Set.range (X : σ → MvPolynomial σ R)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h
  exact ⟨a, by simp only [← ha, smul_eq_C_mul]⟩

/-- A primitive form of degree 2 that is no product of two linear forms is irreducible. -/
theorem irreducible_of_isHomogeneous_two [Fintype σ] {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous 2) (hprim : ∀ r, C r ∣ p → IsUnit r)
    (hlin : ∀ a b : σ → R, p ≠ (∑ i, C (a i) * X i) * ∑ i, C (b i) * X i) : Irreducible p := by
  classical
  have hp0 : p ≠ 0 := fun h => hlin 0 0 (by simp [h])
  have hdeg : p.totalDegree = 2 := hp.totalDegree hp0
  refine ⟨fun hu => ?_, fun l m hlm => ?_⟩
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    simp [hr] at hdeg
  have hl0 : l ≠ 0 := fun h => hp0 (by rw [hlm, h, zero_mul])
  have hm0 : m ≠ 0 := fun h => hp0 (by rw [hlm, h, mul_zero])
  rw [hlm, totalDegree_mul_of_isDomain hl0 hm0] at hdeg
  have hunit : ∀ {a b : MvPolynomial σ R}, p = a * b → a.totalDegree = 0 → IsUnit a := by
    intro a b hab ha
    rw [totalDegree_eq_zero_iff_eq_C] at ha
    rw [ha] at hab ⊢
    exact (hprim _ ⟨b, hab⟩).map C
  by_cases hl : l.totalDegree = 0
  · exact Or.inl (hunit hlm hl)
  by_cases hm : m.totalDegree = 0
  · exact Or.inr (hunit (hlm.trans (mul_comm l m)) hm)
  exfalso
  have split : ∀ q : MvPolynomial σ R, q.totalDegree = 1 →
      q = C (coeff 0 q) + homogeneousComponent 1 q := by
    intro q hq
    conv_lhs => rw [← sum_homogeneousComponent q, hq]
    simp [Finset.sum_range_succ]
  obtain ⟨a, b⟩ : l.totalDegree = 1 ∧ m.totalDegree = 1 := ⟨by omega, by omega⟩
  set l₁ := homogeneousComponent 1 l with hl₁
  set m₁ := homogeneousComponent 1 m with hm₁
  set x := coeff 0 l
  set y := coeff 0 m
  have h1 : (C x * m₁ + C y * l₁).IsHomogeneous 1 :=
    ((homogeneousComponent_isHomogeneous 1 m).C_mul x).add
      ((homogeneousComponent_isHomogeneous 1 l).C_mul y)
  have h2 : (l₁ * m₁).IsHomogeneous 2 :=
    (homogeneousComponent_isHomogeneous 1 l).mul (homogeneousComponent_isHomogeneous 1 m)
  have e : p = C (x * y) + (C x * m₁ + C y * l₁) + l₁ * m₁ := by
    rw [hlm, split l a, split m b, C_mul]
    ring
  have e0 := congrArg (homogeneousComponent 0) e
  have e1 := congrArg (homogeneousComponent 1) e
  have e2 := congrArg (homogeneousComponent 2) e
  simp only [map_add, homogeneousComponent_of_mem hp,
    homogeneousComponent_of_mem (isHomogeneous_C σ (x * y)), homogeneousComponent_of_mem h1,
    homogeneousComponent_of_mem h2] at e0 e1 e2
  norm_num at e0 e1 e2
  have hxy : x = 0 ∧ y = 0 := by
    rcases e0 with hx | hy
    · refine ⟨hx, ?_⟩
      rw [hx, map_zero, zero_mul, zero_add] at e1
      by_contra hy
      have : l₁ = 0 := (mul_eq_zero.1 e1.symm).resolve_left (by simpa using hy)
      exact hl0 (by rw [split l a]; simp [hx, ← hl₁, this, x])
    · refine ⟨?_, hy⟩
      rw [hy, map_zero, zero_mul, add_zero] at e1
      by_contra hx
      have : m₁ = 0 := (mul_eq_zero.1 e1.symm).resolve_left (by simpa using hx)
      exact hm0 (by rw [split m b]; simp [hy, ← hm₁, this, y])
  obtain ⟨u, hu⟩ := exists_eq_sum_of_isHomogeneous_one (homogeneousComponent_isHomogeneous 1 l)
  obtain ⟨v, hv⟩ := exists_eq_sum_of_isHomogeneous_one (homogeneousComponent_isHomogeneous 1 m)
  exact hlin u v (by rw [← hu, ← hv]; exact e2)

omit [IsDomain R] in
/-- A form scales by the power of its degree. -/
theorem eval_smul_of_isHomogeneous {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (c : R) (x : σ → R) : eval (c • x) p = c ^ n * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    rw [← hp (mem_support_iff.1 hd), Finsupp.weight_apply]
    simp [Finsupp.sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

omit [IsDomain R] in
/-- The sum of the values at `x` and `-x` is twice the value of the components of even degree. -/
theorem eval_add_eval_neg {p : MvPolynomial σ R} {K : ℕ} (hK : p.totalDegree ≤ 2 * K + 1)
    (x : σ → R) :
    eval x p + eval (-x) p =
      2 * ∑ j ∈ Finset.range (K + 1), eval x (homogeneousComponent (2 * j) p) := by
  have h : ∑ i ∈ Finset.range (2 * (K + 1)), homogeneousComponent i p = p := by
    conv_rhs => rw [← sum_homogeneousComponent p]
    exact (Finset.sum_subset (by simp; omega) fun i _ hi =>
      homogeneousComponent_eq_zero _ _ (by simpa using hi)).symm
  have hs : ∀ m, ∑ i ∈ Finset.range (2 * m), (eval x (homogeneousComponent i p) +
      eval (-x) (homogeneousComponent i p)) =
      2 * ∑ j ∈ Finset.range m, eval x (homogeneousComponent (2 * j) p) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [← neg_one_smul R x,
        eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous _ p)]
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
  rw [← hs (K + 1), Finset.sum_add_distrib, ← map_sum, ← map_sum, h]

end CommRing

end MvPolynomial
