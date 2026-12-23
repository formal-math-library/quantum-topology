/-
Laurent polynomials in two variables as the polynomials in two variables with the variables
inverted: values on the torus, divisibility, repeated factors.
-/
import Canon.Lemmas.APolynomial.Examples
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Laurent polynomials in two variables and polynomials in two variables

The ring `ℂ[μ^±1][λ^±1]` of Laurent polynomials in two variables receives the polynomial ring in
two variables by `APolynomial.toLaurent`, which sends the variable `X 0` to `λ` and `X 1` to `μ`;
every Laurent polynomial is the image of a polynomial up to a power of `λ * μ`.

## Main results

* `APolynomial.torusEval μ lam`: the value of a Laurent polynomial at the point `(μ, lam)` of the
  torus.
* `APolynomial.torusEval_toLaurent`: the value of the image of `p` at the point `(μ, λ)` of the
  torus is the value of `p` at the point `(λ, μ)` of the plane.
* `APolynomial.toLaurent_injective`, `APolynomial.exists_toLaurent_eq`: the map is injective, and
  onto up to powers of `λ * μ`.
* `APolynomial.exists_dvd_pow_of_forall_torusEval`: a Laurent polynomial that vanishes at the
  zeros of `A` in the torus has a power divisible by `A`.
* `APolynomial.associated_of_forall_torusEval_eq_zero_iff`: two Laurent polynomials without
  repeated factors and with the same zeros in the torus differ by a unit.
* `APolynomial.squarefree_toLaurent`: the image of a polynomial without repeated factors has no
  repeated factor.
-/

open scoped LaurentPolynomial

namespace APolynomial

open MvPolynomial

/-- The value at the point `(μ, lam)` of the torus `ℂˣ × ℂˣ` of a Laurent polynomial in two
variables with complex coefficients: the outer variable is replaced by `lam` and the variable of
the coefficients by `μ`. -/
noncomputable def torusEval (μ lam : ℂˣ) : ℂ[T;T⁻¹][T;T⁻¹] →+* ℂ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) μ) lam

/-- The homomorphism from the polynomials in two variables to the Laurent polynomials in two
variables that sends `X 0` to the outer variable and `X 1` to the variable of the coefficients. -/
noncomputable def toLaurent : MvPolynomial (Fin 2) ℂ →+* ℂ[T;T⁻¹][T;T⁻¹] :=
  eval₂Hom (LaurentPolynomial.C.comp LaurentPolynomial.C)
    ![LaurentPolynomial.T 1, LaurentPolynomial.C (LaurentPolynomial.T 1)]

/-- The image of a constant is the constant. -/
theorem toLaurent_C (c : ℂ) :
    toLaurent (C c) = LaurentPolynomial.C (LaurentPolynomial.C c) := by
  simp [toLaurent]

/-- The image of `X 0` is the outer variable. -/
theorem toLaurent_X_zero : toLaurent (X 0) = LaurentPolynomial.T 1 := by
  simp [toLaurent]

/-- The image of `X 1` is the variable of the coefficients. -/
theorem toLaurent_X_one : toLaurent (X 1) = LaurentPolynomial.C (LaurentPolynomial.T 1) := by
  simp [toLaurent]

/-- The value of a power of the outer variable at a point of the torus. -/
theorem torusEval_T (μ lam : ℂˣ) (n : ℤ) :
    torusEval μ lam (LaurentPolynomial.T n) = ((lam ^ n : ℂˣ) : ℂ) :=
  LaurentPolynomial.eval₂_T _ _ n

/-- The value of a coefficient at a point of the torus. -/
theorem torusEval_C (μ lam : ℂˣ) (a : ℂ[T;T⁻¹]) :
    torusEval μ lam (LaurentPolynomial.C a) = LaurentPolynomial.eval₂ (RingHom.id ℂ) μ a :=
  LaurentPolynomial.eval₂_C _ _ a

/-- The value of a power of the variable of the coefficients at a point of the torus. -/
theorem torusEval_C_T (μ lam : ℂˣ) (n : ℤ) :
    torusEval μ lam (LaurentPolynomial.C (LaurentPolynomial.T n)) = ((μ ^ n : ℂˣ) : ℂ) := by
  rw [torusEval_C, LaurentPolynomial.eval₂_T]

/-- The value of a constant at a point of the torus. -/
theorem torusEval_C_C (μ lam : ℂˣ) (c : ℂ) :
    torusEval μ lam (LaurentPolynomial.C (LaurentPolynomial.C c)) = c := by
  rw [torusEval_C, LaurentPolynomial.eval₂_C, RingHom.id_apply]

/-- The value at the point `(μ, λ)` of the torus of the image of a polynomial `p` is the value of
`p` at the point `(λ, μ)` of the plane. -/
theorem torusEval_toLaurent (μ lam : ℂˣ) (p : MvPolynomial (Fin 2) ℂ) :
    torusEval μ lam (toLaurent p) = eval ![(lam : ℂ), (μ : ℂ)] p := by
  have h : (torusEval μ lam).comp toLaurent = eval ![(lam : ℂ), (μ : ℂ)] := by
    apply ringHom_ext
    · intro c
      rw [RingHom.comp_apply, toLaurent_C, torusEval_C_C, eval_C]
    · intro i
      fin_cases i
      · show torusEval μ lam (toLaurent (X 0)) = eval ![(lam : ℂ), (μ : ℂ)] (X 0)
        rw [toLaurent_X_zero, torusEval_T, eval_X]
        simp
      · show torusEval μ lam (toLaurent (X 1)) = eval ![(lam : ℂ), (μ : ℂ)] (X 1)
        rw [toLaurent_X_one, torusEval_C_T, eval_X]
        simp
  exact congrArg (fun f => f p) h

/-- The homomorphism from polynomials to Laurent polynomials is injective. -/
theorem toLaurent_injective : Function.Injective toLaurent := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : p ∈ vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 ≠ 0 ∧ x 1 ≠ 0} := by
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨h0, h1⟩
    have e := torusEval_toLaurent (Units.mk0 (x 1) h1) (Units.mk0 (x 0) h0) p
    rw [hp, map_zero] at e
    rw [PlaneLocus.eq_cons x]
    exact e.symm
  rwa [PlaneLocus.vanishingIdeal_torus, Ideal.mem_bot] at h

/-- The image of the product of the two variables is a unit. -/
theorem isUnit_toLaurent_X_mul_X : IsUnit (toLaurent (X 0 * X 1)) := by
  rw [map_mul, toLaurent_X_zero, toLaurent_X_one]
  exact (LaurentPolynomial.isUnit_T 1).mul ((LaurentPolynomial.isUnit_T 1).map _)

/-- Every Laurent polynomial in two variables is, up to a power of the product of the variables,
the image of a polynomial. -/
theorem exists_toLaurent_eq (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    ∃ (n : ℕ) (p : MvPolynomial (Fin 2) ℂ), toLaurent p = toLaurent (X 0 * X 1) ^ n * A := by
  have hadd : ∀ A B : ℂ[T;T⁻¹][T;T⁻¹],
      (∃ (n : ℕ) (p : MvPolynomial (Fin 2) ℂ), toLaurent p = toLaurent (X 0 * X 1) ^ n * A) →
      (∃ (n : ℕ) (p : MvPolynomial (Fin 2) ℂ), toLaurent p = toLaurent (X 0 * X 1) ^ n * B) →
      ∃ (n : ℕ) (p : MvPolynomial (Fin 2) ℂ),
        toLaurent p = toLaurent (X 0 * X 1) ^ n * (A + B) := by
    rintro A B ⟨n, p, hp⟩ ⟨m, q, hq⟩
    refine ⟨n + m, (X 0 * X 1) ^ m * p + (X 0 * X 1) ^ n * q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hp, hq]
    ring
  induction A using LaurentPolynomial.induction_on' with
  | add A B hA hB => exact hadd A B hA hB
  | C_mul_T i a =>
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, add_mul]
      exact hadd _ _ ha hb
    | C_mul_T j c =>
      refine ⟨i.natAbs + j.natAbs,
        C c * X 1 ^ (j + (i.natAbs + j.natAbs : ℕ)).toNat *
          X 0 ^ (i + (i.natAbs + j.natAbs : ℕ)).toNat, ?_⟩
      have hi : ((i + (i.natAbs + j.natAbs : ℕ)).toNat : ℤ) = i + (i.natAbs + j.natAbs : ℕ) :=
        Int.toNat_of_nonneg (by omega)
      have hj : ((j + (i.natAbs + j.natAbs : ℕ)).toNat : ℤ) = j + (i.natAbs + j.natAbs : ℕ) :=
        Int.toNat_of_nonneg (by omega)
      rw [map_mul, map_mul, map_pow, map_pow, map_mul, toLaurent_C, toLaurent_X_zero,
        toLaurent_X_one, ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_pow,
        LaurentPolynomial.T_pow, ← map_pow, LaurentPolynomial.T_pow, hi, hj, map_mul]
      simp only [mul_one]
      rw [LaurentPolynomial.T_add, LaurentPolynomial.T_add, map_mul]
      ring

/-- The Laurent polynomials in one variable over a unique factorisation domain form a unique
factorisation domain. -/
theorem uniqueFactorizationMonoid_laurent (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] : UniqueFactorizationMonoid R[T;T⁻¹] :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) _

/-- The Laurent polynomials in two variables over the complex numbers form a unique factorisation
domain. -/
theorem uniqueFactorizationMonoid_laurent_laurent :
    UniqueFactorizationMonoid ℂ[T;T⁻¹][T;T⁻¹] :=
  have := uniqueFactorizationMonoid_laurent ℂ
  uniqueFactorizationMonoid_laurent ℂ[T;T⁻¹]

/-- A Laurent polynomial `B` that vanishes at all the zeros of `A` in the torus has a power
divisible by `A`. -/
theorem exists_dvd_pow_of_forall_torusEval {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (h : ∀ μ lam : ℂˣ, torusEval μ lam A = 0 → torusEval μ lam B = 0) : ∃ k : ℕ, A ∣ B ^ k := by
  obtain ⟨n, a, ha⟩ := exists_toLaurent_eq A
  obtain ⟨m, b, hb⟩ := exists_toLaurent_eq B
  have hu := isUnit_toLaurent_X_mul_X
  have hmem : X 0 * X 1 * b ∈ (Ideal.span {a}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x hx
    have hxa : eval x a = 0 := by
      have := (mem_zeroLocus_iff.1 hx) a (Ideal.mem_span_singleton_self a)
      simpa [aeval_eq_eval] using this
    show eval x (X 0 * X 1 * b) = 0
    by_cases h0 : x 0 = 0
    · simp [h0]
    by_cases h1 : x 1 = 0
    · simp [h1]
    have e1 := torusEval_toLaurent (Units.mk0 (x 1) h1) (Units.mk0 (x 0) h0) a
    have e2 := torusEval_toLaurent (Units.mk0 (x 1) h1) (Units.mk0 (x 0) h0) b
    rw [Units.val_mk0, Units.val_mk0, ← PlaneLocus.eq_cons x] at e1 e2
    rw [ha, map_mul, hxa, map_pow] at e1
    have hA : torusEval (Units.mk0 (x 1) h1) (Units.mk0 (x 0) h0) A = 0 :=
      (mul_eq_zero.1 e1).resolve_left (pow_ne_zero _ (hu.map _).ne_zero)
    rw [hb, map_mul, h _ _ hA, mul_zero] at e2
    rw [map_mul, ← e2, mul_zero]
  obtain ⟨k, hk⟩ := hmem
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hk
  refine ⟨k, ?_⟩
  have e : toLaurent (X 0 * X 1) ^ (k + m * k) * B ^ k = toLaurent (X 0 * X 1) ^ n * A *
      toLaurent d := by
    have h1 := congrArg toLaurent hd
    rw [map_pow, map_mul _ (X 0 * X 1) b, hb, map_mul _ a d, ha] at h1
    rw [← h1]
    ring
  have hdvd : A ∣ toLaurent (X 0 * X 1) ^ (k + m * k) * B ^ k :=
    ⟨toLaurent (X 0 * X 1) ^ n * toLaurent d, by rw [e]; ring⟩
  exact ((hu.pow _).dvd_mul_left).1 hdvd

/-- Two Laurent polynomials in two variables without repeated factors and with the same zeros in
the torus differ by a unit. -/
theorem associated_of_forall_torusEval_eq_zero_iff {A B : ℂ[T;T⁻¹][T;T⁻¹]} (hA : Squarefree A)
    (hB : Squarefree B) (h : ∀ μ lam : ℂˣ, torusEval μ lam A = 0 ↔ torusEval μ lam B = 0) :
    Associated A B := by
  have := uniqueFactorizationMonoid_laurent_laurent
  obtain ⟨k, hk⟩ := exists_dvd_pow_of_forall_torusEval fun μ lam => (h μ lam).1
  obtain ⟨j, hj⟩ := exists_dvd_pow_of_forall_torusEval fun μ lam => (h μ lam).2
  exact associated_of_dvd_dvd (hA.isRadical k B hk) (hB.isRadical j A hj)

/-- The image in the Laurent polynomials of a polynomial in two variables without repeated factors
has no repeated factor. -/
theorem squarefree_toLaurent {p : MvPolynomial (Fin 2) ℂ} (hp : Squarefree p) :
    Squarefree (toLaurent p) := by
  have hu := isUnit_toLaurent_X_mul_X
  have hrad : IsRadical (toLaurent p) := by
    intro k y hy
    obtain ⟨m, b, hb⟩ := exists_toLaurent_eq y
    have h1 : toLaurent p ∣ toLaurent (b ^ k) := by
      rw [map_pow, hb, mul_pow]
      exact hy.mul_left _
    obtain ⟨D, hD⟩ := h1
    obtain ⟨j, d, hd⟩ := exists_toLaurent_eq D
    have h2 : (X 0 * X 1) ^ j * b ^ k = p * d := by
      apply toLaurent_injective
      rw [map_mul _ ((X 0 * X 1) ^ j) (b ^ k), map_pow _ (X 0 * X 1) j, hD, map_mul _ p d, hd]
      ring
    have h3 : p ∣ (X 0 * X 1 * b) ^ (j + k) := by
      have : (X 0 * X 1 * b) ^ (j + k) = (X 0 * X 1) ^ j * b ^ k * ((X 0 * X 1) ^ k * b ^ j) := by
        ring
      rw [this, h2]
      exact ⟨d * ((X 0 * X 1) ^ k * b ^ j), by ring⟩
    have h4 : p ∣ X 0 * X 1 * b := hp.isRadical _ _ h3
    have h5 : toLaurent p ∣ toLaurent (X 0 * X 1) ^ (m + 1) * y := by
      have : toLaurent (X 0 * X 1) ^ (m + 1) * y = toLaurent (X 0 * X 1 * b) := by
        rw [map_mul _ (X 0 * X 1) b, hb]
        ring
      rw [this]
      exact map_dvd _ h4
    exact ((hu.pow _).dvd_mul_left).1 h5
  exact hrad.squarefree ((map_ne_zero_iff _ toLaurent_injective).2 hp.ne_zero)

/-- The image of a monomial is a monomial. -/
theorem toLaurent_monomial (n : Fin 2 →₀ ℕ) (c : ℂ) :
    toLaurent (monomial n c) =
      LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T (n 1)) *
        LaurentPolynomial.T (n 0) := by
  rw [monomial_eq, map_mul, toLaurent_C, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, map_mul, map_pow, map_pow, toLaurent_X_zero, toLaurent_X_one, ← map_pow,
    LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, map_mul]
  simp only [mul_one]
  ring

/-- The units of the ring of Laurent polynomials in two variables over the complex numbers are
the monomials `c * μ ^ a * λ ^ b` with `c ≠ 0`. -/
theorem isUnit_iff_exists_monomial {u : ℂ[T;T⁻¹][T;T⁻¹]} :
    IsUnit u ↔ ∃ (c : ℂ) (a b : ℤ), c ≠ 0 ∧
      u = LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
        LaurentPolynomial.T b := by
  constructor
  · intro hu
    obtain ⟨v, huv⟩ := hu.exists_right_inv
    obtain ⟨n, p, hp⟩ := exists_toLaurent_eq u
    obtain ⟨k, q, hq⟩ := exists_toLaurent_eq v
    have h2 : monomial (Finsupp.single (0 : Fin 2) (n + k) + Finsupp.single 1 (n + k)) (1 : ℂ) =
        (X 0 * X 1) ^ (n + k) := by
      rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    have h1 : p * q = (X 0 * X 1) ^ (n + k) := by
      apply toLaurent_injective
      rw [map_mul, hp, hq, map_pow, pow_add]
      linear_combination (toLaurent (X 0 * X 1) ^ n * toLaurent (X 0 * X 1) ^ k) * huv
    rw [← h2] at h1
    obtain ⟨m, c, -, hc, rfl⟩ := dvd_monomial_one_iff_exists.1 (Dvd.intro q h1)
    rw [toLaurent_monomial, map_mul toLaurent (X 0) (X 1), toLaurent_X_zero, toLaurent_X_one,
      mul_pow, LaurentPolynomial.T_pow, ← map_pow, LaurentPolynomial.T_pow] at hp
    refine ⟨c, (m 1 : ℤ) - n, (m 0 : ℤ) - n, hc.ne_zero, ?_⟩
    have h3 : u = LaurentPolynomial.T (-(n : ℤ)) *
        LaurentPolynomial.C (LaurentPolynomial.T (-(n : ℤ))) *
        (LaurentPolynomial.T (↑n * 1) * LaurentPolynomial.C (LaurentPolynomial.T (↑n * 1)) * u) := by
      have e1 : (LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.T (↑n * 1) :
          ℂ[T;T⁻¹][T;T⁻¹]) = 1 := by
        rw [← LaurentPolynomial.T_add]
        simp
      have e2 : (LaurentPolynomial.C (LaurentPolynomial.T (-(n : ℤ))) *
          LaurentPolynomial.C (LaurentPolynomial.T (↑n * 1)) : ℂ[T;T⁻¹][T;T⁻¹]) = 1 := by
        rw [← map_mul, ← LaurentPolynomial.T_add]
        simp
      linear_combination (-(u * LaurentPolynomial.C (LaurentPolynomial.T (-(n : ℤ))) *
        LaurentPolynomial.C (LaurentPolynomial.T (↑n * 1)))) * e1 - u * e2
    rw [h3, ← hp, sub_eq_add_neg, sub_eq_add_neg, LaurentPolynomial.T_add,
      LaurentPolynomial.T_add]
    simp only [map_mul]
    ring
  · rintro ⟨c, a, b, hc, rfl⟩
    exact ((((isUnit_iff_ne_zero.2 hc).map _).mul (LaurentPolynomial.isUnit_T a)).map _).mul
      (LaurentPolynomial.isUnit_T b)

/-- The Zariski closure in the torus, for the Laurent polynomials, is the Zariski closure in the
plane met with the torus: for a set `S` of points of the plane with nonzero coordinates, the
point `(λ, μ)` lies in the closure of `S` in the plane exactly when every Laurent polynomial that
vanishes at the points of `S` vanishes at `(μ, λ)`. -/
theorem mem_zeroLocus_vanishingIdeal_iff_forall_torusEval {S : Set (Fin 2 → ℂ)}
    (hS : ∀ v ∈ S, v 0 ≠ 0 ∧ v 1 ≠ 0) (μ lam : ℂˣ) :
    ![(lam : ℂ), (μ : ℂ)] ∈ zeroLocus ℂ (vanishingIdeal ℂ S) ↔
      ∀ B : ℂ[T;T⁻¹][T;T⁻¹],
        (∀ μ' lam' : ℂˣ, ![(lam' : ℂ), (μ' : ℂ)] ∈ S → torusEval μ' lam' B = 0) →
          torusEval μ lam B = 0 := by
  have hu := isUnit_toLaurent_X_mul_X
  constructor
  · intro h B hB
    obtain ⟨n, b, hb⟩ := exists_toLaurent_eq B
    have hbS : b ∈ vanishingIdeal ℂ S := by
      rw [mem_vanishingIdeal_iff]
      intro v hv
      obtain ⟨h0, h1⟩ := hS v hv
      have e := torusEval_toLaurent (Units.mk0 (v 1) h1) (Units.mk0 (v 0) h0) b
      rw [Units.val_mk0, Units.val_mk0, ← PlaneLocus.eq_cons v] at e
      have hv' : ![((Units.mk0 (v 0) h0 : ℂˣ) : ℂ), ((Units.mk0 (v 1) h1 : ℂˣ) : ℂ)] ∈ S := by
        rw [Units.val_mk0, Units.val_mk0, ← PlaneLocus.eq_cons v]
        exact hv
      show eval v b = 0
      rw [← e, hb, map_mul, hB _ _ hv', mul_zero]
    have e2 : eval ![(lam : ℂ), (μ : ℂ)] b = 0 := by
      simpa [aeval_eq_eval] using (mem_zeroLocus_iff.1 h) b hbS
    rw [← torusEval_toLaurent, hb, map_mul, map_pow] at e2
    exact (mul_eq_zero.1 e2).resolve_left (pow_ne_zero _ (hu.map _).ne_zero)
  · intro h
    rw [mem_zeroLocus_iff]
    intro p hp
    rw [mem_vanishingIdeal_iff] at hp
    have e := h (toLaurent p) fun μ' lam' hv => by
      rw [torusEval_toLaurent]
      exact hp _ hv
    rw [torusEval_toLaurent] at e
    simpa [aeval_eq_eval] using e

/-- The polynomial `X 1 - 1` over the complex numbers has no repeated factor. -/
theorem squarefree_X_one_sub_one : Squarefree (X 1 - 1 : MvPolynomial (Fin 2) ℂ) := by
  refine (PlaneLocus.irreducible_of_coeff_single_eq_one ?_ 1 ?_).squarefree
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact max_le le_rfl (Nat.zero_le _)
  · rw [coeff_sub, coeff_one, if_neg (PlaneLocus.zero_ne_single 1), sub_zero, coeff_X, if_pos rfl]

/-- The Laurent polynomial `λ - 1` has no repeated factor. -/
theorem squarefree_T_sub_one :
    Squarefree (LaurentPolynomial.T 1 - 1 : ℂ[T;T⁻¹][T;T⁻¹]) := by
  have h := squarefree_toLaurent PlaneLocus.squarefree_X_sub_one
  rwa [map_sub, toLaurent_X_zero, map_one] at h

/-- The Laurent polynomial `μ - 1` has no repeated factor. -/
theorem squarefree_C_T_sub_one :
    Squarefree (LaurentPolynomial.C (LaurentPolynomial.T 1) - 1 : ℂ[T;T⁻¹][T;T⁻¹]) := by
  have h := squarefree_toLaurent squarefree_X_one_sub_one
  rwa [map_sub, toLaurent_X_one, map_one] at h

/-- The value of `λ - 1` at a point of the torus. -/
theorem torusEval_T_one_sub_one (μ lam : ℂˣ) :
    torusEval μ lam (LaurentPolynomial.T 1 - 1) = (lam : ℂ) - 1 := by
  rw [map_sub, torusEval_T, map_one]
  simp

/-- The value of `μ - 1` at a point of the torus. -/
theorem torusEval_C_T_one_sub_one (μ lam : ℂˣ) :
    torusEval μ lam (LaurentPolynomial.C (LaurentPolynomial.T 1) - 1) = (μ : ℂ) - 1 := by
  rw [map_sub, torusEval_C_T, map_one]
  simp

end APolynomial
