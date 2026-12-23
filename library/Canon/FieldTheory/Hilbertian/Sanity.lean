import Canon.FieldTheory.Hilbertian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimeField
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Algebra.ZMod

open Polynomial

namespace FieldTheory.Hilbertian.Sanity

/-- Test for the prime field (Mathlib's `⊥ : Subfield k`): the prime field of `ℚ` is `ℚ`, the
prime field of `𝔽_p` is `𝔽_p`, `ℚ` has characteristic `0` and contains no copy of `𝔽_p` (there is
no ring map `𝔽_p → ℚ`), and `𝔽_p` has characteristic `p`. -/
theorem primeField_test (p : ℕ) [Fact p.Prime] :
    (⊥ : Subfield ℚ) = ⊤ ∧ (⊥ : Subfield (ZMod p)) = ⊤ ∧ ringChar ℚ = 0 ∧
      ringChar (ZMod p) = p ∧ IsEmpty (ZMod p →+* ℚ) := by
  refine ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, ringChar.eq_zero,
    ZMod.ringChar_zmod_n p, ⟨fun φ ↦ ?_⟩⟩
  have h := map_natCast φ p
  rw [ZMod.natCast_self, map_zero] at h
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h.symm)

variable {k : Type*} [Field k]

/-- An irreducible `f ∈ k[t][x]` of positive `x`-degree whose `x`-derivative is nonzero
is separable in `x` over `k(t)` (Gauss's lemma, then irreducible over a field). -/
theorem separable_map_ratFunc {f : k[X][X]} (hf : Irreducible f) (hd : 0 < f.natDegree)
    (hder : derivative f ≠ 0) : (f.map (algebraMap k[X] (RatFunc k))).Separable := by
  have hirr := ((hf.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc k)).mp hf
  rw [separable_iff_derivative_ne_zero hirr, derivative_map]
  exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective k[X] (RatFunc k))).mpr hder

/-- `t ∉ (t)²` in `k[t]`. -/
theorem X_notMem_span_sq : (X : k[X]) ∉ Ideal.span {(X : k[X])} ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  have := natDegree_le_of_dvd h X_ne_zero
  simp at this

/-- Eisenstein's criterion at the prime `t` of `k[t]` for a monic quadratic in `x`. -/
theorem irreducible_of_eisenstein_X {f : k[X][X]} (hm : f.Monic) (hd : f.natDegree = 2)
    (h1 : f.coeff 1 ∈ Ideal.span {(X : k[X])}) (h0 : f.coeff 0 ∈ Ideal.span {(X : k[X])})
    (h0' : f.coeff 0 ∉ Ideal.span {(X : k[X])} ^ 2) : Irreducible f := by
  have hP : (Ideal.span {(X : k[X])}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  refine IsEisensteinAt.irreducible ⟨?_, ?_, h0'⟩ hP hm.isPrimitive (by omega)
  · rw [hm.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro n hn
    rw [hd] at hn
    interval_cases n <;> assumption

/-- A monic quadratic `x² + b x + c` has degree `2`. -/
theorem natDegree_X_sq_add {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c : R[X]).natDegree = 2 := by
  simpa using natDegree_quadratic (R := R) (b := b) (c := c) one_ne_zero

/-- `x² + t x + t` is irreducible in `k[t, x]` (Eisenstein at `t`). -/
theorem irreducible_X_sq_add_t :
    Irreducible (X ^ 2 + C (X : k[X]) * X + C X : k[X][X]) := by
  have hd := natDegree_X_sq_add (X : k[X]) X
  have hm : (X ^ 2 + C (X : k[X]) * X + C X : k[X][X]).Monic := by
    rw [Monic, leadingCoeff, hd]
    simp
  have c0 : (X ^ 2 + C (X : k[X]) * X + C X : k[X][X]).coeff 0 = X := by simp
  have c1 : (X ^ 2 + C (X : k[X]) * X + C X : k[X][X]).coeff 1 = X := by simp
  refine irreducible_of_eisenstein_X hm hd ?_ ?_ ?_
  · rw [c1]; exact Ideal.mem_span_singleton_self _
  · rw [c0]; exact Ideal.mem_span_singleton_self _
  · rw [c0]; exact X_notMem_span_sq

/-- The `x`-derivative `2x + t` of `x² + t x + t` is nonzero in every characteristic. -/
theorem derivative_X_sq_add_t_ne_zero :
    derivative (X ^ 2 + C (X : k[X]) * X + C X : k[X][X]) ≠ 0 := by
  intro h0
  have := congrArg (coeff · 0) h0
  simp at this

/-- `x² - t` is irreducible in `k[t, x]` (Eisenstein at `t`). -/
theorem irreducible_X_sq_sub_t : Irreducible (X ^ 2 - C (X : k[X]) : k[X][X]) := by
  have hd : (X ^ 2 - C (X : k[X]) : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hm : (X ^ 2 - C (X : k[X]) : k[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have c0 : (X ^ 2 - C (X : k[X]) : k[X][X]).coeff 0 = -X := by simp
  have c1 : (X ^ 2 - C (X : k[X]) : k[X][X]).coeff 1 = 0 := by simp
  refine irreducible_of_eisenstein_X hm hd ?_ ?_ ?_
  · rw [c1]; exact Ideal.zero_mem _
  · rw [c0]; exact neg_mem (Ideal.mem_span_singleton_self _)
  · rw [c0, neg_mem_iff]; exact X_notMem_span_sq

/-- The `x`-derivative `2x` of `x² - t` is nonzero when `2 ≠ 0` in `k`. -/
theorem derivative_X_sq_sub_t_ne_zero (h2 : (2 : k) ≠ 0) :
    derivative (X ^ 2 - C (X : k[X]) : k[X][X]) ≠ 0 := by
  intro h0
  have := congrArg (coeff · 1) h0
  have h2' : (2 : k[X]) ≠ 0 := by
    rw [← map_ofNat C 2]
    exact C_ne_zero.mpr h2
  norm_num [coeff_derivative, coeff_X, coeff_C, h2'] at this

/-- A finite field is not Hilbertian: for the empty list of polynomials the set of good
specialisations is all of `k`, which is finite. -/
theorem not_isHilbertian_of_finite (k : Type*) [Field k] [Finite k] : ¬ IsHilbertian k :=
  fun h ↦ h.infinite_setOf_irreducible_map ∅ (by simp) (Set.toFinite _)

/-- An algebraically closed field is not Hilbertian: `x² + t x + t` is irreducible in `k[t, x]`
and separable in `x`, but every specialisation `x² + a x + a` has degree `2`, hence is reducible
over `k`. -/
theorem not_isHilbertian_of_isAlgClosed (k : Type*) [Field k] [IsAlgClosed k] :
    ¬ IsHilbertian k := by
  intro h
  have hirr := irreducible_X_sq_add_t (k := k)
  have hd := natDegree_X_sq_add (X : k[X]) X
  have hs := h.infinite_setOf_irreducible_map {X ^ 2 + C (X : k[X]) * X + C X} fun g hg ↦ by
    rw [Finset.mem_singleton.mp hg]
    exact ⟨hirr, by omega,
      separable_map_ratFunc hirr (by omega) derivative_X_sq_add_t_ne_zero⟩
  refine hs (Set.finite_empty.subset fun a ha ↦ ?_)
  have h1 := natDegree_eq_of_degree_eq_some (n := 1)
    (IsAlgClosed.degree_eq_one_of_irreducible (k := k) (ha _ (Finset.mem_singleton_self _)))
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, map_X, map_C,
    coe_evalRingHom, eval_X] at h1
  rw [natDegree_X_sq_add] at h1
  exact absurd h1 (by norm_num)

/-- A Hilbertian field of characteristic `≠ 2` has infinitely many non-squares: `x² - t` is
irreducible in `k[t, x]` and separable in `x`, and `x² - a` is reducible when `a` is a square. -/
theorem infinite_setOf_not_isSquare (k : Type*) [Field k] [IsHilbertian k] (h2 : (2 : k) ≠ 0) :
    {a : k | ¬ IsSquare a}.Infinite := by
  have hirr := irreducible_X_sq_sub_t (k := k)
  have hd : (X ^ 2 - C (X : k[X]) : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hs := IsHilbertian.infinite_setOf_irreducible_map {X ^ 2 - C (X : k[X])} fun g hg ↦ by
    rw [Finset.mem_singleton.mp hg]
    exact ⟨hirr, by omega,
      separable_map_ratFunc hirr (by omega) (derivative_X_sq_sub_t_ne_zero h2)⟩
  refine hs.mono fun a ha ⟨b, hb⟩ ↦ ?_
  have ha' := ha _ (Finset.mem_singleton_self _)
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, coe_evalRingHom,
    eval_X] at ha'
  have hroot : IsRoot (X ^ 2 - C a : k[X]) b := by simp [hb, sq]
  have h1 := natDegree_eq_of_degree_eq_some (n := 1)
    (degree_eq_one_of_irreducible_of_root ha' hroot)
  rw [natDegree_X_pow_sub_C] at h1
  exact absurd h1 (by norm_num)

namespace PrepWitness

open Filter Function

variable (F : Type*) [Field F]

/-- The bijection `ℕ ≃ Option ℕ` sending `m` to `none`, fixing `j < m` and shifting `j > m`
down by one. -/
def shiftEquiv (m : ℕ) : ℕ ≃ Option ℕ where
  toFun j := if j < m then some j else if j = m then none else some (j - 1)
  invFun o := o.elim m fun j ↦ if j < m then j else j + 1
  left_inv j := by
    dsimp only
    split_ifs <;> simp_all; split_ifs <;> omega
  right_inv o := by
    rcases o with _ | j
    · simp
    · dsimp only [Option.elim_some]
      split_ifs <;> simp_all <;> omega

/-- `F[T₀, T₁, …] ≃ F[T₀, T₁, …][t]`, sending `T_m` to `t` (reindexing by `shiftEquiv m`). -/
noncomputable def splitEquiv (m : ℕ) : MvPolynomial ℕ F ≃ₐ[F] (MvPolynomial ℕ F)[X] :=
  (MvPolynomial.renameEquiv F (shiftEquiv m)).trans (MvPolynomial.optionEquivLeft F ℕ)

theorem splitEquiv_X_self (m : ℕ) : splitEquiv F m (MvPolynomial.X m) = X := by
  simp [splitEquiv, shiftEquiv, MvPolynomial.optionEquivLeft_X_none]

theorem splitEquiv_X_of_lt {m j : ℕ} (h : j < m) :
    splitEquiv F m (MvPolynomial.X j) = C (MvPolynomial.X j) := by
  simp [splitEquiv, shiftEquiv, h, MvPolynomial.optionEquivLeft_X_some]

/-- A polynomial in finitely many variables is fixed by `splitEquiv m` for all large `m`. -/
theorem eventually_splitEquiv_eq_C (a : MvPolynomial ℕ F) :
    ∀ᶠ m in atTop, splitEquiv F m a = C a := by
  obtain ⟨s, q, rfl⟩ := MvPolynomial.exists_finset_rename a
  filter_upwards [eventually_gt_atTop (s.sup id)] with m hm
  have : (splitEquiv F m).toAlgHom.comp (MvPolynomial.rename (Subtype.val : s → ℕ)) =
      (CAlgHom : MvPolynomial ℕ F →ₐ[F] (MvPolynomial ℕ F)[X]).comp
        (MvPolynomial.rename (Subtype.val : s → ℕ)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simpa using splitEquiv_X_of_lt F ((Finset.le_sup (f := id) i.2).trans_lt hm)
  exact DFunLike.congr_fun this q

local notation "R" => MvPolynomial ℕ F
local notation "K" => FractionRing (MvPolynomial ℕ F)

/-- `F[T₀, T₁, …] → K(t)` through `splitEquiv m`. -/
noncomputable def toRatFunc (m : ℕ) : R →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp
    ((mapRingHom (algebraMap R K)).comp (splitEquiv F m).toRingEquiv.toRingHom)

theorem toRatFunc_injective (m : ℕ) : Injective (toRatFunc F m) :=
  (IsFractionRing.injective K[X] (RatFunc K)).comp
    ((map_injective _ (IsFractionRing.injective R K)).comp (splitEquiv F m).injective)

/-- The field map `ψ_m : K → K(t)`, `T_m ↦ t`. -/
noncomputable def psi (m : ℕ) : K →+* RatFunc K :=
  IsFractionRing.lift (toRatFunc_injective F m)

/-- The constant embedding `K → K(t)`. -/
noncomputable def kappa : K →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp C

theorem psi_algebraMap (m : ℕ) (a : R) :
    psi F m (algebraMap R K a) =
      algebraMap K[X] (RatFunc K) ((splitEquiv F m a).map (algebraMap R K)) :=
  IsFractionRing.lift_algebraMap _ _

theorem psi_X (m : ℕ) :
    psi F m (algebraMap R K (MvPolynomial.X m)) = algebraMap K[X] (RatFunc K) X := by
  rw [psi_algebraMap, splitEquiv_X_self, Polynomial.map_X]

theorem eventually_psi_eq_kappa (c : K) : ∀ᶠ m in atTop, psi F m c = kappa F c := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  filter_upwards [eventually_splitEquiv_eq_C F a, eventually_splitEquiv_eq_C F b]
    with m ha hb
  rw [map_div₀, map_div₀, psi_algebraMap, psi_algebraMap, ha, hb, Polynomial.map_C,
    Polynomial.map_C]
  rfl

theorem psi_surjective (m : ℕ) : Surjective (psi F m) := by
  have hR : ∀ p : R[X], algebraMap K[X] (RatFunc K) (p.map (algebraMap R K)) ∈
      (psi F m).fieldRange := fun p ↦
    ⟨algebraMap R K ((splitEquiv F m).symm p), by rw [psi_algebraMap, AlgEquiv.apply_symm_apply]⟩
  have hK : ∀ p : K[X], algebraMap K[X] (RatFunc K) p ∈ (psi F m).fieldRange := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem ?_ (pow_mem (by simpa using hR X) n)
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      change kappa F _ ∈ _
      rw [map_div₀]
      refine div_mem ?_ ?_
      · simpa [kappa] using hR (C a)
      · simpa [kappa] using hR (C b)
  intro z
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) z
  obtain ⟨x, hx⟩ := div_mem (hK p) (hK q)
  exact ⟨x, hx⟩

/-- `ψ_m` as a field isomorphism `K ≃ K(t)`. -/
noncomputable def psiEquiv (m : ℕ) : K ≃+* RatFunc K :=
  RingEquiv.ofBijective (psi F m) ⟨(psi F m).injective, psi_surjective F m⟩

/-- If `ψ_m` fixes the coefficients of `p ∈ K[t]`, it sends `p(T_m)` to `p`. -/
theorem psi_eval (m : ℕ) {p : K[X]} (h : ∀ i, psi F m (p.coeff i) = kappa F (p.coeff i)) :
    psi F m (p.eval (algebraMap R K (MvPolynomial.X m))) = algebraMap K[X] (RatFunc K) p := by
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [eval_eq_sum, Polynomial.sum_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, psi_X, h i, map_mul, map_pow]
  rfl

theorem eventually_psi_coeff (f : K[X][X]) :
    ∀ᶠ m in atTop, ∀ j i, psi F m ((f.coeff j).coeff i) = kappa F ((f.coeff j).coeff i) := by
  have h : ∀ᶠ m in atTop, ∀ j ∈ f.support, ∀ i ∈ (f.coeff j).support,
      psi F m ((f.coeff j).coeff i) = kappa F ((f.coeff j).coeff i) :=
    (eventually_all_finset _).2 fun j _ ↦ (eventually_all_finset _).2 fun i _ ↦
      eventually_psi_eq_kappa F _
  filter_upwards [h] with m hm j i
  by_cases hj : j ∈ f.support
  · by_cases hi : i ∈ (f.coeff j).support
    · exact hm j hj i hi
    · rw [mem_support_iff, not_not] at hi
      rw [hi, map_zero, map_zero]
  · rw [mem_support_iff, not_not] at hj
    rw [hj, coeff_zero, map_zero, map_zero]

end PrepWitness

namespace PrepWitness

open Filter Function

variable (F : Type*) [Field F]

local notation "R" => MvPolynomial ℕ F
local notation "K" => FractionRing (MvPolynomial ℕ F)

/-- `F(T₀, T₁, …)` is Hilbertian: for finitely many admissible `f`, the specialisations
`t ↦ T_m` for all large `m` are good, since `ψ_m` carries `f(T_m, x)` to the image of `f` in
`K(t)[x]`, irreducible by Gauss's lemma. Catalogue: nt-def-hilbertian-field. -/
theorem isHilbertian_of_field : IsHilbertian (FractionRing (MvPolynomial ℕ F)) := by
  refine ⟨fun s hs ↦ ?_⟩
  have hev : ∀ᶠ m in atTop, ∀ f ∈ s, ∀ j i,
      psi F m ((f.coeff j).coeff i) = kappa F ((f.coeff j).coeff i) :=
    (eventually_all_finset _).2 fun f _ ↦ eventually_psi_coeff F f
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ algebraMap R K (MvPolynomial.X (N + n))) ?_ ?_
  · intro a b hab
    have := MvPolynomial.X_injective (IsFractionRing.injective R K hab)
    omega
  · intro n f hf
    obtain ⟨hirr, hd, -⟩ := hs f hf
    have h1 : Irreducible (f.map (algebraMap K[X] (RatFunc K))) :=
      (hirr.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map.mp hirr
    have heq : (f.map (evalRingHom (algebraMap R K (MvPolynomial.X (N + n))))).map
        (psiEquiv F (N + n)).toRingHom = f.map (algebraMap K[X] (RatFunc K)) := by
      ext j : 1
      rw [coeff_map, coeff_map, coeff_map, coe_evalRingHom]
      exact psi_eval F (N + n) (hN (N + n) (by omega) f hf j)
    rw [← heq] at h1
    exact (MulEquiv.irreducible_iff (f := (mapEquiv (psiEquiv F (N + n))).toMulEquiv)).mp h1

end PrepWitness

/-- A Hilbertian field: `ℚ(T₀, T₁, …)`, the fraction field of the polynomial ring over `ℚ` in
countably many variables. It is infinite, not algebraically closed, of characteristic `0`, and
every admissible finite list of polynomials has infinitely many good specialisations. Source for
the class of examples: Fried–Jarden, *Field Arithmetic*, Ch. 13 (purely transcendental
extensions are Hilbertian).
Catalogue: nt-def-hilbertian-field. -/
theorem isHilbertian_rat_prepWitness : IsHilbertian (FractionRing (MvPolynomial ℕ ℚ)) :=
  PrepWitness.isHilbertian_of_field ℚ

/-- Agreement for `char k` (Mathlib's `ringChar`): for a field `k`, `(n : k) = 0` exactly when
`ringChar k ∣ n`, `ringChar k` is `0` or a prime, and it is `0` exactly when no positive
`n` has `n · 1 = 0`. Catalogue: nt-not-characteristic-of-a-field. -/
theorem ringChar_agreement (k : Type*) [Field k] :
    (∀ n : ℕ, (n : k) = 0 ↔ ringChar k ∣ n) ∧ (ringChar k = 0 ∨ (ringChar k).Prime) ∧
      (ringChar k = 0 ↔ ∀ n : ℕ, (n : k) = 0 → n = 0) := by
  refine ⟨ringChar.spec k, ?_, ⟨fun h n hn ↦ ?_, fun h ↦ h _ ((ringChar.spec k _).mpr dvd_rfl)⟩⟩
  · exact (CharP.char_is_prime_or_zero k (ringChar k)).symm
  · rw [ringChar.spec, h] at hn
    exact Nat.eq_zero_of_zero_dvd hn

/-- Agreement for the characteristic exponent (Mathlib's `ringExpChar`, `ExpChar`): for a
field `K` it is `1` in characteristic `0` and `p` in characteristic `p ≠ 0`, and `ExpChar`
records that number. Catalogue: nt-def-characteristic-exponent. -/
theorem ringExpChar_agreement (K : Type*) [Field K] :
    ringExpChar K = (if ringChar K = 0 then 1 else ringChar K) ∧
      ExpChar K (ringExpChar K) := by
  refine ⟨?_, ringExpChar.expChar K⟩
  unfold ringExpChar
  split_ifs with h
  · simp [h]
  · exact max_eq_left (Nat.one_le_iff_ne_zero.mpr h)

/-- Agreement for the prime field (Mathlib's `⊥ : Subfield k`): it is the smallest subfield of
`k`, isomorphic to `ℚ` when `char k = 0` and to `𝔽_p` when `char k = p ≠ 0`
(`Subfield.bot_eq_of_charZero`, `Subfield.bot_eq_of_zMod_algebra`).
Catalogue: nt-def-prime-field. -/
theorem primeField_agreement (k : Type*) [Field k] :
    (∀ L : Subfield k, (⊥ : Subfield k) ≤ L) ∧
      (ringChar k = 0 → Nonempty ((⊥ : Subfield k) ≃+* ℚ)) ∧
      (∀ p : ℕ, p.Prime → ringChar k = p → Nonempty ((⊥ : Subfield k) ≃+* ZMod p)) := by
  refine ⟨fun _ ↦ bot_le, fun h0 ↦ ?_, fun p hp hc ↦ ?_⟩
  · have : CharP k 0 := ringChar.of_eq h0
    have : CharZero k := CharP.charP_to_charZero k
    exact ⟨(RingEquiv.subfieldCongr Subfield.bot_eq_of_charZero).trans
      (algebraMap ℚ k).rangeRestrictFieldEquiv.symm⟩
  · have : CharP k p := ringChar.of_eq hc
    have : Fact p.Prime := ⟨hp⟩
    let : Algebra (ZMod p) k := ZMod.algebra _ _
    exact ⟨(RingEquiv.subfieldCongr (Subfield.bot_eq_of_zMod_algebra p)).trans
      (algebraMap (ZMod p) k).rangeRestrictFieldEquiv.symm⟩

end FieldTheory.Hilbertian.Sanity
