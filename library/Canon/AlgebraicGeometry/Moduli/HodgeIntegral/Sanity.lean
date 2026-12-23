/-
Checks on the Hodge integrals.
-/
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.AnyInsertion
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.ChernClass
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus
import Canon.Lemmas.FurtherNotions.MathlibLinks.ChernRoots

/-!
# Hodge integrals: values

* The numbers `psiIntegral`, `hodgeIntegral` and `hodgeCharIntegral` are the integrals over the
  spaces of stable curves (`psiIntegral_eq_integral`, `hodgeIntegral_eq_integral`,
  `hodgeCharIntegral_eq_integral`).
* The Hodge integral is linear in the polynomial, with `λ_0 = 1` and `λ_j = 0` above the genus.
* String equation, dilaton equation and Virasoro constraints; integrals of the wrong dimension.
* Values in genus zero to three.  Mumford's formula and the products of classes `λ_j` in genus two
  rest on the theorem of Madsen and Weiss, through the hypothesis `HasHodgeNumbers`.
* The polynomials for Chern classes, Chern characters and the dual bundle are those of Mathlib's
  symmetric polynomials (`aeval_chernClassPolynomial`, `aeval_chernCharacterPolynomial`,
  `eval_dualHodgePolynomial`), and in the integrals the Chern characters give the classes `λ_j` back
  (`hodgeIntegral_chernClassPolynomial`).
-/

noncomputable section

open GromovWitten MvPolynomial TopologicalRecursion.Local FurtherTheory StableNodalCurve

namespace GromovWitten.HodgeIntegralSanity

/-! ### Integrals over the spaces of stable curves -/

section Integral

variable {g n : ℕ} {c : ℕ → ComplexCohomology (Moduli g n)}

/-- **The number `⟨τ_{k_1} ⋯ τ_{k_n}⟩_g`** is the integral of `ψ_1^{k_1} ⋯ ψ_n^{k_n}` over the space
`M̄_{g,n}` of stable curves. -/
theorem psiIntegral_eq_integral (k : Fin n → ℕ) :
    (psiIntegral g (Finset.univ.val.map k) : ℂ) =
      DeligneMumford.integral g n (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod :=
  GromovWitten.psiIntegral_eq_integral k

/-- **The Hodge integral of a product of classes `λ_j`** is the integral over `M̄_{g,n}` of these
Chern classes of the Hodge bundle and of `ψ_1^{k_1} ⋯ ψ_n^{k_n}`. -/
theorem hodgeIntegral_eq_integral (hc : IsHodgeClasses c) (l : List ℕ) (k : Fin n → ℕ) :
    hodgeIntegral g (Finset.univ.val.map k) (l.map X).prod = DeligneMumford.integral g n
      ((l.map c).prod * (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) :=
  hodgeIntegral_prod_eq_integral hc l k

/-- **The integral of a product of Chern characters** is the integral over `M̄_{g,n}` of the classes
`ch_{2j+1} = s_{2j+1} / (2j+1)!` of the Hodge bundle, where the power sums `s_m` of the Chern roots
come from the Chern classes by Newton's identities, and of `ψ_1^{k_1} ⋯ ψ_n^{k_n}`. -/
theorem hodgeCharIntegral_eq_integral (hc : IsHodgeClasses c)
    {s : ℕ → ComplexCohomology (Moduli g n)} (hs : ∀ m, ((m + 1 : ℕ) : ℂ) • c (m + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (-1 : ℂ) ^ p.1 • (s (p.1 + 1) * c p.2))
    (l : List ℕ) (k : Fin n → ℕ) :
    (hodgeCharIntegral g l (Finset.univ.val.map k) : ℂ) = DeligneMumford.integral g n
      ((l.map fun j => ((2 * j + 1).factorial : ℂ)⁻¹ • s (2 * j + 1)).prod *
        (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) :=
  GromovWitten.hodgeCharIntegral_eq_integral hc hs l k

end Integral

/-! ### Rules -/

section Rules

variable {R : Type*} [CommRing R] [Algebra ℚ R] (g : ℕ) (d : Multiset ℕ)

/-- The integral is additive in the polynomial. -/
theorem hodgeIntegral_add (P Q : MvPolynomial ℕ R) :
    hodgeIntegral g d (P + Q) = hodgeIntegral g d P + hodgeIntegral g d Q :=
  GromovWitten.hodgeIntegral_add g d P Q

/-- Coefficients come out of the integral. -/
theorem hodgeIntegral_smul (r : R) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (r • P) = r * hodgeIntegral g d P := by
  rw [smul_eq_C_mul, hodgeIntegral_C_mul]

/-- Constants come out of the integral, which leaves an intersection number. -/
theorem hodgeIntegral_constant (r : R) :
    hodgeIntegral g d (C r) = r * algebraMap ℚ R (psiIntegral g d) := by
  rw [← mul_one (C r), hodgeIntegral_C_mul, hodgeIntegral_one]

/-- The class `λ_0` is `1`. -/
theorem hodgeIntegral_lambda_zero (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (X 0 * P) = hodgeIntegral g d P :=
  hodgeIntegral_X_zero_mul g d P

/-- The classes `λ_j` above the genus are zero. -/
theorem hodgeIntegral_lambda_of_lt {j : ℕ} (hj : g < j) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (X j * P) = 0 :=
  hodgeIntegral_X_mul_eq_zero hj d P

/-- Without Chern characters the integral is an intersection number. -/
theorem hodgeCharIntegral_zero : hodgeCharIntegral g 0 d = psiIntegral g d := by
  rw [hodgeCharIntegral, Multiset.map_zero, Multiset.prod_zero, hodgeIntegral_one]
  rfl

/-- The first Chern character is `λ_1`. -/
theorem hodgeCharIntegral_one : hodgeCharIntegral g {0} d = hodgeIntegral g d (X 1) := by
  rw [hodgeCharIntegral, Multiset.map_singleton, Multiset.prod_singleton, chernCharacterPolynomial,
    mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simp

/-- The string and dilaton equations of the intersection numbers, with the exceptional values
`⟨τ_0^3⟩_0 = 1` and `⟨τ_1⟩_1 = 1 / 24`. -/
theorem psiIntegral_string_dilaton :
    (psiIntegral g (0 ::ₘ d) =
        (d.map fun k => if k = 0 then 0 else psiIntegral g ((k - 1) ::ₘ d.erase k)).sum +
          if g = 0 ∧ d = {0, 0} then 1 else 0) ∧
      psiIntegral g (1 ::ₘ d) = (2 * g - 2 + (Multiset.card d : ℚ)) * psiIntegral g d +
        if g = 1 ∧ d = 0 then 1 / 24 else 0 := by
  simp only [psiIntegral_eq_psiNumber]
  exact ⟨psiNumber_string g d, psiNumber_dilaton g d⟩

/-- **The string equation** of Hodge integrals over a stable space. -/
theorem hodgeIntegral_string (hs : 2 < 2 * g + d.card) (P : MvPolynomial ℕ R) :
    hodgeIntegral g (0 ::ₘ d) P =
      (d.map fun k => if k = 0 then 0 else hodgeIntegral g ((k - 1) ::ₘ d.erase k) P).sum :=
  hodgeIntegral_zero_cons g d hs P

/-- **The dilaton equation** of Hodge integrals. -/
theorem hodgeIntegral_dilaton (h : ¬(g = 1 ∧ d = 0)) (P : MvPolynomial ℕ R) :
    hodgeIntegral g (1 ::ₘ d) P = (2 * g - 2 + (Multiset.card d : R)) * hodgeIntegral g d P :=
  hodgeIntegral_one_cons g d h P

/-- The intersection numbers satisfy every Virasoro constraint. -/
theorem psiIntegral_virasoro {n : ℕ} (K : Fin n → ℕ) (j : ℕ) :
    virasoroValue (fun g m => (psiIntegral g m : ℂ)) g K j = 0 := by
  simpa only [psiIntegral_eq_psiNumber] using virasoroValue_psiNumber g K j

/-- **Mumford's formula** trades a Chern character for `κ`, `ψ` and boundary terms.  The hypothesis
follows from the theorem of Madsen and Weiss; it is proved in `GromovWitten.hasHodgeNumbers`. -/
theorem hodgeCharIntegral_mumford (H : ∀ g, HasHodgeNumbers g) (p : ℕ) (c : Multiset ℕ) :
    hodgeCharIntegral g (p ::ₘ c) d = insertionStep hodgeCharIntegral g p c d := by
  rw [show hodgeCharIntegral = hodgeCharNumber from
    funext fun g => funext₂ ((H g).hodgeCharIntegral_eq le_rfl)]
  exact hodgeCharNumber_cons_eq g p c d

/-- Off the dimension `3g - 3 + n` the integral of a product of classes is zero. -/
theorem hodgeIntegral_dimension (l : List ℕ) (h : d.sum + l.sum + 3 ≠ 3 * g + d.card) :
    hodgeIntegral g d (l.map X : List (MvPolynomial ℕ R)).prod = 0 := by
  have hl : ∀ l : List ℕ, IsWeightedHomogeneous id (l.map X : List (MvPolynomial ℕ R)).prod l.sum :=
    fun l => by
      induction l with
      | nil => exact isWeightedHomogeneous_one R id
      | cons j l ih => simpa using (isWeightedHomogeneous_X R id j).mul ih
  exact hodgeIntegral_eq_zero g d (hl l) h

/-- Over a space without stable curves the integral is zero. -/
theorem hodgeIntegral_unstable (h : 2 * g + d.card ≤ 2) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d P = 0 :=
  hodgeIntegral_of_le_two h P

end Rules

/-! ### Chern classes and Chern characters -/

theorem chern_one : chernClassPolynomial 1 = X 0 := by
  simp [chernClassPolynomial]

theorem chern_two : chernClassPolynomial 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 / 2) := by
  rw [chernClassPolynomial]
  norm_num [chern_one, monomial_eq, pow_two]

theorem chern_three :
    chernClassPolynomial 3 = MvPolynomial.monomial (Finsupp.single 0 3) (1 / 6) +
      MvPolynomial.monomial (Finsupp.single 1 1) 2 := by
  have h : (C (1 / 3) : MvPolynomial ℕ ℚ) * C (1 / 2) = C (1 / 6) := by rw [← C_mul]; norm_num
  have h' : (C (1 / 3) : MvPolynomial ℕ ℚ) * C 6 = C 2 := by rw [← C_mul]; norm_num
  have h0 : chernClassPolynomial 0 = 1 := by rw [chernClassPolynomial]
  rw [chernClassPolynomial]
  show _ * (∑ i : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  norm_num [chern_two, monomial_eq, Nat.factorial, h0]
  linear_combination (X 0 ^ 3 : MvPolynomial ℕ ℚ) * h + X 1 * h'

theorem chern_three_eval : eval (fun _ => (1 : ℚ)) (chernClassPolynomial 3) = 13 / 6 := by
  simp [chern_three, eval_monomial]
  norm_num

/-- Mumford's relation between a bundle and its dual holds for the classes `λ`. -/
theorem chernClassPolynomial_mumford {k : ℕ} (hk : k ≠ 0) :
    ∑ a ∈ Finset.range (k + 1),
      (-1) ^ a * (chernClassPolynomial a * chernClassPolynomial (k - a)) = 0 :=
  sum_neg_one_pow_mul_chernClassPolynomial hk

open scoped Nat in
/-- The Chern class polynomials are elementary symmetric polynomials of the Chern roots `x_s`: if the
power sums of even positive degree vanish, as they do for the Hodge bundle, then at
`ch_{2i+1} = (∑ x_s ^ (2i+1)) / (2i+1)!` the `j`-th is the `j`-th elementary symmetric polynomial. -/
theorem aeval_chernClassPolynomial {σ A : Type*} [Fintype σ] [CommRing A] [Algebra ℚ A]
    (x : σ → A) (hx : ∀ k : ℕ, ∑ s, x s ^ (2 * (k + 1)) = 0) (j : ℕ) :
    aeval (fun i : ℕ => ((2 * i + 1)! : ℚ)⁻¹ • ∑ s, x s ^ (2 * i + 1)) (chernClassPolynomial j) =
      aeval x (esymm σ ℚ j) :=
  FurtherNotions.aeval_chernClassPolynomial x hx j

/-- The Chern character polynomials are power sums: at the elementary symmetric polynomials of the
Chern roots the `j`-th is the power sum of degree `2j+1` over `(2j+1)!`. -/
theorem aeval_chernCharacterPolynomial (σ : Type*) [Fintype σ] (j : ℕ) :
    aeval (esymm σ ℚ) (chernCharacterPolynomial j) =
      C (1 / (2 * j + 1).factorial : ℚ) * psum σ ℚ (2 * j + 1) :=
  aeval_esymm_chernCharacterPolynomial σ j

/-- **The classes `λ_j` in terms of Chern characters**: in every integral `λ_j` is the polynomial
`chernClassPolynomial j` in the odd Chern characters of the Hodge bundle.  The hypothesis follows from
the theorem of Madsen and Weiss; it is proved in `GromovWitten.hasHodgeNumbers`. -/
theorem hodgeIntegral_chernClassPolynomial {g : ℕ} (H : HasHodgeNumbers g) (d : Multiset ℕ) (j : ℕ)
    (P : MvPolynomial ℕ ℚ) :
    hodgeIntegral g d (aeval chernCharacterPolynomial (chernClassPolynomial j) * P) =
      hodgeIntegral g d (X j * P) := by
  have h : ∀ Q : MvPolynomial ℕ ℚ, hodgeIntegral g d Q =
      evalMonomials (fun c => hodgeCharNumber g c d) (aeval chernClassPolynomial Q) := fun Q => by
    rw [H g le_rfl, hodgeNumber_eq_evalMonomials]
    simp only [Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.id_apply]
    rfl
  have h' : ∀ Q : MvPolynomial ℕ ℚ,
      aeval chernClassPolynomial (aeval chernCharacterPolynomial Q) = Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, aeval_X, aeval_chernClassPolynomial_chernCharacterPolynomial]
  rw [h, h, map_mul (aeval chernClassPolynomial), map_mul (aeval chernClassPolynomial), h', aeval_X]

/-- The third Chern character of a bundle in terms of its Chern classes. -/
theorem character_three :
    chernCharacterPolynomial 1 = C (1 / 6) * (X 1 ^ 3 - 3 * X 1 * X 2 + 3 * X 3) := by
  set c : PowerSeries (MvPolynomial ℕ ℚ) := .mk fun i => if i = 0 then 1 else X i with hc
  have e : ∀ i, PowerSeries.coeff i c = if i = 0 then 1 else X i := fun i => PowerSeries.coeff_mk i _
  have h := PowerSeries.mul_invOfUnit c 1 (by simp [hc])
  have h₁ := congrArg (PowerSeries.coeff 1) h
  have h₂ := congrArg (PowerSeries.coeff 2) h
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.antidiagonal_succ] at h₁ h₂
  simp [e] at h₁ h₂
  rw [chernCharacterPolynomial, ← hc]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_derivative, e,
    Nat.factorial]
  linear_combination X 1 * h₂ + (2 * X 2 - X 1 ^ 2) * h₁

theorem dualHodgePolynomial_one {R : Type*} [CommRing R] (w : R) :
    dualHodgePolynomial 1 w = C w * X 0 - X 1 := by
  simp [dualHodgePolynomial, Finset.sum_range_succ, sub_eq_add_neg]

/-- **The polynomial `Λ^∨(w)` is an Euler class**: at the elementary symmetric polynomials of the
Chern roots `x_s` it is the product of the `w - x_s`. -/
theorem eval_dualHodgePolynomial {σ R : Type*} [Fintype σ] [CommRing R] (w : R) (x : σ → R) :
    eval (fun j => eval x (esymm σ R j)) (dualHodgePolynomial (Fintype.card σ) w) =
      ∏ s, (w - x s) := by
  have h := congrArg (Polynomial.eval w)
    (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map x))
  rw [Multiset.map_map, Polynomial.eval_multiset_prod, Multiset.map_map, Polynomial.eval_finsetSum,
    Multiset.card_map, Finset.card_val, Finset.card_univ] at h
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h
  rw [dualHodgePolynomial, map_sum, Finset.prod_eq_multiset_prod, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : eval x (esymm σ R i) = (Finset.univ.val.map x).esymm i :=
    aeval_esymm_eq_multiset_esymm σ R i x
  rw [map_mul, eval_C, eval_X, e, mul_assoc, mul_comm (w ^ _)]

theorem dualHodgePolynomial_eval :
    eval (fun _ => (1 : ℚ)) (dualHodgePolynomial 2 (3 : ℚ)) = 7 := by
  norm_num [dualHodgePolynomial, Finset.sum_range_succ]

/-! ### Values -/

theorem psi_zero_three : psiIntegral 0 {0, 0, 0} = 1 := by
  rw [psiIntegral_eq_psiNumber]
  decide +kernel

theorem psi_one_one : psiIntegral 1 {1} = 1 / 24 := by
  rw [psiIntegral_eq_psiNumber]
  decide +kernel

/-- In genus zero the numbers are multinomial coefficients. -/
theorem psi_genus_zero :
    psiIntegral 0 {1, 0, 0, 0} = 1 ∧ psiIntegral 0 {3, 0, 0, 0, 0, 0} = 1 ∧
      psiIntegral 0 {2, 1, 0, 0, 0, 0} = 3 ∧ psiIntegral 0 {1, 1, 1, 0, 0, 0} = 6 := by
  simp only [psiIntegral_eq_psiNumber]
  decide +kernel

theorem psi_higher_genus :
    psiIntegral 1 {1, 1} = 1 / 24 ∧ psiIntegral 2 {4} = 1 / 1152 ∧
      psiIntegral 2 {3, 2} = 29 / 5760 ∧ psiIntegral 2 {2, 2, 2} = 7 / 240 ∧
      psiIntegral 3 {7} = 1 / 82944 := by
  simp only [psiIntegral_eq_psiNumber]
  decide +kernel

/-- The first Chern class of the Hodge bundle over the elliptic curves. -/
theorem lambda_one_genus_one : hodgeIntegral 1 {0} (X 1 : MvPolynomial ℕ ℚ) = 1 / 24 := by
  rw [← hodgeCharIntegral_one, hasHodgeNumbers_one.hodgeCharIntegral_eq le_rfl]
  decide +kernel

/-- On `M̄_{1,1}` the class `Λ^∨(w) = w - λ_1` integrates to `-1 / 24`. -/
theorem dual_genus_one (w : ℚ) : hodgeIntegral 1 {0} (dualHodgePolynomial 1 w) = -1 / 24 := by
  have h : dualHodgePolynomial 1 w = X 0 * C w + C (-1) * X 1 := by
    rw [dualHodgePolynomial_one]
    simp [sub_eq_add_neg, mul_comm]
  have h0 : psiIntegral 1 {0} = 0 := by
    rw [psiIntegral_eq_psiNumber]
    decide +kernel
  rw [h, hodgeIntegral_add, hodgeIntegral_lambda_zero, hodgeIntegral_constant, hodgeIntegral_C_mul,
    lambda_one_genus_one, h0, map_zero]
  norm_num

/-- The classes `λ_1` and `λ_2` in genus two. -/
theorem lambda_genus_two :
    hodgeIntegral 2 {3} (X 1 : MvPolynomial ℕ ℚ) = 1 / 480 ∧
      hodgeIntegral 2 {2} (X 2 : MvPolynomial ℕ ℚ) = 7 / 5760 := by
  have h : ∀ d j, hodgeIntegral 2 d (X j : MvPolynomial ℕ ℚ) =
      evalMonomials (fun c => hodgeCharNumber 2 c d) (chernClassPolynomial j) := fun d j => by
    rw [hodgeIntegral_X_eq_hodgeNumber, hodgeNumber_eq_evalMonomials, eval₂_X]
    simp [MvPolynomial.map_id]
  have h₁ : hodgeCharNumber 2 {0} {3} = 1 / 480 := by decide +kernel
  have h₂ : hodgeCharNumber 2 {0, 0} {2} = 7 / 2880 := by decide +kernel
  rw [h, h, chern_one, chern_two, ← mul_one (X 0), evalMonomials_X_mul, evalMonomials_one,
    evalMonomials_monomial, Finsupp.toMultiset_single]
  exact ⟨h₁, (congrArg (1 / 2 * ·) h₂).trans (by norm_num)⟩

/-- **Products of classes** `λ_j` in genus two, and the third Chern character.  The hypothesis follows
from the theorem of Madsen and Weiss; it is proved in `GromovWitten.hasHodgeNumbers`. -/
theorem products_genus_two (H : HasHodgeNumbers 2) :
    hodgeIntegral 2 0 (X 1 ^ 3 : MvPolynomial ℕ ℚ) = 1 / 2880 ∧
      hodgeIntegral 2 0 (X 2 * X 1 : MvPolynomial ℕ ℚ) = 1 / 5760 ∧
      hodgeCharIntegral 2 {1} 0 = -1 / 34560 := by
  have h₁ : hodgeCharNumber 2 {0, 0, 0} 0 = 1 / 2880 := by decide +kernel
  rw [H.hodgeCharIntegral_eq le_rfl, H 2 le_rfl, H 2 le_rfl, hodgeNumber_eq_evalMonomials,
    hodgeNumber_eq_evalMonomials]
  simp only [eval₂_pow, eval₂_mul, eval₂_X, Algebra.algebraMap_self, MvPolynomial.map_id, chern_one,
    chern_two]
  rw [X_pow_eq_monomial, X, monomial_mul, ← Finsupp.single_add, evalMonomials_monomial,
    evalMonomials_monomial, Finsupp.toMultiset_single]
  refine ⟨(one_mul _).trans h₁, (congrArg (1 / 2 * 1 * ·) h₁).trans (by norm_num), ?_⟩
  decide +kernel

end GromovWitten.HodgeIntegralSanity

end
