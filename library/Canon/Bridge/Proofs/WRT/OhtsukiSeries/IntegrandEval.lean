/-
The integrand of an algebraically split link at the colours of odd dimension.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.Integrand
import Canon.Other.Proofs.Lemmas.KnotPolynomial.HExpansion

/-!
# The values of the integrand

At the colours of odd dimension `n_x = N_x + 1` the integrand of the expansion is the coloured
bracket at `A = exp (ħ / 4)` times the quantum integers `[n_x]`, with the Gaussian
`exp (∑ g_x n_x² ħ / 4)` taken out and one factor `exp ħ - 1` for each component.

## Main results

* `OhtsukiGauss.eval_coeff_integrand`
-/

noncomputable section

open Finset LaurentPolynomial OhtsukiLaplace FormalGauss Canon Canon.KnotPolynomial

namespace OhtsukiGauss

/-- A Laurent polynomial in `v` as a series in `ħ`, `v = exp (ħ / 2)`. -/
def hbarSeries : ℤ[T;T⁻¹] →+* PowerSeries ℚ :=
  toHbar.comp laurentSeries

theorem laurentSeries_qBrace (j : ℤ) :
    laurentSeries (qBrace (isUnit_T (R := ℤ) 1).unit j) = qPow ((j : ℚ) / 2) - qPow (-((j : ℚ) / 2)) := by
  rw [map_qBrace, map_halfSeries_eq, qBrace, halfSeries_zpow, halfSeries_zpow]
  push_cast
  rw [neg_div]

theorem laurentSeries_qBrace_natCast (j : ℕ) :
    laurentSeries (qBrace (isUnit_T (R := ℤ) 1).unit (j : ℤ)) = PowerSeries.X * braceSeries j := by
  rw [laurentSeries_qBrace, X_mul_braceSeries, Int.cast_natCast]

theorem laurentSeries_qBraceProd (a n : ℕ) (h : n ≤ a) :
    laurentSeries (qBraceProd (isUnit_T (R := ℤ) 1).unit a n) =
      PowerSeries.X ^ n * ∏ j ∈ range n, braceSeries (a - j) := by
  rw [qBraceProd, map_prod, prod_congr rfl fun (j : ℕ) hj => show
    laurentSeries (qBrace (isUnit_T (R := ℤ) 1).unit ((a : ℤ) - (j : ℤ))) =
      PowerSeries.X * braceSeries (a - j) by
    rw [← Nat.cast_sub (le_trans (mem_range.1 hj).le h), laurentSeries_qBrace_natCast],
    prod_mul_distrib, prod_const, card_range]

/-- The series of a basis element clears the denominator `{1} {2k+1}_{2k+1}`. -/
theorem basisSeries_mul_laurentSeries (k : ℕ) :
    basisSeries k * laurentSeries (qBrace (isUnit_T (R := ℤ) 1).unit ((1 : ℕ) : ℤ) *
        qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * k + 1 : ℕ) (2 * k + 1)) =
      PowerSeries.X ^ (k + 2) * laurentSeries (qBraceProd (isUnit_T (R := ℤ) 1).unit (k : ℕ) k) := by
  have hinv : ∀ j : ℕ, 0 < j → (braceSeries j)⁻¹ * braceSeries j = 1 := fun j hj =>
    PowerSeries.inv_mul_cancel _ (by
      rw [constantCoeff_braceSeries]; exact_mod_cast hj.ne')
  have hprod : (∏ j ∈ range (2 * k + 1), (braceSeries (2 * k + 1 - j))⁻¹) *
      ∏ j ∈ range (2 * k + 1), braceSeries (2 * k + 1 - j) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j hj => hinv _ (by have := mem_range.1 hj; omega)
  rw [map_mul, laurentSeries_qBrace_natCast, laurentSeries_qBraceProd _ _ le_rfl,
    laurentSeries_qBraceProd _ _ le_rfl, basisSeries]
  linear_combination (PowerSeries.X ^ (2 * k + 2) * (∏ j ∈ range k, braceSeries (k - j))) *
    ((braceSeries 1)⁻¹ * braceSeries 1) * hprod +
    (PowerSeries.X ^ (2 * k + 2) * ∏ j ∈ range k, braceSeries (k - j)) * hinv 1 one_pos

theorem hbarSeries_denominator_ne_zero (k : ℕ) :
    hbarSeries (qBrace (isUnit_T (R := ℤ) 1).unit ((1 : ℕ) : ℤ) *
      qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * k + 1 : ℕ) (2 * k + 1)) ≠ 0 := by
  have hb : ∀ j : ℕ, 0 < j → toHbar (PowerSeries.X * braceSeries j) ≠ 0 := fun j hj h => by
    rw [map_mul, toHbar_apply PowerSeries.X, PowerSeries.subst_X hasSubst_expSubOne,
      ← X_mul_expQuotient, mul_assoc] at h
    have h0 := congrArg (PowerSeries.coeff 1) h
    rw [PowerSeries.coeff_succ_X_mul, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, constantCoeff_expQuotient, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_toHbar, range_one, sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_braceSeries] at h0
    simp [hj.ne'] at h0
  rw [hbarSeries, RingHom.comp_apply, map_mul, laurentSeries_qBrace_natCast, qBraceProd, map_prod,
    map_mul, map_prod]
  refine mul_ne_zero (hb 1 one_pos) (prod_ne_zero_iff.2 fun j hj => ?_)
  have := mem_range.1 hj
  rw [← Nat.cast_sub this.le, laurentSeries_qBrace_natCast]
  exact hb _ (by omega)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem eval_expLinear (n b : σ → ℚ) :
    PowerSeries.map (MvPolynomial.eval n) (expLinear b) =
      PowerSeries.rescale (∑ i, b i * n i) (PowerSeries.exp ℚ) := by
  ext d
  simp [expLinear, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

omit [Fintype σ] [DecidableEq σ] in
theorem eval_map_C (n : σ → ℚ) (s : PowerSeries ℚ) :
    PowerSeries.map (MvPolynomial.eval n) (PowerSeries.map MvPolynomial.C s) = s := by
  ext d
  simp

/-- A factor at the colour of dimension `N + 1`. -/
theorem eval_colourExp_factor (N : σ → ℕ) (x : σ) {α : ℚ} {j : ℤ} (hj : 2 * α = j) :
    PowerSeries.map (MvPolynomial.eval fun y => ((N y + 1 : ℕ) : ℚ))
      (colourExp x (C (qPow α) * T 1 - C (qPow (-α)) * T (-1))) =
      hbarSeries (qBrace (isUnit_T (R := ℤ) 1).unit (((N x + 1 : ℕ) : ℤ) + j)) := by
  rw [hbarSeries, RingHom.comp_apply, laurentSeries_qBrace, map_sub, map_sub, map_sub,
    colourExp_C_mul_T, colourExp_C_mul_T, map_mul, map_mul, eval_map_C, eval_map_C,
    eval_expLinear, eval_expLinear, toHbar_qPow, toHbar_qPow, toHbar_qPow, toHbar_qPow,
    PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.exp_mul_exp_eq_exp_add]
  simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have hα : α = (j : ℚ) / 2 := by linear_combination hj / 2
  subst hα
  congr 3 <;> push_cast <;> ring

theorem eval_colourExp_factorSeries (N : σ → ℕ) (x : σ) (k : ℕ) :
    PowerSeries.map (MvPolynomial.eval fun y => ((N y + 1 : ℕ) : ℚ))
        (colourExp x (factorSeries k)) =
      hbarSeries (qBrace (isUnit_T (R := ℤ) 1).unit ((N x + 1 : ℕ) : ℤ) *
        qBraceProd (isUnit_T (R := ℤ) 1).unit (N x + k + 1 : ℕ) (2 * k + 1)) := by
  rw [factorSeries, map_prod, map_prod, prod_range_succ, map_mul, mul_comm]
  congr 1
  · rw [eval_colourExp_factor N x (j := 0) (by simp [exponent]), add_zero]
  · rw [qBraceProd, map_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [eval_colourExp_factor N x (j := (k : ℤ) - i) (by
      rw [exponent, if_neg (by have := mem_range.1 hi; omega)]; push_cast; ring)]
    congr 2
    push_cast
    ring

/-- The value of one colour of a term. -/
theorem toHbar_basisSeries_mul_eval (N : σ → ℕ) (x : σ) (k : ℕ) :
    toHbar (basisSeries k) * expQuotient⁻¹ ^ (k + 1) *
        PowerSeries.map (MvPolynomial.eval fun y => ((N y + 1 : ℕ) : ℚ))
          (colourExp x (factorSeries k)) =
      PowerSeries.X ^ (k + 1) * (toHbar PowerSeries.X *
        hbarSeries (qNat (isUnit_T (R := ℤ) 1).unit (N x + 1) *
          cyclotomicBasis (isUnit_T (R := ℤ) 1).unit k (N x))) := by
  set v := (isUnit_T (R := ℤ) 1).unit
  refine mul_left_cancel₀ (hbarSeries_denominator_ne_zero k) ?_
  have hX : toHbar PowerSeries.X = PowerSeries.X * expQuotient := by
    rw [toHbar_apply, PowerSeries.subst_X hasSubst_expSubOne, X_mul_expQuotient]
  have hu : expQuotient⁻¹ ^ (k + 1) * expQuotient ^ (k + 1) = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_expQuotient]; exact one_ne_zero),
      one_pow]
  have hb := congrArg toHbar (basisSeries_mul_laurentSeries k)
  simp only [map_mul, map_pow, hX, mul_pow] at hb
  rw [eval_colourExp_factorSeries, cyclotomicBasis, qBraceProd_eq_qBinom_mul v (N x + k + 1) (2 * k + 1),
    qBrace_natCast v (N x + 1)]
  simp only [map_mul, hbarSeries, RingHom.comp_apply] at hb ⊢
  rw [qBrace_natCast v 1, qNat_one, mul_one] at hb ⊢
  rw [hX]
  linear_combination (expQuotient⁻¹ ^ (k + 1) * toHbar (laurentSeries ((v : ℤ[T;T⁻¹]) - ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]))) *
    toHbar (laurentSeries (qNat v (N x + 1))) *
    toHbar (laurentSeries (qBinom v (N x + k + 1) (2 * k + 1))) *
    toHbar (laurentSeries (qBraceProd v ((2 * k + 1 : ℕ) : ℤ) (2 * k + 1)))) * hb +
    (PowerSeries.X ^ (k + 2) * expQuotient * toHbar (laurentSeries ((v : ℤ[T;T⁻¹]) - ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]))) *
    toHbar (laurentSeries (qNat v (N x + 1))) *
    toHbar (laurentSeries (qBinom v (N x + k + 1) (2 * k + 1))) *
    toHbar (laurentSeries (qBraceProd v (k : ℤ) k)) *
    toHbar (laurentSeries (qBraceProd v ((2 * k + 1 : ℕ) : ℤ) (2 * k + 1)))) * hu

/-- The value of the term of a basis element. -/
theorem eval_termIntegrand (g : σ → ℤ) (c : (σ → ℕ) → ℤ[T;T⁻¹]) (q N : σ → ℕ) :
    PowerSeries.map (MvPolynomial.eval fun y => ((N y + 1 : ℕ) : ℚ)) (termIntegrand g c q) =
      toHbar PowerSeries.X ^ Fintype.card σ * (∏ x, toHbar (qPow (-(g x : ℚ) / 4))) *
        hbarSeries ((∏ x, qNat (isUnit_T (R := ℤ) 1).unit (N x + 1)) *
          (c q * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q x) (N x))) := by
  have h := congrArg (PowerSeries.map (MvPolynomial.eval fun y => ((N y + 1 : ℕ) : ℚ)))
    (X_pow_mul_termIntegrand g c q)
  rw [map_mul, map_pow, PowerSeries.map_X, termNumerator, map_mul, eval_map_C, termCoefficient,
    basisShift, ← prod_pow_eq_pow_sum univ (fun x => q x + 1) expQuotient⁻¹, map_mul, map_prod,
    map_prod] at h
  refine mul_left_cancel₀ (pow_ne_zero (basisShift q) PowerSeries.X_ne_zero) (h.trans ?_)
  simp only [map_mul, map_prod, prod_mul_distrib]
  rw [show toHbar (laurentSeries (c q)) * ((∏ x, toHbar (qPow (-(g x : ℚ) / 4))) *
      ∏ x, toHbar (basisSeries (q x))) * (∏ x, expQuotient⁻¹ ^ (q x + 1)) *
      ∏ x, PowerSeries.map (MvPolynomial.eval fun y => ((N y + 1 : ℕ) : ℚ))
        (colourExp x (factorSeries (q x))) =
      toHbar (laurentSeries (c q)) * (∏ x, toHbar (qPow (-(g x : ℚ) / 4))) *
        ∏ x, toHbar (basisSeries (q x)) * expQuotient⁻¹ ^ (q x + 1) *
          PowerSeries.map (MvPolynomial.eval fun y => ((N y + 1 : ℕ) : ℚ))
            (colourExp x (factorSeries (q x))) by simp only [prod_mul_distrib]; ring,
    prod_congr rfl fun x _ => toHbar_basisSeries_mul_eval N x (q x)]
  simp only [prod_mul_distrib, map_mul, prod_const, card_univ, prod_pow_eq_pow_sum, basisShift,
    hbarSeries, RingHom.comp_apply]
  ring

omit [DecidableEq σ] in
theorem expSubst_quantumSquare (f : ℤ[T;T⁻¹]) :
    expSubst (1 / 4) (quantumSquare f) = hbarSeries f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    rw [map_mul, quantumSquare, eval₂_C, eval₂_T, map_mul, map_mul]
    congr 1
    · simp [hbarSeries, laurentSeries, expSubst]
    · rw [show (((isUnit_T (R := ℤ) 2).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (2 * n) by
        rw [T_unit_zpow, mul_comm], expSubst_T, hbarSeries, RingHom.comp_apply, laurentSeries, eval₂_T,
        halfSeries_zpow, toHbar_qPow]
      simp only [expUnit]
      congr 2
      push_cast
      ring

variable {D : LinkDiagram} {g : D.Component → ℤ} {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}

/-- The values of the integrand at the colours of odd dimension. -/
theorem eval_coeff_integrand
    (hdiv : ∀ q x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * q x + 1 : ℕ) (q x) *
      qNat (isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c q)
    (hexp : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
      ∃ H : ℤ[T;T⁻¹],
        quantumSquare H = ∑ q ∈ Fintype.piFinset fun _ => range N,
          c q * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q x) (n x) ∧
        D.coloredBracket (fun x => (n x : ℤ)) =
          T (∑ x, g x * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H))
    (N : D.Component → ℕ) (hN : ∀ x, Even (N x)) (d : ℕ) :
    MvPolynomial.eval (fun x => ((N x + 1 : ℕ) : ℚ)) (PowerSeries.coeff d (integrand g c)) =
      PowerSeries.coeff d ((PowerSeries.exp ℚ - 1) ^ Fintype.card D.Component *
        hbarSeries (∏ x, qNat (isUnit_T (R := ℤ) 1).unit (N x + 1)) *
        PowerSeries.rescale (-(∑ x, (g x : ℚ) * ((N x + 1 : ℕ) : ℚ) ^ 2) / 4) (PowerSeries.exp ℚ) *
        expSubst (1 / 4) (D.coloredBracket fun x => (N x : ℤ))) := by
  classical
  set M := d + 1 + ∑ x, N x with hM
  obtain ⟨H, hH, hb⟩ := hexp M N hN fun x => by
    have := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ x); omega
  have hexpT : expSubst (1 / 4) (D.coloredBracket fun x => (N x : ℤ)) =
      PowerSeries.rescale ((∑ x, (g x : ℚ) * ((N x : ℚ) * ((N x : ℚ) + 2))) / 4)
        (PowerSeries.exp ℚ) * hbarSeries (quantumSquare H) := by
    rw [hb, map_mul, expSubst_T, expSubst_quantumSquare]
    simp only [expUnit]
    congr 3
    push_cast
    ring
  have hg : ∏ x, toHbar (qPow (-(g x : ℚ) / 4)) =
      PowerSeries.rescale (-(∑ x, (g x : ℚ) * ((N x + 1 : ℕ) : ℚ) ^ 2) / 4) (PowerSeries.exp ℚ) *
        PowerSeries.rescale ((∑ x, (g x : ℚ) * ((N x : ℚ) * ((N x : ℚ) + 2))) / 4)
          (PowerSeries.exp ℚ) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, ← toHbar_qPow, ← map_prod]
    congr 1
    have hprod : ∀ (s : Finset D.Component) (r : D.Component → ℚ),
        ∏ x ∈ s, qPow (r x) = qPow (∑ x ∈ s, r x) := fun s r => by
      induction s using Finset.cons_induction with
      | empty => simp [PowerSeries.binomialSeries_zero]
      | cons x s hx ih => rw [prod_cons, sum_cons, ih, ← PowerSeries.binomialSeries_add]
    rw [hprod]
    congr 1
    rw [← add_div, ← sum_neg_distrib, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun x _ => by push_cast; ring
  rw [hexpT, hH, show (PowerSeries.exp ℚ - 1) = toHbar PowerSeries.X by
    rw [toHbar_apply, PowerSeries.subst_X hasSubst_expSubOne]]
  calc MvPolynomial.eval (fun x => ((N x + 1 : ℕ) : ℚ)) (PowerSeries.coeff d (integrand g c))
      = ∑ q ∈ basisBox D.Component d, PowerSeries.coeff d (PowerSeries.map
          (MvPolynomial.eval fun x => ((N x + 1 : ℕ) : ℚ)) (termIntegrand g c q)) := by
        rw [integrand, PowerSeries.coeff_mk, map_sum]
        exact sum_congr rfl fun q _ => (PowerSeries.coeff_map _ _ _).symm
    _ = ∑ q ∈ Fintype.piFinset fun _ => range M, PowerSeries.coeff d (PowerSeries.map
          (MvPolynomial.eval fun x => ((N x + 1 : ℕ) : ℚ)) (termIntegrand g c q)) := by
        refine sum_subset (fun q hq => Fintype.mem_piFinset.2 fun x => mem_range.2 (by
          have := mem_range.1 (Fintype.mem_piFinset.1 hq x); omega)) fun q _ hq => ?_
        rw [PowerSeries.coeff_map, show PowerSeries.coeff d (termIntegrand g c q) = 0 from
          MvPolynomial.ext _ _ fun e => ?_, map_zero]
        rw [MvPolynomial.coeff_zero]
        by_contra hne
        exact hq (Fintype.mem_piFinset.2 fun x => mem_range.2 (by
          have := (degree_le_of_coeff_termIntegrand hdiv hne).2 x; omega))
    _ = _ := by
        simp only [eval_termIntegrand, map_mul hbarSeries]
        rw [← map_sum, ← mul_sum, ← mul_sum, hg, map_sum]
        simp only [map_mul hbarSeries]
        congr 1
        ring

end OhtsukiGauss

end
