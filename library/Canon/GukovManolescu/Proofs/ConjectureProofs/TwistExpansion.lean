/-
The expansion of the twist double sum at `q = e^h`, coefficient by coefficient.
-/
import Canon.GukovManolescu.Proofs.ConjectureProofs.BinomialClass
import Canon.Lemmas.ColoredJones.FigureEightSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The coefficients of the double sum

The summand of index `b` of the double sum of `5₂`, as a series in `h` with coefficients
polynomials in `x = q ^ n`, has in each degree a binomial family of base
`-(1 - x)(1 - 2 x)` and weight `2` as coefficients.  Hence the sum over `b` is, degree by degree,
a rational function `N / D ^ M` with `D = 2 - 3 x + 2 x²`, whose value at `x = 0` is the
alternating sum of the coefficients of the partial theta series.

* `ConjectureProofs.GukovManolescu.twistSummand`.
* `ConjectureProofs.GukovManolescu.exists_sum_coeff_twistSummand`.
-/

open Polynomial MelvinMorton
open scoped Nat

namespace ConjectureProofs.GukovManolescu

/-- The series `e ^ (r h)`. -/
noncomputable def expSeries (r : ℚ) : PowerSeries ℚ := PowerSeries.rescale r (PowerSeries.exp ℚ)

theorem coeff_expSeries (r : ℚ) (k : ℕ) : PowerSeries.coeff k (expSeries r) = r ^ k / k ! := by
  simp [expSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem expSeries_add (r s : ℚ) : expSeries (r + s) = expSeries r * expSeries s :=
  (PowerSeries.exp_mul_exp_eq_exp_add ..).symm

theorem expSeries_zero : expSeries 0 = 1 := by simp [expSeries]

theorem expSeries_one_pow (m : ℕ) : expSeries 1 ^ m = expSeries m := by
  induction m with
  | zero => simp [expSeries_zero]
  | succ m ih => rw [pow_succ, ih, ← expSeries_add]; push_cast; rfl

/-! ### The Gaussian binomial coefficients at `q = e^h` -/

/-- The coefficient of `h ^ k` of `[a + c, a]` over `C(a + c, a)`. -/
noncomputable def gaussRatio (k a c : ℕ) : ℚ :=
  PowerSeries.coeff k (gaussBinom (expSeries 1) (a + c) a) / (a + c).choose a

theorem coeff_gaussBinom_eq (k a c : ℕ) :
    PowerSeries.coeff k (gaussBinom (expSeries 1) (a + c) a) =
      (a + c).choose a * gaussRatio k a c := by
  have : ((a + c).choose a : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right a c)).ne'
  rw [gaussRatio]
  field_simp

/-- The differences of the ratios. -/
theorem gaussRatio_succ_sub (k a c : ℕ) :
    gaussRatio k a (c + 1) - gaussRatio k a c =
      ∑ j ∈ Finset.range k, (gaussRatio j a c * ((a + c + 1 : ℕ) : ℚ) ^ (k - j) -
        gaussRatio j a (c + 1) * ((c + 1 : ℕ) : ℚ) ^ (k - j)) / ((k - j + 1)! : ℕ) := by
  have h := gaussBinom_mul_gammaProd (expSeries 1) 1 c a
  have hg : ∀ l : ℕ, gammaProd (expSeries 1) 1 l = 1 - expSeries (l + 1 : ℕ) := fun l => by
    simp [gammaProd, expSeries_one_pow]
  rw [hg, hg, show c + 1 + a = a + (c + 1) by ring, show c + a = a + c by ring] at h
  have hk := congrArg (PowerSeries.coeff (k + 1)) h
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_gaussBinom_eq] at hk
  rw [Finset.sum_range_succ, Finset.sum_range_succ _ (k + 1)] at hk
  have h0 : ∀ r : ℚ, PowerSeries.coeff (k + 1 - (k + 1)) (1 - expSeries r) = 0 := fun r => by
    rw [Nat.sub_self, map_sub, PowerSeries.coeff_one, coeff_expSeries]
    simp
  simp only [h0, mul_zero, add_zero] at hk
  have hj : ∀ (r : ℚ) j, j ∈ Finset.range (k + 1) →
      PowerSeries.coeff (k + 1 - j) (1 - expSeries r) =
        -(r ^ (k - j + 1) / ((k - j + 1)! : ℕ)) := by
    intro r j hj
    have := Finset.mem_range.1 hj
    rw [map_sub, PowerSeries.coeff_one, coeff_expSeries, if_neg (by omega),
      show k + 1 - j = k - j + 1 by omega, zero_sub]
  rw [Finset.sum_congr rfl fun j hj' => by rw [hj _ j hj'],
    Finset.sum_congr rfl (s₂ := Finset.range (k + 1))
      (f := fun j => ((a + c).choose a : ℚ) * gaussRatio j a c *
        PowerSeries.coeff (k + 1 - j) (1 - expSeries ((a + c + 1 : ℕ) : ℚ)))
      fun j hj' => by rw [hj _ j hj'],
    Finset.sum_range_succ, Finset.sum_range_succ _ k] at hk
  simp only [Nat.sub_self, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hk
  have hC : ((a + (c + 1)).choose a : ℚ) * ((c + 1 : ℕ) : ℚ) =
      ((a + c).choose a : ℚ) * ((a + c + 1 : ℕ) : ℚ) := by
    have h1 := Nat.choose_mul_succ_eq (a + c) a
    rw [show a + c + 1 - a = c + 1 by omega] at h1
    rw [show a + (c + 1) = a + c + 1 by ring]
    exact_mod_cast h1.symm
  have hne : ((a + c).choose a : ℚ) * ((a + c + 1 : ℕ) : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right a c)).ne')
      (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  refine mul_left_cancel₀ hne ?_
  rw [Finset.mul_sum]
  have e1 : ∀ j, ((a + (c + 1)).choose a : ℚ) * gaussRatio j a (c + 1) *
      -(((c + 1 : ℕ) : ℚ) ^ (k - j + 1) / ((k - j + 1)! : ℕ)) =
      -(((a + c).choose a : ℚ) * ((a + c + 1 : ℕ) : ℚ) *
        (gaussRatio j a (c + 1) * ((c + 1 : ℕ) : ℚ) ^ (k - j) / ((k - j + 1)! : ℕ))) := fun j => by
    rw [← hC, pow_succ]
    ring
  have e2 : ∀ j, ((a + c).choose a : ℚ) * gaussRatio j a c *
      -(((a + c + 1 : ℕ) : ℚ) ^ (k - j + 1) / ((k - j + 1)! : ℕ)) =
      -(((a + c).choose a : ℚ) * ((a + c + 1 : ℕ) : ℚ) *
        (gaussRatio j a c * ((a + c + 1 : ℕ) : ℚ) ^ (k - j) / ((k - j + 1)! : ℕ))) := fun j => by
    rw [pow_succ]
    ring
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_congr rfl fun j _ => e2 j,
    Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hk
  simp only [sub_div, mul_sub, Finset.sum_sub_distrib]
  linear_combination -hk - (gaussRatio k a (c + 1)) * hC

/-- The ratios are polynomials in `a` and `c`. -/
theorem gaussRatio_mem_polyPair (k : ℕ) : (fun (a c : ℕ) => gaussRatio k a c) ∈ polyPair := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hlin : (fun (a c : ℕ) => ((a + c + 1 : ℕ) : ℚ)) ∈ polyPair := by
      convert add_mem (add_mem (monomial_mem_polyPair 1 0) (monomial_mem_polyPair 0 1))
        (const_mem_polyPair 1) using 1
      funext a c
      simp
    have hc : (fun (_ c : ℕ) => ((c + 1 : ℕ) : ℚ)) ∈ polyPair := by
      convert add_mem (monomial_mem_polyPair 0 1) (const_mem_polyPair 1) using 1
      funext a c
      simp
    have hR : (fun (a c : ℕ) => ∑ j ∈ Finset.range k,
        (gaussRatio j a c * ((a + c + 1 : ℕ) : ℚ) ^ (k - j) -
          gaussRatio j a (c + 1) * ((c + 1 : ℕ) : ℚ) ^ (k - j)) / ((k - j + 1)! : ℕ)) ∈
        polyPair := by
      have h : ∀ j ∈ Finset.range k, (fun (a c : ℕ) =>
          (gaussRatio j a c * ((a + c + 1 : ℕ) : ℚ) ^ (k - j) -
            gaussRatio j a (c + 1) * ((c + 1 : ℕ) : ℚ) ^ (k - j)) / ((k - j + 1)! : ℕ)) ∈
          polyPair := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have h1 := Submodule.smul_mem polyPair ((((k - j + 1)! : ℕ) : ℚ)⁻¹)
          (sub_mem (mul_mem_polyPair (ih j hj') (pow_mem_polyPair hlin (k - j)))
            (mul_mem_polyPair (shift_mem_polyPair (ih j hj')) (pow_mem_polyPair hc (k - j))))
        convert h1 using 1
        funext a c
        simp [div_eq_inv_mul]
      convert Submodule.sum_mem polyPair h using 1
      funext a c
      simp [Finset.sum_apply]
    convert add_mem (const_mem_polyPair (if k = 0 then 1 else 0)) (sum_mem_polyPair hR) using 1
    funext a c
    simp only [Pi.add_apply]
    induction c with
    | zero =>
      simp [gaussRatio, gaussBinom_self, PowerSeries.coeff_one]
    | succ c hc =>
      rw [Finset.sum_range_succ, ← add_assoc, ← hc, ← gaussRatio_succ_sub]
      ring

/-! ### The products -/

/-- The product `(1 - x q ^ (-(a + 1))) ⋯ (1 - x q ^ (-(a + c)))`. -/
noncomputable def pochSeries (a c : ℕ) : PowerSeries ℚ[X] :=
  ∏ i ∈ Finset.range c,
    (1 - PowerSeries.C X * PowerSeries.map C (expSeries (-(a + i + 1 : ℕ))))

theorem coeff_map_C_mul (k : ℕ) (f : PowerSeries ℚ) (P : PowerSeries ℚ[X]) :
    PowerSeries.coeff k (PowerSeries.map C f * P) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        C (PowerSeries.coeff p.1 f) * PowerSeries.coeff p.2 P := by
  simp [PowerSeries.coeff_mul]

/-- The coefficients of the products, times `(-x) ^ a`. -/
theorem pochSeries_mem_pairFamily (k : ℕ) :
    (fun (a c : ℕ) => (-X : ℚ[X]) ^ a * PowerSeries.coeff k (pochSeries a c)) ∈ pairFamily := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hlin : (fun (a c : ℕ) => -((a + c + 1 : ℕ) : ℚ)) ∈ polyPair := by
      convert neg_mem (add_mem (add_mem (monomial_mem_polyPair 1 0) (monomial_mem_polyPair 0 1))
        (const_mem_polyPair 1)) using 1
      funext a c
      simp
    set G : ℕ → ℕ → ℚ[X] := fun a c => ∑ j ∈ Finset.range k,
      C (-((-((a + c + 1 : ℕ) : ℚ)) ^ (k - j) / ((k - j)! : ℕ))) *
        ((-X) ^ a * PowerSeries.coeff j (pochSeries a c)) with hG
    have hGmem : G ∈ pairFamily := by
      have h : ∀ j ∈ Finset.range k, (fun (a c : ℕ) =>
          C (-((-((a + c + 1 : ℕ) : ℚ)) ^ (k - j) / ((k - j)! : ℕ))) *
            ((-X) ^ a * PowerSeries.coeff j (pochSeries a c))) ∈ pairFamily := by
        intro j hj
        refine poly_mul_mem_pairFamily ?_ (ih j (Finset.mem_range.1 hj))
        have h1 := Submodule.smul_mem polyPair (-(((k - j)! : ℕ) : ℚ)⁻¹)
          (pow_mem_polyPair hlin (k - j))
        convert h1 using 1
        funext a c
        simp [div_eq_inv_mul]
      convert Submodule.sum_mem pairFamily h using 1
      funext a c
      simp [hG, Finset.sum_apply]
    have h0 : pairTerm (if k = 0 then 1 else 0) 0 0 ∈ pairFamily := pairTerm_mem (by
      split_ifs <;> simp)
    convert add_mem h0 (sum_mem_pairFamily hGmem) using 1
    funext a c
    simp only [Pi.add_apply, pairTerm, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_zero]
    induction c with
    | zero =>
      simp only [pochSeries, Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one,
        Finset.sum_empty, mul_zero, add_zero, pow_zero, mul_one]
      ring
    | succ c hc =>
      have hsum : X * ∑ t ∈ Finset.range (c + 1), (1 - X : ℚ[X]) ^ (c + 1 - 1 - t) * G a t =
          (1 - X) * (X * ∑ t ∈ Finset.range c, (1 - X : ℚ[X]) ^ (c - 1 - t) * G a t) +
            X * G a c := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
          mul_add, mul_left_comm (1 - X : ℚ[X]), Finset.mul_sum (a := (1 - X : ℚ[X]))]
        congr 2
        refine Finset.sum_congr rfl fun t ht => ?_
        have := Finset.mem_range.1 ht
        rw [← mul_assoc, ← pow_succ', show c - 1 - t + 1 = c - t by omega]
      have hstep : PowerSeries.coeff k (pochSeries a (c + 1)) =
          (1 - X) * PowerSeries.coeff k (pochSeries a c) + X * ∑ j ∈ Finset.range k,
            C (-((-((a + c + 1 : ℕ) : ℚ)) ^ (k - j) / ((k - j)! : ℕ))) *
              PowerSeries.coeff j (pochSeries a c) := by
        rw [pochSeries, Finset.prod_range_succ, ← pochSeries, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, add_comm]
        congr 1
        · rw [Nat.sub_self, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
            PowerSeries.coeff_map, coeff_expSeries]
          simp [mul_comm]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.1 hj
          rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (by omega),
            PowerSeries.coeff_map, coeff_expSeries, map_neg]
          push_cast
          ring
      rw [hsum, hstep, pow_succ (1 - X : ℚ[X])]
      have hGa : G a c = (-X) ^ a * ∑ j ∈ Finset.range k,
          C (-((-((a + c + 1 : ℕ) : ℚ)) ^ (k - j) / ((k - j)! : ℕ))) *
            PowerSeries.coeff j (pochSeries a c) := by
        rw [hG, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hGa]
      linear_combination (1 - X : ℚ[X]) * hc

/-! ### The summands -/

/-- The summand at `a` and `c` of the inner sum at `b = a + c`. -/
noncomputable def innerSummand (a c : ℕ) : PowerSeries ℚ[X] :=
  PowerSeries.map C (expSeries ((a + 1).choose 2 : ℕ) * gaussBinom (expSeries 1) (a + c) a) *
    (PowerSeries.C ((-X) ^ a) * pochSeries a c)

/-- The inner sum. -/
noncomputable def innerSum (b : ℕ) : PowerSeries ℚ[X] :=
  ∑ a ∈ Finset.range (b + 1), innerSummand a (b - a)

/-- The summand of index `b`, without the factor `x`. -/
noncomputable def twistSummand (b : ℕ) : PowerSeries ℚ[X] :=
  PowerSeries.C ((-1) ^ b) *
    (PowerSeries.map C (expSeries (((b + 1).choose 2 : ℕ) - 1)) * (pochSeries 0 b * innerSum b))

/-- The factor `exp` of the inner summand is polynomial. -/
theorem choose_two_mem_polyPair : (fun (a _ : ℕ) => (((a + 1).choose 2 : ℕ) : ℚ)) ∈ polyPair := by
  convert Submodule.smul_mem _ (1 / 2 : ℚ)
    (add_mem (monomial_mem_polyPair 2 0) (monomial_mem_polyPair 1 0)) using 1
  funext a c
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.choose_zero_right, Nat.cast_one,
    mul_one, pow_one]
  rw [Nat.cast_choose_two]
  push_cast
  ring

/-- The coefficients of the inner sum. -/
theorem coeff_innerSum_mem (k : ℕ) :
    (fun b : ℕ => PowerSeries.coeff k (innerSum b)) ∈ binomialFamily (1 - C 2 * X) 1 := by
  set σ : ℕ → ℕ → ℕ → ℚ := fun p a c => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p,
    (((a + 1).choose 2 : ℕ) : ℚ) ^ q.1 / (q.1)! * gaussRatio q.2 a c with hσ
  have hσmem : ∀ p, σ p ∈ polyPair := fun p => by
    have h : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal p, (fun (a c : ℕ) =>
        (((a + 1).choose 2 : ℕ) : ℚ) ^ q.1 / (q.1)! * gaussRatio q.2 a c) ∈ polyPair := by
      intro q _
      refine mul_mem_polyPair ?_ (gaussRatio_mem_polyPair q.2)
      have h1 := Submodule.smul_mem polyPair ((q.1 ! : ℚ)⁻¹)
        (pow_mem_polyPair choose_two_mem_polyPair q.1)
      convert h1 using 1
      funext a c
      simp [div_eq_inv_mul]
    convert Submodule.sum_mem polyPair h using 1
    funext a c
    simp [hσ, Finset.sum_apply]
  set F : ℕ → ℕ → ℚ[X] := fun a c => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
    C (σ p.1 a c) * ((-X) ^ a * PowerSeries.coeff p.2 (pochSeries a c)) with hF
  have hFmem : F ∈ pairFamily := by
    have h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k, (fun (a c : ℕ) =>
        C (σ p.1 a c) * ((-X) ^ a * PowerSeries.coeff p.2 (pochSeries a c))) ∈ pairFamily :=
      fun p _ => poly_mul_mem_pairFamily (hσmem p.1) (pochSeries_mem_pairFamily p.2)
    convert Submodule.sum_mem pairFamily h using 1
    funext a c
    simp [hF, Finset.sum_apply]
  convert convolution_mem_binomialFamily hFmem using 1
  funext b
  rw [innerSum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by have := Finset.mem_range.1 ha; omega⟩
  rw [Nat.add_sub_cancel_left, innerSummand, coeff_map_C_mul, hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_C_mul, ← map_natCast (C : ℚ →+* ℚ[X]), ← mul_assoc (C _) (C _), ← map_mul]
  congr 2
  rw [hσ, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_expSeries, coeff_gaussBinom_eq]
  ring

/-- The denominator of the sums. -/
noncomputable def sumDenominator : ℚ[X] := C 2 - C 3 * X + C 2 * X ^ 2

/-- The base of the summands. -/
noncomputable def sumBase : ℚ[X] := -((1 - X) * (1 - C 2 * X))

theorem one_sub_sumBase : 1 - sumBase = sumDenominator := by
  simp only [sumBase, sumDenominator, map_ofNat]
  ring

/-- The coefficients of the summands. -/
theorem coeff_twistSummand_mem (k : ℕ) :
    (fun b : ℕ => PowerSeries.coeff k (twistSummand b)) ∈ binomialFamily sumBase 2 := by
  have hu : ((1 - X) * (1 - C 2 * X) : ℚ[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (add_le_add natDegree_one_sub_X_le
      ((natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))))
  have hP : ∀ j, (fun b : ℕ => PowerSeries.coeff j (pochSeries 0 b)) ∈
      binomialFamily (1 - X) 1 := fun j => by
    simpa using slice_mem_binomialFamily (pochSeries_mem_pairFamily j)
  have hQS : ∀ j, (fun b : ℕ => PowerSeries.coeff j (pochSeries 0 b * innerSum b)) ∈
      binomialFamily ((1 - X) * (1 - C 2 * X)) 2 := by
    intro j
    have h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal j, (fun b : ℕ =>
        PowerSeries.coeff p.1 (pochSeries 0 b) * PowerSeries.coeff p.2 (innerSum b)) ∈
        binomialFamily ((1 - X) * (1 - C 2 * X)) 2 := fun p _ =>
      mul_mem_binomialFamily natDegree_one_sub_X_le
        ((natDegree_sub_le _ _).trans
          (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)))
        (hP p.1) (coeff_innerSum_mem p.2)
    convert Submodule.sum_mem _ h using 1
    funext b
    simp [PowerSeries.coeff_mul, Finset.sum_apply]
  have hpoly : (fun b : ℕ => PowerSeries.coeff k
      (PowerSeries.map C (expSeries (((b + 1).choose 2 : ℕ) - 1)) *
        (pochSeries 0 b * innerSum b))) ∈ binomialFamily ((1 - X) * (1 - C 2 * X)) 2 := by
    have h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k, (fun b : ℕ =>
        C ((thetaPoly p.1).eval (b : ℚ)) *
          PowerSeries.coeff p.2 (pochSeries 0 b * innerSum b)) ∈
        binomialFamily ((1 - X) * (1 - C 2 * X)) 2 := fun p _ =>
      eval_mul_mem_binomialFamily hu _ (hQS p.2)
    convert Submodule.sum_mem _ h using 1
    funext b
    simp [coeff_map_C_mul, coeff_expSeries, eval_thetaPoly, Finset.sum_apply]
  rw [sumBase]
  convert negOnePow_mul_mem_binomialFamily hpoly using 1
  funext b
  rw [twistSummand, PowerSeries.coeff_C_mul]

/-- The values of the summands at `x = 0`. -/
theorem eval_zero_coeff_twistSummand (k b : ℕ) :
    (PowerSeries.coeff k (twistSummand b)).eval 0 = (-1) ^ b * (thetaPoly k).eval (b : ℚ) := by
  have hP : ∀ a c, PowerSeries.map (evalRingHom (0 : ℚ)) (pochSeries a c) = 1 := by
    intro a c
    rw [pochSeries, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp
  have hmap : ∀ f : PowerSeries ℚ,
      PowerSeries.map (evalRingHom (0 : ℚ)) (PowerSeries.map C f) = f := fun f => by
    ext n
    simp
  have hS : PowerSeries.map (evalRingHom (0 : ℚ)) (innerSum b) = 1 := by
    rw [innerSum, map_sum, Finset.sum_eq_single 0]
    · simp [innerSummand, hP, expSeries_zero, gaussBinom_zero_right]
    · intro a _ ha
      simp [innerSummand, ha]
    · simp
  rw [← coe_evalRingHom, ← PowerSeries.coeff_map, twistSummand]
  simp only [map_mul, hP, hS, hmap, PowerSeries.map_C, mul_one]
  rw [PowerSeries.coeff_C_mul, coeff_expSeries, eval_thetaPoly, map_pow, map_neg, map_one]

/-- The substitution `x = e ^ θ`. -/
noncomputable def xExp : ℚ[X] →+* PowerSeries ℚ := (aeval (expSeries 1)).toRingHom

/-- The sums of a family of weight `2`. -/
theorem exists_sum_of_mem_binomialFamily {F : ℕ → ℚ[X]} (hF : F ∈ binomialFamily sumBase 2) :
    ∃ (M : ℕ) (N p : ℚ[X]) (I : ℕ), N.natDegree + 2 ≤ 2 * M ∧
      (∀ b, (F b).eval 0 = (-1) ^ b * p.eval (b : ℚ)) ∧ N.eval 0 = 2 ^ M * abelValue p ∧
      ∀ B, (PowerSeries.X : PowerSeries ℚ) ^ (B - I) ∣
        xExp (sumDenominator ^ M * (∑ b ∈ Finset.range B, F b) - N) := by
  have hX : (PowerSeries.X : PowerSeries ℚ) ∣ xExp sumBase := by
    rw [PowerSeries.X_dvd_iff]
    simp [xExp, sumBase, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mul,
      coeff_expSeries]
  have hDdeg : sumDenominator.natDegree ≤ 2 := by
    rw [sumDenominator]
    compute_degree
  have hD0 : sumDenominator.eval 0 = 2 := by simp [sumDenominator]
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, g, hg, rfl⟩ := hF
    have hgeom : ∀ i B : ℕ, sumBase ^ (B - i) ∣
        sumDenominator ^ (i + 1) * (∑ b ∈ Finset.range B,
          (b.choose i : ℚ[X]) * sumBase ^ (b - i)) - 1 := by
      intro i
      induction i with
      | zero =>
        intro B
        refine ⟨-1, ?_⟩
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_add, pow_one]
        rw [← one_sub_sumBase, mul_neg_geom_sum]
        ring
      | succ i ih =>
        intro B
        have hrec : ∀ B : ℕ, (1 - sumBase) *
            (∑ b ∈ Finset.range B, (b.choose (i + 1) : ℚ[X]) * sumBase ^ (b - (i + 1))) =
            (∑ b ∈ Finset.range B, (b.choose i : ℚ[X]) * sumBase ^ (b - i)) -
              (B.choose (i + 1) : ℚ[X]) * sumBase ^ (B - (i + 1)) := by
          intro B
          induction B with
          | zero => simp
          | succ B hB =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, hB,
              Nat.choose_succ_succ, Nat.cast_add, show B + 1 - (i + 1) = B - i by omega]
            linear_combination choose_succ_mul_pow sumBase B i
        rw [pow_succ, mul_assoc]
        nth_rewrite 2 [← one_sub_sumBase]
        rw [hrec, mul_sub, sub_right_comm]
        exact dvd_sub (dvd_trans (pow_dvd_pow _ (by omega)) (ih B))
          (Dvd.intro_left _ (mul_assoc _ _ _))
    refine ⟨i + 1, g, ((-1 : ℚ) ^ i * g.eval 0) • binomPoly i, i, by omega, fun b => ?_, ?_,
      fun B => ?_⟩
    · rw [eval_smul, eval_binomPoly, binomialTerm]
      simp only [eval_mul, eval_natCast, eval_pow, smul_eq_mul]
      rw [show sumBase.eval 0 = -1 by simp [sumBase]]
      rcases Nat.lt_or_ge b i with hb | hb
      · simp [Nat.choose_eq_zero_of_lt hb]
      · obtain ⟨c, rfl⟩ : ∃ c, b = i + c := ⟨b - i, by omega⟩
        have hi : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
        rw [Nat.add_sub_cancel_left, pow_add]
        linear_combination (-((-1 : ℚ) ^ c * ((i + c).choose i : ℚ) * g.eval 0)) * hi
    · rw [map_smul, abelValue_binomPoly, smul_eq_mul]
      have hi : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination -(g.eval 0) * hi
    · have h := (pow_dvd_pow_of_dvd hX (B - i)).trans
        ((map_pow xExp sumBase (B - i)) ▸ map_dvd xExp (dvd_mul_of_dvd_right (hgeom i B) g))
      convert h using 2
      simp only [binomialTerm, mul_assoc, ← Finset.mul_sum]
      ring
  | zero =>
    refine ⟨1, 0, 0, 0, by simp, fun b => by simp, by simp, fun B => by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨M₁, N₁, p₁, I₁, d₁, v₁, z₁, s₁⟩ := hF
    obtain ⟨M₂, N₂, p₂, I₂, d₂, v₂, z₂, s₂⟩ := hG
    refine ⟨M₁ + M₂, sumDenominator ^ M₂ * N₁ + sumDenominator ^ M₁ * N₂, p₁ + p₂, I₁ + I₂, ?_,
      fun b => by rw [Pi.add_apply, eval_add, v₁, v₂, eval_add]; ring, ?_, fun B => ?_⟩
    · have := natDegree_add_le (sumDenominator ^ M₂ * N₁) (sumDenominator ^ M₁ * N₂)
      have := natDegree_mul_le (p := sumDenominator ^ M₂) (q := N₁)
      have := natDegree_mul_le (p := sumDenominator ^ M₁) (q := N₂)
      have := natDegree_pow_le (p := sumDenominator) (n := M₁)
      have := natDegree_pow_le (p := sumDenominator) (n := M₂)
      have := Nat.mul_le_mul_left M₁ hDdeg
      have := Nat.mul_le_mul_left M₂ hDdeg
      omega
    · simp only [eval_add, eval_mul, eval_pow, hD0, z₁, z₂, map_add, pow_add]
      ring
    · have h₁ := dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X
        (show B - (I₁ + I₂) ≤ B - I₁ by omega)).trans (s₁ B)) (xExp (sumDenominator ^ M₂))
      have h₂ := dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X
        (show B - (I₁ + I₂) ≤ B - I₂ by omega)).trans (s₂ B)) (xExp (sumDenominator ^ M₁))
      convert dvd_add h₁ h₂ using 1
      rw [← map_mul, ← map_mul, ← map_add]
      congr 1
      simp only [Pi.add_apply, Finset.sum_add_distrib, pow_add]
      ring
  | smul c F _ hF =>
    obtain ⟨M, N, p, I, d, v, z, s⟩ := hF
    refine ⟨M, c • N, c • p, I, ?_, fun b => ?_, ?_, fun B => ?_⟩
    · have := natDegree_smul_le c N
      omega
    · rw [Pi.smul_apply, eval_smul, eval_smul, v, smul_eq_mul, smul_eq_mul]
      ring
    · rw [eval_smul, map_smul, z, smul_eq_mul, smul_eq_mul]
      ring
    · convert dvd_mul_of_dvd_right (s B) (xExp (C c)) using 1
      rw [← map_mul]
      congr 1
      simp only [Pi.smul_apply, smul_eq_C_mul, ← Finset.mul_sum]
      ring

/-- **The sum in each degree.** -/
theorem exists_sum_coeff_twistSummand (k : ℕ) :
    ∃ (M : ℕ) (N : ℚ[X]) (I : ℕ), N.natDegree + 2 ≤ 2 * M ∧
      N.eval 0 = 2 ^ M * abelValue (thetaPoly k) ∧
      ∀ B, (PowerSeries.X : PowerSeries ℚ) ^ (B - I) ∣
        xExp (sumDenominator ^ M *
          (∑ b ∈ Finset.range B, PowerSeries.coeff k (twistSummand b)) - N) := by
  obtain ⟨M, N, p, I, d, v, z, s⟩ := exists_sum_of_mem_binomialFamily (coeff_twistSummand_mem k)
  have hp : p = thetaPoly k := poly_ext_nat fun b =>
    mul_left_cancel₀ (pow_ne_zero b (neg_ne_zero.2 one_ne_zero))
      ((v b).symm.trans (eval_zero_coeff_twistSummand k b))
  exact ⟨M, N, I, d, hp ▸ z, s⟩

end ConjectureProofs.GukovManolescu
