/-
The Gaussian state of a Laurent series with a simple pole.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusState.Current
import Canon.Lemmas.ComplementaryLemmas.TorusState.Laurent

/-!
# The Gaussian state of a Laurent series with a simple pole

Let `E` be a Laurent series with a simple pole and no terms of even order. There is a functional on
the polynomials in the oscillators that the current annihilates when it is smeared against a
derivative of `E`: the Gaussian functional with the covariance
`-(-1)^k (k + l + 1)! E_{k+l+1} / (k! l! E_{-1})`. With a mean `m` in the first oscillator it is an
eigenvector, with eigenvalue `-m E_{-1}`, of the current smeared against `E`.

## Main definitions

* `ComplementaryLemmas.TorusState.covariance`: the covariance.
* `ComplementaryLemmas.TorusState.poleState`: the functional.

## Main results

* `ComplementaryLemmas.TorusState.poleState_smear`: the action of the smeared current.
* `ComplementaryLemmas.TorusState.hasDerivAt_poleState`: the dependence on the mean.
-/

open MvPolynomial VertexOperator ComplementaryLemmas.Gaussian

noncomputable section

namespace ComplementaryLemmas.TorusState

/-- The smeared current is linear in the series. -/
def smearₗ {V : Type*} [AddCommGroup V] [Module ℂ V] (J : VertexOperator ℂ V) :
    LaurentSeries ℂ →ₗ[ℂ] Module.End ℂ V where
  toFun := smear J
  map_add' f g := by rw [smear, smear, smear, add_smul, map_add, Pi.add_apply, neg_add]
  map_smul' c f := by
    rw [smear, smear, smul_assoc, map_smul, Pi.smul_apply, smul_neg, RingHom.id_apply]

/-- A series with a simple pole and no terms of even order. -/
structure IsOddSimplePole (E : LaurentSeries ℂ) : Prop where
  coeff_neg_one_ne_zero : E.coeff (-1) ≠ 0
  coeff_of_lt : ∀ n : ℤ, n < -1 → E.coeff n = 0
  coeff_of_even : ∀ n : ℤ, Even n → E.coeff n = 0

variable {E : LaurentSeries ℂ}

/-- The covariance of the state. -/
def covariance (E : LaurentSeries ℂ) (k l : ℕ) : ℂ :=
  -((-1) ^ k * (k + l + 1).factorial / (k.factorial * l.factorial * E.coeff (-1)) *
    E.coeff (k + l + 1))

/-- It is symmetric. -/
theorem covariance_comm (hE : IsOddSimplePole E) (k l : ℕ) :
    covariance E k l = covariance E l k := by
  rw [covariance, covariance, add_comm (l : ℤ), add_comm l, mul_comm (l.factorial : ℂ)]
  rcases Nat.even_or_odd (k + l) with h | h
  · rw [Nat.even_add] at h
    congr 4
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, (h.1 hk).neg_one_pow]
    · rw [hk.neg_one_pow,
        (Nat.not_even_iff_odd.1 (h.not.1 (Nat.not_even_iff_odd.2 hk))).neg_one_pow]
  · rw [hE.coeff_of_even (k + l + 1) (by exact_mod_cast h.add_one), mul_zero, mul_zero]

/-- The regular part of the iterated derivatives acts by a multiple of the covariance. -/
theorem lowering_iterate_derivative (hE : IsOddSimplePole E) (k : ℕ) :
    lowering ((LaurentSeries.derivative ℂ)^[k] E) =
      -((-1) ^ k * k.factorial * E.coeff (-1)) • covariance E k := by
  funext l
  have h1 : ∀ k : ℕ, (l.factorial : ℂ) * (((l : ℂ) + 1) * ∏ j ∈ Finset.range k,
      ((((l : ℤ) + 1 : ℤ) : ℂ) + 1 + j)) = (k + l + 1).factorial := fun k => by
    induction k with
    | zero =>
      rw [Finset.prod_range_zero, mul_one, zero_add, Nat.factorial_succ]
      push_cast
      ring
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← mul_assoc, mul_assoc (l.factorial : ℂ), ih,
        show k + 1 + l + 1 = k + l + 1 + 1 by ring, Nat.factorial_succ (k + l + 1)]
      push_cast
      ring
  have h2 := hE.coeff_neg_one_ne_zero
  have h3 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h4 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
  have h5 : ((-1) ^ k : ℂ) * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [lowering, Laurent.coeff_iterate_derivative, Pi.smul_apply, smul_eq_mul, covariance, ← h1 k,
    show (l : ℤ) + 1 + k = k + l + 1 by ring]
  field_simp
  linear_combination -(∏ j ∈ Finset.range k, ((((l : ℤ) + 1 : ℤ) : ℂ) + 1 + j)) *
    E.coeff (k + l + 1) * h5

/-- The Gaussian functional with this covariance and the mean `m` in the first oscillator. -/
def poleState (hE : IsOddSimplePole E) (m : ℂ) : MvPolynomial ℕ ℂ →ₗ[ℂ] ℂ :=
  momentAt (covariance_comm hE) (m • Pi.single 0 1)

/-- The functional is normalised. -/
theorem poleState_one (hE : IsOddSimplePole E) (m : ℂ) : poleState hE m 1 = 1 :=
  momentAt_one _ _

/-- The derivative in the mean. -/
theorem hasDerivAt_poleState (hE : IsOddSimplePole E) (f : MvPolynomial ℕ ℂ) (m : ℂ) :
    HasDerivAt (fun m => poleState hE m f) (poleState hE m (constDer (Pi.single 0 1) f)) m :=
  hasDerivAt_momentAt (covariance_comm hE) (Pi.single 0 1) f m

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {J : VertexOperator ℂ V}
  {π : V →ₗ[ℂ] MvPolynomial ℕ ℂ}

/-- The current smeared against a derivative of `E`. -/
theorem poleState_smear_iterate (hE : IsOddSimplePole E)
    (hπ : ∀ (f : LaurentSeries ℂ) (N : ℕ), (∀ i < -(N : ℤ), f.coeff i = 0) → ∀ v, π (smear J f v) =
      -((∑ k ∈ Finset.range N, f.coeff (-(k : ℤ) - 1) • X k) * π v + constDer (lowering f) (π v)))
    (m : ℂ) (k : ℕ) (v : V) :
    poleState hE m (π (smear J ((LaurentSeries.derivative ℂ)^[k] E) v)) =
      if k = 0 then -(E.coeff (-1) * m * poleState hE m (π v)) else 0 := by
  have h1 : ∀ i < -((k + 1 : ℕ) : ℤ), ((LaurentSeries.derivative ℂ)^[k] E).coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) - 1 := ⟨(-i - 1).toNat, by omega⟩
    rw [Laurent.coeff_iterate_derivative_neg hE.coeff_of_lt, if_neg (by omega)]
  have h2 : ∑ j ∈ Finset.range (k + 1), ((LaurentSeries.derivative ℂ)^[k] E).coeff (-(j : ℤ) - 1) •
      (X j : MvPolynomial ℕ ℂ) = ((-1) ^ k * k.factorial * E.coeff (-1)) • X k := by
    simp only [Laurent.coeff_iterate_derivative_neg hE.coeff_of_lt, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, if_true]
  rw [hπ _ (k + 1) h1, h2, lowering_iterate_derivative hE, constDer_smul, map_neg, map_add,
    smul_mul_assoc, map_smul, map_smul, poleState, momentAt_X_mul, smul_eq_mul, smul_eq_mul,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with hk
  · subst hk
    rw [Pi.single_eq_same, pow_zero, Nat.factorial_zero, Nat.cast_one]
    ring
  · rw [Pi.single_eq_of_ne hk]
    ring

/-- **The action of the smeared current** on the state. -/
theorem poleState_smear (hE : IsOddSimplePole E)
    (hπ : ∀ (f : LaurentSeries ℂ) (N : ℕ), (∀ i < -(N : ℤ), f.coeff i = 0) → ∀ v, π (smear J f v) =
      -((∑ k ∈ Finset.range N, f.coeff (-(k : ℤ) - 1) • X k) * π v + constDer (lowering f) (π v)))
    (m a d : ℂ) (c : ℕ → ℂ) (N : ℕ) (v : V) :
    poleState hE m (π (smear J (HahnSeries.single 1 a + HahnSeries.single 0 d +
      ∑ k ∈ Finset.range (N + 1), c k • (LaurentSeries.derivative ℂ)^[k] E) v)) =
        -(a * poleState hE m (constDer (Pi.single 0 1) (π v))) -
          c 0 * E.coeff (-1) * m * poleState hE m (π v) := by
  have h1 : π (smear J (HahnSeries.single 1 a) v) = -(a • constDer (Pi.single 0 1) (π v)) := by
    have h2 : lowering (HahnSeries.single 1 a) = a • Pi.single 0 1 := funext fun k => by
      rcases k with _ | k
      · simp [lowering]
      · rw [lowering, HahnSeries.coeff_single_of_ne (by push_cast; omega), mul_zero, Pi.smul_apply,
          Pi.single_eq_of_ne k.succ_ne_zero, smul_zero]
    rw [hπ _ 0 (fun i hi => HahnSeries.coeff_single_of_ne (by push_cast at hi; omega)),
      Finset.sum_range_zero, zero_mul, zero_add, h2, constDer_smul]
  have h3 : π (smear J (HahnSeries.single 0 d) v) = 0 := by
    have h2 : lowering (HahnSeries.single 0 d) = (0 : ℂ) • (0 : ℕ → ℂ) := funext fun k => by
      rw [lowering, HahnSeries.coeff_single_of_ne (by omega), mul_zero, zero_smul, Pi.zero_apply]
    rw [hπ _ 0 (fun i hi => HahnSeries.coeff_single_of_ne (by push_cast at hi; omega)),
      Finset.sum_range_zero, zero_mul, zero_add, h2, constDer_smul, zero_smul, neg_zero]
  have h4 : ∀ f, smear J f = smearₗ J f := fun f => rfl
  have h5 := poleState_smear_iterate hE hπ m
  simp only [h4] at h1 h3 h5 ⊢
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, h1, h3, h5, map_neg, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, if_true, add_zero]
  ring

end ComplementaryLemmas.TorusState

end
