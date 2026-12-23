/-
The relations of the Yangian as identities of generating series.
-/
import Canon.QuantumGroup.Yangian.DrinfeldTensor
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The relations of the Yangian as identities of fields

Put `ξ_i(u) = 1 + ħ ∑ ξ_{i,r} u^{-r-1}` and `x^±_i(u) = ħ ∑ x^±_{i,r} u^{-r-1}`.  For `ħ ≠ 0` the
relations of the Yangian are equivalent to identities of these series in two variables
`u` and `v`.

## Main definitions

* `Checks.Yangian.IsFieldSystem`: the identities, for elements of any algebra.

## Main results

* `Checks.Yangian.exists_hom_iff_isFieldSystem`: they hold exactly for the images of the generators
  under an algebra map out of the Yangian.
-/

noncomputable section

namespace Checks.Yangian

open PowerSeries QuantumGroup QuantumGroup.Yangian

variable {A : Type*} [Ring A]

/-! ### Series in `u⁻¹` and `v⁻¹` -/

/-- A series in `u⁻¹`, read as one in `u⁻¹` and `v⁻¹`. -/
def inU : A⟦X⟧ →+* A⟦X⟧⟦X⟧ :=
  PowerSeries.map (PowerSeries.C (R := A))

/-- A series in `v⁻¹`, read as one in `u⁻¹` and `v⁻¹`. -/
def inV : A⟦X⟧ →+* A⟦X⟧⟦X⟧ :=
  PowerSeries.C

/-- The coefficient of `u^{-p} v^{-q}`. -/
def co (p q : ℕ) : A⟦X⟧⟦X⟧ →+ A :=
  (coeff q).toAddMonoidHom.comp (coeff p).toAddMonoidHom

/-- Two series in `u⁻¹` and `v⁻¹` with the same coefficients are equal. -/
theorem ext_co {F G : A⟦X⟧⟦X⟧} (h : ∀ p q, co p q F = co p q G) : F = G :=
  PowerSeries.ext fun p => PowerSeries.ext fun q => h p q

/-- The coefficients of the product of a series in `u⁻¹` and one in `v⁻¹` are the products of
coefficients. -/
theorem co_inU_mul_inV (f g : A⟦X⟧) (p q : ℕ) :
    co p q (inU f * inV g) = coeff p f * coeff q g := by
  simp [co, inU, inV]

/-- The coefficients of the product of a series in `v⁻¹` and one in `u⁻¹`, in this order. -/
theorem co_inV_mul_inU (f g : A⟦X⟧) (p q : ℕ) :
    co p q (inV g * inU f) = coeff q g * coeff p f := by
  simp [co, inU, inV]

/-- A multiple of `u⁻¹` has no terms without `u⁻¹`. -/
theorem co_zero_inU_X_mul (F : A⟦X⟧⟦X⟧) (q : ℕ) : co 0 q (inU X * F) = 0 := by
  simp [co, inU]

/-- Multiplication by `u⁻¹` moves the coefficients by one step in the first exponent. -/
theorem co_succ_inU_X_mul (F : A⟦X⟧⟦X⟧) (p q : ℕ) : co (p + 1) q (inU X * F) = co p q F := by
  simp [co, inU, coeff_succ_X_mul]

/-- A multiple of `v⁻¹` has no terms without `v⁻¹`. -/
theorem co_zero_inV_X_mul (F : A⟦X⟧⟦X⟧) (p : ℕ) : co p 0 (inV X * F) = 0 := by
  simp [co, inV]

/-- Multiplication by `v⁻¹` moves the coefficients by one step in the second exponent. -/
theorem co_succ_inV_X_mul (F : A⟦X⟧⟦X⟧) (p q : ℕ) : co p (q + 1) (inV X * F) = co p q F := by
  simp [co, inV, coeff_succ_X_mul]

/-- The coefficients without `v⁻¹` of a series in `u⁻¹` are its own. -/
theorem co_zero_inU (f : A⟦X⟧) (p : ℕ) : co p 0 (inU f) = coeff p f := by
  simp [co, inU]

/-- A series in `u⁻¹` has no terms with `v⁻¹`. -/
theorem co_succ_inU (f : A⟦X⟧) (p q : ℕ) : co p (q + 1) (inU f) = 0 := by
  simp [co, inU]

/-- The coefficients without `u⁻¹` of a series in `v⁻¹` are its own. -/
theorem co_zero_inV (f : A⟦X⟧) (q : ℕ) : co 0 q (inV f) = coeff q f := by
  simp [co, inV]

/-- A series in `v⁻¹` has no terms with `u⁻¹`. -/
theorem co_succ_inV (f : A⟦X⟧) (p q : ℕ) : co (p + 1) q (inV f) = 0 := by
  simp [co, inV]

variable [Algebra ℂ A]

/-- Taking a coefficient is compatible with multiplication by complex numbers. -/
theorem co_smul (b : ℂ) (p q : ℕ) (F : A⟦X⟧⟦X⟧) : co p q (b • F) = b • co p q F := rfl

/-- The series `u⁻¹ v⁻¹ (u - v - b) F`. -/
def timesDiff (b : ℂ) (F : A⟦X⟧⟦X⟧) : A⟦X⟧⟦X⟧ :=
  inV X * F - inU X * F - b • (inU X * (inV X * F))

/-- The constant coefficient of `u⁻¹ v⁻¹ (u - v - b) F` is zero. -/
theorem co_zero_zero_timesDiff (b : ℂ) (F : A⟦X⟧⟦X⟧) : co 0 0 (timesDiff b F) = 0 := by
  simp only [timesDiff, map_sub, co_smul, co_zero_inU_X_mul, co_zero_inV_X_mul]
  simp

/-- The coefficients without `u⁻¹` of `u⁻¹ v⁻¹ (u - v - b) F`. -/
theorem co_zero_succ_timesDiff (b : ℂ) (F : A⟦X⟧⟦X⟧) (q : ℕ) :
    co 0 (q + 1) (timesDiff b F) = co 0 q F := by
  simp only [timesDiff, map_sub, co_smul, co_zero_inU_X_mul, co_succ_inV_X_mul]
  simp

/-- The coefficients without `v⁻¹` of `u⁻¹ v⁻¹ (u - v - b) F`. -/
theorem co_succ_zero_timesDiff (b : ℂ) (F : A⟦X⟧⟦X⟧) (p : ℕ) :
    co (p + 1) 0 (timesDiff b F) = - co p 0 F := by
  simp only [timesDiff, map_sub, co_smul, co_succ_inU_X_mul, co_zero_inV_X_mul]
  simp

/-- The coefficients with both variables of `u⁻¹ v⁻¹ (u - v - b) F`. -/
theorem co_succ_succ_timesDiff (b : ℂ) (F : A⟦X⟧⟦X⟧) (p q : ℕ) :
    co (p + 1) (q + 1) (timesDiff b F) = co (p + 1) q F - co p (q + 1) F - b • co p q F := by
  simp only [timesDiff, map_sub, co_smul, co_succ_inU_X_mul, co_succ_inV_X_mul]

/-! ### Fields -/

/-- The series `c + ħ ∑ y_r u^{-r-1}`, in powers of `u⁻¹`. -/
def field (ħ : ℂ) (c : A) (y : ℕ → A) : A⟦X⟧ :=
  .mk fun n => n.casesOn c fun r => ħ • y r

/-- The constant coefficient of the field is `c`. -/
theorem coeff_zero_field (ħ : ℂ) (c : A) (y : ℕ → A) : coeff 0 (field ħ c y) = c := by
  simp [field]

/-- The coefficient of `u^{-r-1}` in the field is `ħ y_r`. -/
theorem coeff_succ_field (ħ : ℂ) (c : A) (y : ℕ → A) (r : ℕ) :
    coeff (r + 1) (field ħ c y) = ħ • y r := by
  simp [field]

/-- The `ξ` of two nodes commute if and only if their series do. -/
theorem lie_field_eq_zero_iff {ħ : ℂ} (hħ : ħ ≠ 0) (y z : ℕ → A) :
    ⁅inU (field ħ 1 y), inV (field ħ 1 z)⁆ = 0 ↔ ∀ r s, ⁅y r, z s⁆ = 0 := by
  constructor
  · intro h r s
    have := congrArg (co (r + 1) (s + 1)) h
    rw [Ring.lie_def, map_sub, co_inU_mul_inV, co_inV_mul_inU, coeff_succ_field,
      coeff_succ_field, map_zero] at this
    have h2 : (ħ * ħ) • ⁅y r, z s⁆ = 0 := by
      rw [Ring.lie_def, smul_sub]
      simpa [smul_smul] using this
    exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero hħ hħ)
  · intro h
    refine ext_co fun p q => ?_
    rw [Ring.lie_def, map_sub, co_inU_mul_inV, co_inV_mul_inU, map_zero]
    rcases p with - | p <;> rcases q with - | q
    · simp [coeff_zero_field]
    · simp [coeff_zero_field]
    · simp [coeff_zero_field]
    · have := h p q
      rw [Ring.lie_def, sub_eq_zero] at this
      simp [coeff_succ_field, this, smul_smul]

/-! ### Exchange relations -/

/-- The coefficients of `x(u - b)` from those of `(v + b) x(v)`. -/
theorem shiftedOp_succ (x : ℕ → A) (b : ℂ) (r : ℕ) :
    shiftedOp x b (r + 1) = shiftedOp (fun s => x (s + 1) + b • x s) b r := by
  simp only [shiftedOp, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' _ (r + 1)]
  have h1 : ∀ k ∈ Finset.range (r + 1), (((r + 1).choose (k + 1) : ℂ) * b ^ (r + 1 - (k + 1))) •
      x (k + 1) = ((r.choose k : ℂ) * b ^ (r - k)) • x (k + 1) +
        ((r.choose (k + 1) : ℂ) * b ^ (r - k)) • x (k + 1) := fun k _ => by
    rw [Nat.choose_succ_succ', Nat.add_sub_add_right, ← add_smul, Nat.cast_add, add_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, add_assoc]
  congr 1
  rw [Finset.sum_range_succ' (fun k => ((r.choose k : ℂ) * b ^ (r - k)) • b • x k),
    Finset.sum_range_succ]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [smul_smul]
    have : r - k = r - (k + 1) + 1 := by have := Finset.mem_range.1 hk; omega
    rw [this, pow_succ, mul_assoc]
  · simp [smul_smul, pow_succ]

/-- The commutator with the first coefficient, from the exchange relations. -/
theorem lie_apply_zero {f : ℕ → A} (hf : ∀ y : A, ⁅f 0, y⁆ = 0) {b : ℂ} (p : ℕ) :
    ∀ x : ℕ → A, (∀ r s, ⁅f (r + 1), x s⁆ - ⁅f r, x (s + 1)⁆ = b • (f r * x s + x s * f r)) →
      ⁅f (p + 1), x 0⁆ =
        (2 * b) • ∑ k ∈ Finset.antidiagonal p, shiftedOp x b k.1 * f k.2 := by
  induction p with
  | zero =>
    intro x h
    have h0 := h 0 0
    rw [hf, sub_zero] at h0
    have hc : f 0 * x 0 = x 0 * f 0 := sub_eq_zero.1 (hf (x 0))
    simp [h0, hc, shiftedOp, two_mul, add_smul]
  | succ p ih =>
    intro x h
    have h0 := h (p + 1) 0
    have h1 := ih (fun s => x (s + 1) + b • x s) fun r s => by
      have e1 := h r s
      have e2 := h r (s + 1)
      simp only [Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at e1 e2 ⊢
      linear_combination (norm := module) e2 + b • e1
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [shiftedOp_succ x b]
    rw [smul_add, ← h1]
    have h2 : shiftedOp x b 0 = x 0 := by simp [shiftedOp]
    simp only [zero_add, h2, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at h0 ⊢
    linear_combination (norm := module) h0

/-- The relations between one `ξ` and one `x^±`, with `b = ± ħ d_i a_{ij} / 2`, are the identity
`(u - v - b) ξ(u) x(v) = (u - v + b) x(v) ξ(u) - 2 b x(u - b) ξ(u)`, here times `u⁻¹ v⁻¹`. -/
theorem cartan_exchange_iff {ħ : ℂ} (hħ : ħ ≠ 0) (b : ℂ) (ξ x : ℕ → A) :
    timesDiff b (inU (field ħ 1 ξ) * inV (field ħ 0 x)) =
        timesDiff (-b) (inV (field ħ 0 x) * inU (field ħ 1 ξ)) -
          (2 * b) • (inU X * (inV X * inU (field ħ 0 (shiftedOp x b) * field ħ 1 ξ))) ↔
      (∀ s, ⁅ξ 0, x s⁆ = (2 * b / ħ) • x s) ∧
        ∀ r s, ⁅ξ (r + 1), x s⁆ - ⁅ξ r, x (s + 1)⁆ = b • (ξ r * x s + x s * ξ r) := by
  set f := field ħ 1 ξ
  have f0 : coeff 0 f = 1 := coeff_zero_field ħ 1 ξ
  have fs (r : ℕ) : coeff (r + 1) f = ħ • ξ r := coeff_succ_field ħ 1 ξ r
  constructor
  · intro h
    have key (p q : ℕ) : coeff (p + 1) f * ħ • x q - coeff p f * ħ • x (q + 1) -
        b • (coeff p f * ħ • x q) = ħ • x q * coeff (p + 1) f - ħ • x (q + 1) * coeff p f +
          b • (ħ • x q * coeff p f) := by
      have := congrArg (co (p + 1) (q + 2)) h
      rw [map_sub, co_smul, co_succ_inU_X_mul, co_succ_inV_X_mul, co_succ_inU,
        co_succ_succ_timesDiff, co_succ_succ_timesDiff] at this
      simpa only [co_inU_mul_inV, co_inV_mul_inU, coeff_succ_field, smul_zero, sub_zero, neg_smul,
        sub_neg_eq_add] using this
    constructor
    · intro s
      have := key 0 s
      simp only [f0, fs, one_mul, mul_one, zero_add] at this
      have h2 : (ħ * ħ) • ⁅ξ 0, x s⁆ = (ħ * ħ) • ((2 * b / ħ) • x s) := by
        rw [smul_smul, show ħ * ħ * (2 * b / ħ) = 2 * b * ħ by field_simp, Ring.lie_def]
        simp only [mul_smul_comm, smul_mul_assoc] at this
        linear_combination (norm := module) this
      exact smul_right_injective A (mul_ne_zero hħ hħ) h2
    · intro r s
      have := key (r + 1) s
      simp only [fs, mul_smul_comm, smul_mul_assoc] at this
      refine smul_right_injective A (mul_ne_zero hħ hħ) ?_
      simp only [Ring.lie_def]
      linear_combination (norm := module) this
  · rintro ⟨h0, h⟩
    have hf : ∀ r s, ⁅coeff (r + 1) f, x s⁆ - ⁅coeff r f, x (s + 1)⁆ =
        b • (coeff r f * x s + x s * coeff r f) := by
      rintro (- | r) s
      · have := congrArg (ħ • ·) (h0 s)
        simp only [smul_smul, mul_div_cancel₀ _ hħ, Ring.lie_def] at this
        simp only [f0, fs, Ring.lie_def, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]
        linear_combination (norm := module) this
      · have := congrArg (ħ • ·) (h r s)
        simp only [Ring.lie_def] at this
        simp only [fs, Ring.lie_def, mul_smul_comm, smul_mul_assoc]
        linear_combination (norm := module) this
    refine ext_co fun p q => ?_
    rw [map_sub, co_smul]
    rcases p with - | p
    · rw [co_zero_inU_X_mul, smul_zero, sub_zero]
      rcases q with - | q
      · rw [co_zero_zero_timesDiff, co_zero_zero_timesDiff]
      · rw [co_zero_succ_timesDiff, co_zero_succ_timesDiff, co_inU_mul_inV, co_inV_mul_inU, f0,
          one_mul, mul_one]
    · rw [co_succ_inU_X_mul]
      rcases q with - | - | q
      · rw [co_succ_zero_timesDiff, co_succ_zero_timesDiff, co_zero_inV_X_mul, co_inU_mul_inV,
          co_inV_mul_inU, coeff_zero_field]
        simp
      · rw [co_succ_succ_timesDiff, co_succ_succ_timesDiff, co_succ_inV_X_mul, co_zero_inU]
        simp only [co_inU_mul_inV, co_inV_mul_inU, coeff_succ_field, coeff_zero_field, mul_zero,
          zero_mul, smul_zero, sub_zero, zero_sub]
        rcases p with - | p
        · rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, f0]
          simp [coeff_zero_field]
        · have := lie_apply_zero (f := fun r => coeff r f) (b := b)
            (fun y => by rw [f0, Ring.lie_def, one_mul, mul_one, sub_self]) p x hf
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
          simp only [coeff_zero_field, zero_mul, zero_add, coeff_succ_field, smul_mul_assoc,
            ← Finset.smul_sum, Ring.lie_def, mul_smul_comm] at this ⊢
          linear_combination (norm := module) (-ħ) • this
      · rw [co_succ_inV_X_mul, co_succ_inU, co_succ_succ_timesDiff, co_succ_succ_timesDiff]
        have := hf p q
        simp only [co_inU_mul_inV, co_inV_mul_inU, coeff_succ_field, Ring.lie_def, mul_smul_comm,
          smul_mul_assoc] at this ⊢
        linear_combination (norm := module) ħ • this

/-- The relations between two currents of the same sign, with `b = ± ħ d_i a_{ij} / 2`, are the
identity `(u - v - b) x(u) y(v) = (u - v + b) y(v) x(u) + ħ ([x_0, y(v)] - [x(u), y_0])`, here times
`u⁻¹ v⁻¹`. -/
theorem current_exchange_iff {ħ : ℂ} (hħ : ħ ≠ 0) (b : ℂ) (x y : ℕ → A) :
    timesDiff b (inU (field ħ 0 x) * inV (field ħ 0 y)) =
        timesDiff (-b) (inV (field ħ 0 y) * inU (field ħ 0 x)) +
          ħ • (inU X * (inV X * (⁅inU (C (x 0)), inV (field ħ 0 y)⁆ -
            ⁅inU (field ħ 0 x), inV (C (y 0))⁆))) ↔
      ∀ r s, ⁅x (r + 1), y s⁆ - ⁅x r, y (s + 1)⁆ = b • (x r * y s + y s * x r) := by
  constructor
  · intro h r s
    have := congrArg (co (r + 2) (s + 2)) h
    rw [map_add, co_smul, co_succ_inU_X_mul, co_succ_inV_X_mul, co_succ_succ_timesDiff,
      co_succ_succ_timesDiff] at this
    simp only [Ring.lie_def, map_sub, co_inU_mul_inV, co_inV_mul_inU, coeff_succ_field,
      coeff_succ_C, mul_zero, zero_mul, sub_zero, smul_zero, add_zero, mul_smul_comm,
      smul_mul_assoc] at this
    refine smul_right_injective A (mul_ne_zero hħ hħ) ?_
    simp only [Ring.lie_def]
    linear_combination (norm := module) this
  · intro h
    refine ext_co fun p q => ?_
    rw [map_add, co_smul]
    rcases p with - | p
    · rw [co_zero_inU_X_mul, smul_zero, add_zero]
      rcases q with - | q
      · rw [co_zero_zero_timesDiff, co_zero_zero_timesDiff]
      · simp [co_zero_succ_timesDiff, co_inU_mul_inV, co_inV_mul_inU, coeff_zero_field]
    · rw [co_succ_inU_X_mul]
      rcases q with - | q
      · simp [co_succ_zero_timesDiff, co_zero_inV_X_mul, co_inU_mul_inV, co_inV_mul_inU,
          coeff_zero_field]
      · rw [co_succ_inV_X_mul, co_succ_succ_timesDiff, co_succ_succ_timesDiff]
        simp only [Ring.lie_def, map_sub, co_inU_mul_inV, co_inV_mul_inU]
        rcases p with - | p <;> rcases q with - | q
        · simp [coeff_zero_field]
        · simp [coeff_zero_field, coeff_succ_field, coeff_succ_C, smul_sub]
        · simp [coeff_zero_field, coeff_succ_field, coeff_succ_C, smul_sub]
          abel
        · have := h p q
          simp only [Ring.lie_def] at this
          simp only [coeff_succ_field, coeff_succ_C, mul_zero, zero_mul, sub_zero, smul_zero,
            add_zero, mul_smul_comm, smul_mul_assoc]
          linear_combination (norm := module) (ħ * ħ) • this

/-- The relations `[x_r, y_s] = δ ξ_{r+s}` are the identity
`(u - v) [x(u), y(v)] = - δ ħ (ξ(u) - ξ(v))`, here times `u⁻¹ v⁻¹`. -/
theorem lie_current_iff {ħ : ℂ} (hħ : ħ ≠ 0) (δ : ℂ) (x y ξ : ℕ → A) :
    timesDiff 0 ⁅inU (field ħ 0 x), inV (field ħ 0 y)⁆ =
        -((δ * ħ) • (inU X * (inV X * (inU (field ħ 1 ξ) - inV (field ħ 1 ξ))))) ↔
      ∀ r s, ⁅x r, y s⁆ = δ • ξ (r + s) := by
  constructor
  · intro h
    have h0 (r : ℕ) : ⁅x r, y 0⁆ = δ • ξ r := by
      have := congrArg (co (r + 2) 1) h
      rw [map_neg, co_smul, co_succ_inU_X_mul, co_succ_inV_X_mul, co_succ_succ_timesDiff] at this
      simp only [Ring.lie_def, map_sub, co_inU_mul_inV, co_inV_mul_inU, coeff_succ_field,
        coeff_zero_field, co_zero_inU, co_succ_inV, mul_zero, zero_mul, sub_zero, zero_sub,
        zero_smul, mul_smul_comm, smul_mul_assoc] at this
      refine smul_right_injective A (mul_ne_zero hħ hħ) ?_
      simp only [Ring.lie_def]
      linear_combination (norm := module) -this
    have hs (r s : ℕ) : ⁅x r, y (s + 1)⁆ = ⁅x (r + 1), y s⁆ := by
      have := congrArg (co (r + 2) (s + 2)) h
      rw [map_neg, co_smul, co_succ_inU_X_mul, co_succ_inV_X_mul, co_succ_succ_timesDiff] at this
      simp only [Ring.lie_def, map_sub, co_inU_mul_inV, co_inV_mul_inU, coeff_succ_field,
        co_succ_inU, co_succ_inV, sub_zero, smul_zero, neg_zero, zero_smul, mul_smul_comm,
        smul_mul_assoc] at this
      refine smul_right_injective A (mul_ne_zero hħ hħ) ?_
      simp only [Ring.lie_def]
      linear_combination (norm := module) -this
    intro r s
    induction s generalizing r with
    | zero => exact h0 r
    | succ s ih => rw [hs, ih, add_right_comm, add_assoc]
  · intro h
    have h' (r s : ℕ) : x r * y s - y s * x r = δ • ξ (r + s) := h r s
    refine ext_co fun p q => ?_
    rw [map_neg, co_smul]
    rcases p with - | p
    · rw [co_zero_inU_X_mul]
      rcases q with - | q
      · simp [co_zero_zero_timesDiff]
      · simp [co_zero_succ_timesDiff, Ring.lie_def, co_inU_mul_inV, co_inV_mul_inU,
          coeff_zero_field]
    · rw [co_succ_inU_X_mul]
      rcases q with - | q
      · simp [co_succ_zero_timesDiff, co_zero_inV_X_mul, Ring.lie_def, co_inU_mul_inV,
          co_inV_mul_inU, coeff_zero_field]
      · rw [co_succ_inV_X_mul, co_succ_succ_timesDiff]
        simp only [Ring.lie_def, map_sub, co_inU_mul_inV, co_inV_mul_inU]
        rcases p with - | p <;> rcases q with - | q <;>
          simp only [coeff_zero_field, coeff_succ_field, co_zero_inU, co_succ_inU, co_zero_inV,
            co_succ_inV, mul_zero, zero_mul, sub_zero, zero_sub, zero_smul, smul_zero, neg_zero,
            mul_smul_comm, smul_mul_assoc, sub_self]
        · have := h' 0 q
          rw [zero_add] at this
          linear_combination (norm := module) (ħ * ħ) • this
        · have := h' p 0
          rw [add_zero] at this
          linear_combination (norm := module) -(ħ * ħ) • this
        · have h1 := h' (p + 1) q
          have h2 := h' p (q + 1)
          rw [show p + 1 + q = p + (q + 1) by ring] at h1
          linear_combination (norm := module) (ħ * ħ) • h1 - (ħ * ħ) • h2

/-! ### The Serre relation, in several variables -/

section Several

variable {σ : Type*}

/-- A series in the inverse of the variable `k`, among several variables. -/
def inVar (k : σ) (f : A⟦X⟧) : MvPowerSeries σ A :=
  fun n => open Classical in if n = .single k (n k) then coeff (n k) f else 0

omit [Algebra ℂ A] in
/-- The bracket of a series in the variable `k` with a series free of this variable has the brackets
of the coefficients as its coefficients. -/
theorem coeff_lie_inVar (k : σ) (f : A⟦X⟧) {P : MvPowerSeries σ A}
    (hP : ∀ n : σ →₀ ℕ, n k ≠ 0 → MvPowerSeries.coeff n P = 0) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n ⁅inVar k f, P⁆ =
      ⁅coeff (n k) f, MvPowerSeries.coeff (n.erase k) P⁆ := by
  classical
  have h0 (n : σ →₀ ℕ) : MvPowerSeries.coeff n (inVar k f) =
      if n = .single k (n k) then coeff (n k) f else 0 := by
    rw [MvPowerSeries.coeff_apply, inVar]
  have h1 {a b : σ →₀ ℕ} (ha : a = .single k (a k)) (hb : b k = 0) :
      Finsupp.single k ((a + b) k) = a ∧ (a + b).erase k = b := by
    have h1 : (a + b) k = a k := by simp [hb]
    constructor
    · rw [h1, ← ha]
    · rw [Finsupp.erase_add, ha]
      simp [hb]
  rw [Ring.lie_def, Ring.lie_def, map_sub, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    Finset.sum_eq_single (.single k (n k), n.erase k),
    Finset.sum_eq_single (n.erase k, .single k (n k))]
  · simp [h0]
  · rintro ⟨b, a⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rw [h0]
    split_ifs with ha
    · by_cases hb : b k = 0
      · obtain ⟨h2, h3⟩ := h1 ha hb
        subst hab
        rw [add_comm b a, h2, h3] at hne
        exact absurd rfl hne
      · rw [hP b hb, zero_mul]
    · rw [mul_zero]
  · exact fun h => absurd (Finset.mem_antidiagonal.2 (Finsupp.erase_add_single k n)) h
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rw [h0]
    split_ifs with ha
    · by_cases hb : b k = 0
      · obtain ⟨h2, h3⟩ := h1 ha hb
        subst hab
        rw [h2, h3] at hne
        exact absurd rfl hne
      · rw [hP b hb, mul_zero]
    · rw [zero_mul]
  · exact fun h => absurd (Finset.mem_antidiagonal.2 (Finsupp.single_add_erase k n)) h

omit [Algebra ℂ A] in
/-- The coefficients of an iterated bracket of series in distinct variables. -/
theorem coeff_foldr_lie (v : σ) (f g : A⟦X⟧) (L : List σ) (hL : (v :: L).Nodup) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n ((L.map fun k => inVar k f).foldr (fun a b => ⁅a, b⁆) (inVar v g)) =
      open Classical in if ∀ k, n k ≠ 0 → k ∈ v :: L then
        (L.map fun k => coeff (n k) f).foldr (fun a b => ⁅a, b⁆) (coeff (n v) g) else 0 := by
  classical
  induction L generalizing n with
  | nil =>
    rw [List.map_nil, List.foldr_nil, List.map_nil, List.foldr_nil, MvPowerSeries.coeff_apply,
      inVar]
    refine if_congr ⟨fun h k hk => ?_, fun h => ?_⟩ rfl rfl
    · rw [h] at hk
      exact List.mem_singleton.2 (by_contra fun hne => hk (Finsupp.single_eq_of_ne hne))
    · ext k
      by_cases hk : k = v
      · simp [hk]
      · rw [Finsupp.single_eq_of_ne hk]
        exact by_contra fun hne => hk (List.mem_singleton.1 (h k hne))
  | cons k L ih =>
    obtain ⟨hv, hk, hL'⟩ : v ∉ k :: L ∧ k ∉ L ∧ L.Nodup := by
      simpa only [List.nodup_cons] using hL
    have hkv : k ≠ v := fun h => hv (h ▸ List.mem_cons_self)
    have hvL : (v :: L).Nodup := List.nodup_cons.2 ⟨fun h => hv (List.mem_cons_of_mem _ h), hL'⟩
    have hkL : k ∉ v :: L := by simp [hkv, hk]
    rw [List.map_cons, List.foldr_cons, coeff_lie_inVar, ih hvL]
    · by_cases h : ∀ j, n j ≠ 0 → j ∈ v :: k :: L
      · rw [if_pos h, if_pos, List.map_cons, List.foldr_cons, Finsupp.erase_ne hkv.symm]
        · congr 2
          refine List.map_congr_left fun j hj => ?_
          have hjk : j ≠ k := fun h => hk (by rwa [h] at hj)
          rw [Finsupp.erase_ne hjk]
        · intro j hj
          have hjk : j ≠ k := fun h => hj (by rw [h, Finsupp.erase_same])
          have := h j (by rwa [Finsupp.erase_ne hjk] at hj)
          simpa [hjk] using this
      · rw [if_neg h, if_neg, Ring.lie_def, mul_zero, zero_mul, sub_zero]
        intro h'
        refine h fun j hj => ?_
        by_cases hjk : j = k
        · simp [hjk]
        · have := h' j (by rwa [Finsupp.erase_ne hjk])
          rcases List.mem_cons.1 this with h1 | h1 <;> simp [h1]
    · intro m hm
      rw [ih hvL, if_neg fun h => hkL (h k hm)]

omit [Algebra ℂ A] in
/-- An iterated bracket is zero as soon as one of its entries is zero. -/
theorem foldr_lie_eq_zero {L : List A} {y : A} (h : y = 0 ∨ 0 ∈ L) :
    L.foldr (fun a b => ⁅a, b⁆) y = 0 := by
  induction L with
  | nil => simpa using h
  | cons a L ih =>
    rw [List.foldr_cons, Ring.lie_def]
    by_cases ha : a = 0
    · simp [ha]
    · rw [ih (by simpa [Ne.symm ha] using h), mul_zero, zero_mul, sub_zero]

/-- If every entry of an iterated bracket is multiplied by `c`, the bracket is multiplied by a power
of `c`. -/
theorem foldr_lie_smul (c : ℂ) (L : List A) (y : A) :
    (L.map (c • ·)).foldr (fun a b => ⁅a, b⁆) (c • y) =
      c ^ (L.length + 1) • L.foldr (fun a b => ⁅a, b⁆) y := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.foldr_cons, List.length_cons, Ring.lie_def,
      Ring.lie_def]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, pow_succ]
    congr 2
    ring

/-- The Serre relations are the relation
`∑_π [x(u_{π 1}), [x(u_{π 2}), ⋯ [x(u_{π m}), y(v)] ⋯ ]] = 0`
between series in `m + 1` variables. -/
theorem serre_iff {ħ : ℂ} (hħ : ħ ≠ 0) {m : ℕ} (x y : ℕ → A) :
    ∑ π : Equiv.Perm (Fin m), (List.ofFn fun k => inVar (some (π k)) (field ħ 0 x)).foldr
        (fun a b => ⁅a, b⁆) (inVar none (field ħ 0 y)) = (0 : MvPowerSeries (Option (Fin m)) A) ↔
      ∀ (rs : Fin m → ℕ) (s : ℕ), ∑ π : Equiv.Perm (Fin m),
        (List.ofFn fun k => x (rs (π k))).foldr (fun a b => ⁅a, b⁆) (y s) = 0 := by
  classical
  have hc (n : Option (Fin m) →₀ ℕ) (π : Equiv.Perm (Fin m)) :
      MvPowerSeries.coeff n ((List.ofFn fun k => inVar (some (π k)) (field ħ 0 x)).foldr
        (fun a b => ⁅a, b⁆) (inVar none (field ħ 0 y))) =
      (List.ofFn fun k => coeff (n (some (π k))) (field ħ 0 x)).foldr (fun a b => ⁅a, b⁆)
        (coeff (n none) (field ħ 0 y)) := by
    have h := coeff_foldr_lie none (field ħ 0 x) (field ħ 0 y) (List.ofFn fun k => some (π k))
      (List.nodup_cons.2 ⟨by simp, List.nodup_ofFn.2 fun a b h => by simpa using h⟩) n
    rw [List.map_ofFn, List.map_ofFn, if_pos] at h
    · exact h
    · rintro (- | k) -
      · simp
      · exact List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).2 ⟨π.symm k, by simp⟩)
  have hs (rs : Fin m → ℕ) (s : ℕ) (π : Equiv.Perm (Fin m)) :
      (List.ofFn fun k => coeff (rs (π k) + 1) (field ħ 0 x)).foldr (fun a b => ⁅a, b⁆)
        (coeff (s + 1) (field ħ 0 y)) = ħ ^ (m + 1) •
      (List.ofFn fun k => x (rs (π k))).foldr (fun a b => ⁅a, b⁆) (y s) := by
    have h := foldr_lie_smul ħ (List.ofFn fun k => x (rs (π k))) (y s)
    rw [List.length_ofFn, List.map_ofFn] at h
    simp only [coeff_succ_field]
    exact h
  constructor
  · intro h rs s
    have := congrArg (MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm fun k => k.elim (s + 1) fun i => rs i + 1)) h
    rw [map_sum, map_zero] at this
    simp only [hc, Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, hs,
      ← Finset.smul_sum] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ hħ)
  · intro h
    refine MvPowerSeries.ext fun n => ?_
    rw [map_sum, map_zero]
    simp only [hc]
    by_cases hn : ∀ k, n k ≠ 0
    · have h1 := h (fun i => n (some i) - 1) (n none - 1)
      have e (k) : n k = n k - 1 + 1 := (Nat.succ_pred_eq_of_ne_zero (hn k)).symm
      rw [e none]
      have h2 : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), _ := fun π _ =>
        hs (fun i => n (some i) - 1) (n none - 1) π
      simp only [← e (some _)] at h2
      rw [Finset.sum_congr rfl h2, ← Finset.smul_sum, h1, smul_zero]
    · push Not at hn
      obtain ⟨k, hk⟩ := hn
      refine Finset.sum_eq_zero fun π _ => foldr_lie_eq_zero ?_
      rcases k with - | k
      · exact .inl (by rw [hk, coeff_zero_field])
      · exact .inr ((List.mem_ofFn' _ _).2 ⟨π.symm k, by simp [hk, coeff_zero_field]⟩)

end Several

/-! ### The Yangian -/

section Yangian

variable {I : Type*} (C : CartanDatum I) (ħ : ℂ) (x : Bool → I → ℕ → A) (ξ : I → ℕ → A)

/-- The identities of the fields `ξ_i(u) = 1 + ħ ∑ ξ_{i,r} u^{-r-1}` and
`x^±_i(u) = ħ ∑ x^±_{i,r} u^{-r-1}` that stand for the relations of the Yangian.  Those in `u` and
`v` are multiplied by `u⁻¹ v⁻¹`. -/
structure IsFieldSystem : Prop where
  /-- `[ξ_i(u), ξ_j(v)] = 0`. -/
  cartan (i j : I) : ⁅inU (field ħ 1 (ξ i)), inV (field ħ 1 (ξ j))⁆ = 0
  /-- `[ξ_{i,0}, x^±_j(u)] = ± d_i a_{ij} x^±_j(u)`. -/
  weight (ε : Bool) (i j : I) :
    ⁅PowerSeries.C (ξ i 0), field ħ 0 (x ε j)⁆ = (sgn ε * C.pairing i j) • field ħ 0 (x ε j)
  /-- `(u - v ∓ a) ξ_i(u) x^±_j(v) = (u - v ± a) x^±_j(v) ξ_i(u) ∓ 2 a x^±_j(u ∓ a) ξ_i(u)`, with
  `a = ħ d_i a_{ij} / 2`. -/
  cartan_current (ε : Bool) (i j : I) :
    timesDiff (sgn ε * ħ * C.pairing i j / 2) (inU (field ħ 1 (ξ i)) * inV (field ħ 0 (x ε j))) =
      timesDiff (-(sgn ε * ħ * C.pairing i j / 2))
          (inV (field ħ 0 (x ε j)) * inU (field ħ 1 (ξ i))) -
        (2 * (sgn ε * ħ * C.pairing i j / 2)) • (inU X * (inV X *
          inU (field ħ 0 (shiftedOp (x ε j) (sgn ε * ħ * C.pairing i j / 2)) * field ħ 1 (ξ i))))
  /-- `(u - v ∓ a) x^±_i(u) x^±_j(v) =
  (u - v ± a) x^±_j(v) x^±_i(u) + ħ ([x^±_{i,0}, x^±_j(v)] - [x^±_i(u), x^±_{j,0}])`. -/
  current (ε : Bool) (i j : I) :
    timesDiff (sgn ε * ħ * C.pairing i j / 2)
        (inU (field ħ 0 (x ε i)) * inV (field ħ 0 (x ε j))) =
      timesDiff (-(sgn ε * ħ * C.pairing i j / 2))
          (inV (field ħ 0 (x ε j)) * inU (field ħ 0 (x ε i))) +
        ħ • (inU X * (inV X * (⁅inU (PowerSeries.C (x ε i 0)), inV (field ħ 0 (x ε j))⁆ -
          ⁅inU (field ħ 0 (x ε i)), inV (PowerSeries.C (x ε j 0))⁆)))
  /-- `(u - v) [x^+_i(u), x^-_i(v)] = - ħ (ξ_i(u) - ξ_i(v))`. -/
  opposite (i : I) :
    timesDiff 0 ⁅inU (field ħ 0 (x true i)), inV (field ħ 0 (x false i))⁆ =
      -(ħ • (inU X * (inV X * (inU (field ħ 1 (ξ i)) - inV (field ħ 1 (ξ i))))))
  /-- `(u - v) [x^+_i(u), x^-_j(v)] = 0` for `i ≠ j`. -/
  opposite_of_ne (i j : I) (h : i ≠ j) :
    timesDiff 0 ⁅inU (field ħ 0 (x true i)), inV (field ħ 0 (x false j))⁆ = 0
  /-- `∑_π [x^±_i(u_{π 1}), [x^±_i(u_{π 2}), ⋯ [x^±_i(u_{π m}), x^±_j(v)] ⋯ ]] = 0` for `i ≠ j` and
  `m = 1 - a_{ij}`. -/
  serre (ε : Bool) (i j : I) (h : i ≠ j) :
    ∑ π : Equiv.Perm (Fin (C.serreExp i j)),
      (List.ofFn fun k => inVar (some (π k)) (field ħ 0 (x ε i))).foldr (fun a b => ⁅a, b⁆)
        (inVar none (field ħ 0 (x ε j))) = (0 : MvPowerSeries (Option (Fin (C.serreExp i j))) A)

variable {C ħ x ξ}

/-- **The relations of the Yangian as identities of fields.**  For `ħ ≠ 0`, families `x^±_{i,r}` and
`ξ_{i,r}` of an algebra are the images of the generators under an algebra map out of the Yangian if
and only if their generating series satisfy the identities `IsFieldSystem`. -/
theorem exists_hom_iff_isFieldSystem (hħ : ħ ≠ 0) :
    (∃ φ : QuantumGroup.Yangian C ħ →ₐ[ℂ] A,
      (∀ ε i r, φ (Yangian.x C ħ ε i r) = x ε i r) ∧ ∀ i r, φ (Yangian.xi C ħ i r) = ξ i r) ↔
      IsFieldSystem C ħ x ξ := by
  have hb (ε : Bool) (i j : I) : 2 * (sgn ε * ħ * C.pairing i j / 2) / ħ =
      sgn ε * C.pairing i j := by field_simp
  constructor
  · rintro ⟨φ, hx, hξ⟩
    set ψ : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A := φ.comp (RingQuot.mkAlgHom ℂ _) with hψ
    have rel {a b : FreeAlgebra ℂ (Gen I)} (h : Rel C ħ a b) : ψ a = ψ b := by
      rw [hψ, AlgHom.comp_apply, AlgHom.comp_apply, RingQuot.mkAlgHom_rel ℂ h]
    have ψx (ε i r) : ψ (free (.x ε i r)) = x ε i r := hx ε i r
    have ψξ (i r) : ψ (free (.xi i r)) = ξ i r := hξ i r
    have lie (a b : FreeAlgebra ℂ (Gen I)) : ψ ⁅a, b⁆ = ⁅ψ a, ψ b⁆ := by
      simp [Ring.lie_def]
    have h0 (ε i j s) := rel (Rel.xi_zero_x ε i j s)
    have h1 (ε i j r s) := rel (Rel.xi_x ε i j r s)
    have h2 (ε i j r s) := rel (Rel.x_x ε i j r s)
    have h3 (i j r s) := rel (Rel.xi_xi i j r s)
    have h4 (i r s) := rel (Rel.xPlus_xMinus i r s)
    have h5 (i j h r s) := rel (Rel.xPlus_xMinus_of_ne i j h r s)
    simp only [map_sub, lie, map_smul, map_add, map_mul, map_zero, ψx, ψξ] at h0 h1 h2 h3 h4 h5
    have hfold (L : List (FreeAlgebra ℂ (Gen I))) (y : FreeAlgebra ℂ (Gen I)) :
        ψ (L.foldr (fun a b => ⁅a, b⁆) y) = (L.map ψ).foldr (fun a b => ⁅a, b⁆) (ψ y) := by
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.foldr_cons, lie, ih, List.map_cons, List.foldr_cons]
    refine ⟨fun i j => (lie_field_eq_zero_iff hħ _ _).2 (h3 i j), fun ε i j => ?_,
      fun ε i j => (cartan_exchange_iff hħ _ _ _).2 ⟨fun s => ?_, h1 ε i j⟩,
      fun ε i j => (current_exchange_iff hħ _ _ _).2 (h2 ε i j), fun i => ?_, fun i j hij => ?_,
      fun ε i j hij => (serre_iff hħ _ _).2 fun rs s => ?_⟩
    · refine PowerSeries.ext fun r => ?_
      have := h0 ε i j
      simp only [Ring.lie_def] at this
      change _ = (sgn ε * C.pairing i j : ℂ) • coeff r (field ħ 0 (x ε j))
      rw [Ring.lie_def, map_sub, coeff_C_mul, coeff_mul_C]
      rcases r with - | r
      · simp only [coeff_zero_field, mul_zero, zero_mul, sub_zero, smul_zero]
      · rw [coeff_succ_field, mul_smul_comm, smul_mul_assoc, ← smul_sub, this, smul_comm]
    · rw [hb]
      exact h0 ε i j s
    · have := (lie_current_iff hħ 1 (x true i) (x false i) (ξ i)).2 fun r s => by
        rw [one_smul, h4]
      rwa [one_mul] at this
    · have := (lie_current_iff hħ 0 (x true i) (x false j) (ξ i)).2 fun r s => by
        rw [zero_smul, h5 i j hij]
      rwa [zero_mul, zero_smul, neg_zero] at this
    · have := rel (Rel.serre ε i j hij rs s)
      rw [map_sum, map_zero] at this
      simpa only [hfold, List.map_ofFn, Function.comp_def, ψx] using this
  · intro h
    let v : Gen I → A
      | .x ε i r => x ε i r
      | .xi i r => ξ i r
    have hlie (a b : FreeAlgebra ℂ (Gen I)) :
        FreeAlgebra.lift ℂ v ⁅a, b⁆ = ⁅FreeAlgebra.lift ℂ v a, FreeAlgebra.lift ℂ v b⁆ := by
      simp [Ring.lie_def]
    have vx (ε i r) : FreeAlgebra.lift ℂ v (free (.x ε i r)) = x ε i r :=
      FreeAlgebra.lift_ι_apply v _
    have vξ (i r) : FreeAlgebra.lift ℂ v (free (.xi i r)) = ξ i r := FreeAlgebra.lift_ι_apply v _
    have hfold (L : List (FreeAlgebra ℂ (Gen I))) (y : FreeAlgebra ℂ (Gen I)) :
        FreeAlgebra.lift ℂ v (L.foldr (fun a b => ⁅a, b⁆) y) =
          (L.map (FreeAlgebra.lift ℂ v)).foldr (fun a b => ⁅a, b⁆) (FreeAlgebra.lift ℂ v y) := by
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.foldr_cons, hlie, ih, List.map_cons, List.foldr_cons]
    have hv ⦃a b⦄ (hab : Rel C ħ a b) : FreeAlgebra.lift ℂ v a = FreeAlgebra.lift ℂ v b := by
      induction hab with
      | xi_xi i j r s =>
        rw [hlie, vξ, vξ, map_zero]
        exact (lie_field_eq_zero_iff hħ _ _).1 (h.cartan i j) r s
      | xi_zero_x ε i j s =>
        rw [hlie, vξ, vx, map_smul, vx, ← hb]
        exact ((cartan_exchange_iff hħ _ _ _).1 (h.cartan_current ε i j)).1 s
      | xi_x ε i j r s =>
        simp only [map_sub, hlie, map_smul, map_add, map_mul, vx, vξ]
        exact ((cartan_exchange_iff hħ _ _ _).1 (h.cartan_current ε i j)).2 r s
      | x_x ε i j r s =>
        simp only [map_sub, hlie, map_smul, map_add, map_mul, vx]
        exact (current_exchange_iff hħ _ _ _).1 (h.current ε i j) r s
      | xPlus_xMinus i r s =>
        rw [hlie, vx, vx, vξ]
        have := (lie_current_iff hħ 1 _ _ _).1 (by rw [one_mul]; exact h.opposite i) r s
        rwa [one_smul] at this
      | xPlus_xMinus_of_ne i j hij r s =>
        rw [hlie, vx, vx, map_zero]
        have := (lie_current_iff hħ 0 _ _ (ξ i)).1
          (by rw [zero_mul, zero_smul, neg_zero]; exact h.opposite_of_ne i j hij) r s
        rwa [zero_smul] at this
      | serre ε i j hij rs s =>
        rw [map_sum, map_zero]
        simpa only [hfold, List.map_ofFn, Function.comp_def, vx] using
          (serre_iff hħ _ _).1 (h.serre ε i j hij) rs s
    refine ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ v, hv⟩, fun ε i r => ?_, fun i r => ?_⟩
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (vx ε i r)
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (vξ i r)

end Yangian

end Checks.Yangian
