/-
The raising identity of the weight of one crossing in the coloured vertex sum.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The raising identity at a crossing

The weight of one crossing of the coloured vertex sum is written for out counts in `ℤ`, with the
value `0` where no state has them.  When the four counts add up to `2 N + 1`, a weighted sum of
the four weights with one count lowered by one is `0`: the coefficient of the count `x` is
`f x = A ^ (2 (N - x)) (1 - q ^ (N - x + 1)) (1 - q ^ x)` times a factor that changes by
`η ^ 2 * A ^ (2 (N - 2 x))` from a dart to the next one counterclockwise.  This is the statement
that the crossing commutes with the raising operator of the coloured strands.

## Main definitions

* `ColoredJones.Tail.raisingFactor`, `ColoredJones.Tail.raisingRatio`: the coefficient `f` and the
  change of the factor from a dart to the next one.
* `ColoredJones.Tail.crossingWeight`: the weight of a crossing, zero off the states.

## Main results

* `ColoredJones.Tail.crossingWeight_raising`: the identity.
* `ColoredJones.Tail.turn_mul_raisingFactor`: the identity of the two ends of an arc.
* `ColoredJones.Tail.isUnit_raisingFactor`: the coefficients are units inside the range.
-/

open PowerSeries

namespace ColoredJones.Tail

variable {R : Type*} [CommRing R]

/-- The unit `q ^ z`, where `q = A ^ (-4)`. -/
def qUnit (A : Rˣ) (z : ℤ) : Rˣ := A ^ (-4 * z)

/-- The power of `q` of a sum of exponents is the product of the powers. -/
theorem qUnit_add (A : Rˣ) (y z : ℤ) : qUnit A (y + z) = qUnit A y * qUnit A z := by
  rw [qUnit, qUnit, qUnit, ← zpow_add]
  ring_nf

/-- The zeroth power of `q` is one. -/
theorem qUnit_zero (A : Rˣ) : qUnit A 0 = 1 := by simp [qUnit]

/-- The coefficient with which a count `x` is lowered. -/
def raisingFactor (A : Rˣ) (N : ℕ) (x : ℤ) : R :=
  ((A ^ (2 * ((N : ℤ) - x)) : Rˣ) : R) * (1 - (qUnit A (N - x + 1) : R)) * (1 - (qUnit A x : R))

/-- The factor of the next dart counterclockwise over the factor of a dart with the count `x` and
the corner `β`. -/
def raisingRatio (η A : Rˣ) (N : ℕ) (β x : ℤ) : Rˣ :=
  η ^ (4 - 2 * β) * A ^ (2 * ((N : ℤ) - 2 * x))

/-- The coefficient vanishes at the count zero. -/
theorem raisingFactor_zero (A : Rˣ) (N : ℕ) : raisingFactor A N 0 = 0 := by
  simp [raisingFactor, qUnit_zero]

/-- The coefficient vanishes just above the count `N`. -/
theorem raisingFactor_top (A : Rˣ) (N : ℕ) : raisingFactor A N ((N : ℤ) + 1) = 0 := by
  simp [raisingFactor, qUnit_zero]

/-- The coefficient is symmetric up to a power of `A`. -/
theorem raisingFactor_reflect (A : Rˣ) (N : ℕ) (x : ℤ) :
    raisingFactor A N x =
      ((A ^ (2 * ((N : ℤ) - 2 * x + 1)) : Rˣ) : R) * raisingFactor A N (N - x + 1) := by
  have h : A ^ (2 * ((N : ℤ) - x)) =
      A ^ (2 * ((N : ℤ) - 2 * x + 1)) * A ^ (2 * ((N : ℤ) - (N - x + 1))) := by
    rw [← zpow_add]
    ring_nf
  rw [raisingFactor, raisingFactor, h, show (N : ℤ) - (N - x + 1) + 1 = x by ring, Units.val_mul]
  ring

/-- The two ends of an arc with the turn `t`: lowering the count at one end or at the other. -/
theorem turn_mul_raisingFactor (η A : Rˣ) (N : ℕ) (t x : ℤ) :
    ((η ^ (t * (2 * x - N)) : Rˣ) : R) * raisingFactor A N x =
      ((η ^ (2 * t) * A ^ (2 * ((N : ℤ) - 2 * x + 1)) : Rˣ) : R) *
        ((η ^ (t * (2 * (x - 1) - N)) : Rˣ) : R) * raisingFactor A N (N - x + 1) := by
  rw [raisingFactor_reflect A N x,
    show η ^ (t * (2 * x - N)) = η ^ (2 * t) * η ^ (t * (2 * (x - 1) - N)) by
      rw [← zpow_add]; ring_nf]
  push_cast
  ring

/-- The image of `(q)_n`, zero for negative `n`. -/
noncomputable def qNum (φ : PowerSeries ℤ →+* R) (n : ℤ) : R :=
  if n < 0 then 0 else φ (qPochhammerSelf X n.toNat)

/-- The image of `1 / (q)_n`, zero for negative `n`. -/
noncomputable def qDen (φ : PowerSeries ℤ →+* R) (n : ℤ) : R :=
  if n < 0 then 0 else φ (invOfUnit (qPochhammerSelf X n.toNat) 1)

/-- `1` for a count that is not negative, `0` otherwise. -/
def nonnegOne (n : ℤ) : R := if n < 0 then 0 else 1

/-- The factor `1 - q ^ n` hides whether zero is counted as negative. -/
theorem nonnegOne_pred (A : Rˣ) (n : ℤ) :
    (1 - (qUnit A n : R)) * nonnegOne (n - 1) = (1 - (qUnit A n : R)) * nonnegOne n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [nonnegOne, h, show n - 1 < 0 by omega]
  · simp [qUnit_zero]
  · simp [nonnegOne, show ¬ n < 0 by omega, show ¬ n - 1 < 0 by omega]

variable {A : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- Two products of powers of `A` and `η` multiply by adding exponents. -/
theorem zpow_mul_zpow_mul (η A : Rˣ) (a b a' b' : ℤ) :
    A ^ a * η ^ b * (A ^ a' * η ^ b') = A ^ (a + a') * η ^ (b + b') := by
  rw [zpow_add, zpow_add, mul_mul_mul_comm]

/-- The ratio at a corner of value one. -/
theorem raisingRatio_eq (η A : Rˣ) (N : ℕ) (x : ℤ) :
    raisingRatio η A N 1 x = A ^ (2 * ((N : ℤ) - 2 * x)) * η ^ (2 : ℤ) := by
  rw [raisingRatio, mul_comm]
  norm_num

/-- A product of four powers of `A` and `η` collected by base. -/
theorem zpow_mul_mul_zpow (η A : Rˣ) (a b c d : ℤ) :
    A ^ a * η ^ b * η ^ c * A ^ d = A ^ (a + d) * η ^ (b + c) := by
  rw [zpow_add, zpow_add]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- The variable to the power `n` goes to the `n`th power of `q`. -/
theorem map_X_pow (hq : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (n : ℕ) :
    φ (X ^ n) = (qUnit A n : R) := by
  rw [map_pow, hq, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, qUnit]

/-- The product `(q)_(n + 1)` is `(q)_n` times one more factor. -/
theorem qPochhammerSelf_X_succ (n : ℕ) :
    qPochhammerSelf (X : PowerSeries ℤ) (n + 1) = qPochhammerSelf X n * (1 - X ^ (n + 1)) := by
  rw [qPochhammerSelf, Finset.prod_Icc_succ_top (by omega)]
  rfl

/-- `(q)_(n-1) (1 - q ^ n) = (q)_n` for `n ≠ 0`. -/
theorem qNum_pred (hq : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (n : ℤ) :
    (1 - (qUnit A n : R)) * qNum φ (n - 1) = if n = 0 then 0 else qNum φ n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [qNum, h, h.ne, show n - 1 < 0 by omega]
  · simp [qUnit_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [if_neg (by omega), qNum, if_neg (by omega), qNum, if_neg (by omega),
      show ((m : ℤ) + 1).toNat = m + 1 by omega, show ((m : ℤ) + 1 - 1).toNat = m by omega,
      qPochhammerSelf_X_succ, map_mul, map_sub, map_one, map_X_pow hq]
    push_cast
    ring

/-- `1 / (q)_n = (1 - q ^ (n + 1)) / (q)_(n + 1)`, for every integer `n`. -/
theorem qDen_succ (hq : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (n : ℤ) :
    qDen φ n = (1 - (qUnit A (n + 1) : R)) * qDen φ (n + 1) := by
  rcases lt_trichotomy (n + 1) 0 with h | h | h
  · simp [qDen, h, show n < 0 by omega]
  · rw [h]
    simp [qDen, qUnit_zero, show n < 0 by omega]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    rw [qDen, if_neg (by omega), qDen, if_neg (by omega),
      show ((m : ℤ) + 1).toNat = m + 1 by omega, Int.toNat_natCast,
      show (qUnit A ((m : ℤ) + 1) : R) = φ (X ^ (m + 1)) by rw [map_X_pow hq]; push_cast; rfl,
      ← map_one φ, ← map_sub, ← map_mul]
    refine congrArg φ ?_
    rw [← mul_right_inj' (a := qPochhammerSelf (X : PowerSeries ℤ) m) ?_,
      Diagram.PD.qPochhammerSelf_X_mul_invOfUnit, ← mul_assoc, ← qPochhammerSelf_X_succ,
      Diagram.PD.qPochhammerSelf_X_mul_invOfUnit]
    intro h0
    simpa [h0] using Diagram.PD.constantCoeff_qPochhammerSelf_X m

/-- The weight of one crossing with the out counts `m₀, m₁, m₂, m₃` counterclockwise, the darts
`0` and `2` under; it is zero unless they are those of a state. -/
noncomputable def crossingWeight (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ)
    (m₀ m₁ m₂ m₃ : ℤ) : R :=
  ((A ^ ((N : ℤ) ^ 2 - 2 * ((N - m₀) * m₃ + (N - m₂) * m₁)) *
      η ^ (2 * (m₀ + m₂ - N)) : Rˣ) : R) *
    (qNum φ m₀ * qDen φ (N - m₀) * (qNum φ m₂ * qDen φ (N - m₂)) * qDen φ (m₀ + m₂ - N) *
      (nonnegOne m₁ * nonnegOne m₃))

/-- The bounds on the counts of a weight that does not vanish. -/
theorem le_of_crossingWeight_ne_zero {η : Rˣ} {N : ℕ} {m₀ m₁ m₂ m₃ : ℤ}
    (h : crossingWeight η A φ N m₀ m₁ m₂ m₃ ≠ 0) :
    (0 ≤ m₀ ∧ m₀ ≤ N) ∧ 0 ≤ m₁ ∧ (0 ≤ m₂ ∧ m₂ ≤ N) ∧ 0 ≤ m₃ ∧ (N : ℤ) ≤ m₀ + m₂ := by
  contrapose! h
  unfold crossingWeight qNum qDen nonnegOne
  split_ifs <;> try simp only [mul_zero, zero_mul]
  have := h ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega⟩ (by omega)
  omega

variable {η : Rˣ}

/-- **The raising identity at a crossing.** -/
theorem crossingWeight_raising (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (N : ℕ) {m₀ m₁ m₂ m₃ : ℤ}
    (hm : m₀ + m₁ + m₂ + m₃ = 2 * N + 1) {c₀ c₁ c₂ c₃ : R}
    (h₁ : c₁ = (raisingRatio η A N 1 m₀ : R) * c₀) (h₂ : c₂ = (raisingRatio η A N 1 m₁ : R) * c₁)
    (h₃ : c₃ = (raisingRatio η A N 1 m₂ : R) * c₂) :
    c₀ * raisingFactor A N m₀ * crossingWeight η A φ N (m₀ - 1) m₁ m₂ m₃ +
        c₁ * raisingFactor A N m₁ * crossingWeight η A φ N m₀ (m₁ - 1) m₂ m₃ +
        c₂ * raisingFactor A N m₂ * crossingWeight η A φ N m₀ m₁ (m₂ - 1) m₃ +
        c₃ * raisingFactor A N m₃ * crossingWeight η A φ N m₀ m₁ m₂ (m₃ - 1) = 0 := by
  set k : ℤ := m₀ + m₂ - N
  set B : R := qNum φ m₀ * qDen φ (N - m₀) * (qNum φ m₂ * qDen φ (N - m₂)) * qDen φ k *
    (nonnegOne m₁ * nonnegOne m₃) with hB
  set E : ℤ := (N : ℤ) ^ 2 - 2 * ((N - m₀) * m₃ + (N - m₂) * m₁)
  set q : ℤ → R := fun z => (qUnit A z : R) with hqd
  -- a count at an under dart
  have hfac : ∀ a b : ℤ, a + b - N = k → (1 - q a) * (1 - q (N - a + 1)) *
      (qNum φ (a - 1) * qDen φ (N - (a - 1)) * (qNum φ b * qDen φ (N - b)) *
        qDen φ (k - 1)) =
      (1 - q k) * (qNum φ a * qDen φ (N - a) * (qNum φ b * qDen φ (N - b)) * qDen φ k) := by
    intro a b hab
    have e₁ := qNum_pred hq a
    have e₂ := qDen_succ hq (N - a)
    have e₃ := qDen_succ hq (k - 1)
    rw [show (N : ℤ) - a + 1 = N - (a - 1) by ring] at e₂ ⊢
    rw [sub_add_cancel] at e₃
    simp only [hqd]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [qUnit_zero, Units.val_one, sub_self, zero_mul, zero_mul]
      rcases lt_trichotomy k 0 with hk | hk | hk
      · simp [qDen, hk]
      · simp [hk, qUnit_zero]
      · have : qDen φ ((N : ℤ) - b) = 0 := by rw [qDen, if_pos (by omega)]
        simp [this]
    · rw [if_neg ha] at e₁
      rw [e₃, e₂, ← e₁]
      ring
  have t₀ : raisingFactor A N m₀ * crossingWeight η A φ N (m₀ - 1) m₁ m₂ m₃ =
      ((A ^ (2 * (N - m₀) + (E - 2 * m₃)) * η ^ (2 * (k - 1)) : Rˣ) : R) *
        ((1 - q k) * B) := by
    have h := hfac m₀ m₂ rfl
    rw [crossingWeight, raisingFactor,
      show (N : ℤ) ^ 2 - 2 * ((N - (m₀ - 1)) * m₃ + (N - m₂) * m₁) = E - 2 * m₃ by ring,
      show m₀ - 1 + m₂ - (N : ℤ) = k - 1 by ring]
    simp only [hB, zpow_add, Units.val_mul, hqd] at h ⊢
    linear_combination ((A ^ (2 * ((N : ℤ) - m₀)) : Rˣ) : R) * ((A ^ (E - 2 * m₃) : Rˣ) : R) *
      ((η ^ (2 * (k - 1)) : Rˣ) : R) * (nonnegOne m₁ * nonnegOne m₃) * h
  have t₂ : raisingFactor A N m₂ * crossingWeight η A φ N m₀ m₁ (m₂ - 1) m₃ =
      ((A ^ (2 * (N - m₂) + (E - 2 * m₁)) * η ^ (2 * (k - 1)) : Rˣ) : R) *
        ((1 - q k) * B) := by
    have h := hfac m₂ m₀ (by ring)
    rw [crossingWeight, raisingFactor,
      show (N : ℤ) ^ 2 - 2 * ((N - m₀) * m₃ + (N - (m₂ - 1)) * m₁) = E - 2 * m₁ by ring,
      show m₀ + (m₂ - 1) - (N : ℤ) = k - 1 by ring]
    simp only [hB, zpow_add, Units.val_mul, hqd] at h ⊢
    linear_combination ((A ^ (2 * ((N : ℤ) - m₂)) : Rˣ) : R) * ((A ^ (E - 2 * m₁) : Rˣ) : R) *
      ((η ^ (2 * (k - 1)) : Rˣ) : R) * (nonnegOne m₁ * nonnegOne m₃) * h
  have t₁ : raisingFactor A N m₁ * crossingWeight η A φ N m₀ (m₁ - 1) m₂ m₃ =
      ((A ^ (2 * (N - m₁) + (E + 2 * (N - m₂))) * η ^ (2 * k) : Rˣ) : R) *
        ((1 - q (k + m₃)) * (1 - q m₁) * B) := by
    have h := nonnegOne_pred (R := R) A m₁
    rw [crossingWeight, raisingFactor, show (N : ℤ) - m₁ + 1 = k + m₃ by omega,
      show (N : ℤ) ^ 2 - 2 * ((N - m₀) * m₃ + (N - m₂) * (m₁ - 1)) =
        E + 2 * (N - m₂) by ring]
    simp only [hB, zpow_add, Units.val_mul, hqd]
    linear_combination ((A ^ (2 * ((N : ℤ) - m₁)) : Rˣ) : R) *
      ((A ^ E : Rˣ) : R) * ((A ^ (2 * ((N : ℤ) - m₂)) : Rˣ) : R) * ((η ^ (2 * k) : Rˣ) : R) *
      (1 - (qUnit A (k + m₃) : R)) *
      (qNum φ m₀ * qDen φ (N - m₀) * (qNum φ m₂ * qDen φ (N - m₂)) * qDen φ k * nonnegOne m₃) * h
  have t₃ : raisingFactor A N m₃ * crossingWeight η A φ N m₀ m₁ m₂ (m₃ - 1) =
      ((A ^ (2 * (N - m₃) + (E + 2 * (N - m₀))) * η ^ (2 * k) : Rˣ) : R) *
        ((1 - q (k + m₁)) * (1 - q m₃) * B) := by
    have h := nonnegOne_pred (R := R) A m₃
    rw [crossingWeight, raisingFactor, show (N : ℤ) - m₃ + 1 = k + m₁ by omega,
      show (N : ℤ) ^ 2 - 2 * ((N - m₀) * (m₃ - 1) + (N - m₂) * m₁) =
        E + 2 * (N - m₀) by ring]
    simp only [hB, zpow_add, Units.val_mul, hqd]
    linear_combination ((A ^ (2 * ((N : ℤ) - m₃)) : Rˣ) : R) *
      ((A ^ E : Rˣ) : R) * ((A ^ (2 * ((N : ℤ) - m₀)) : Rˣ) : R) * ((η ^ (2 * k) : Rˣ) : R) *
      (1 - (qUnit A (k + m₁) : R)) *
      (qNum φ m₀ * qDen φ (N - m₀) * (qNum φ m₂ * qDen φ (N - m₂)) * qDen φ k * nonnegOne m₁) * h
  -- the four coefficients, after a common unit
  have hη' : ((η ^ (4 : ℤ) : Rˣ) : R) = -((A ^ (2 : ℤ) : Rˣ) : R) := by
    rw [zpow_ofNat, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hη]
  set U : Rˣ := A ^ (E + 2 * (N - m₀) - 2 * m₃) * η ^ (2 * (k - 1)) with hU
  have hsum : m₁ + m₃ = (N : ℤ) + 1 - k := by omega
  have u₁ : ((raisingRatio η A N 1 m₀ * (A ^ (2 * (N - m₁) + (E + 2 * (N - m₂))) *
      η ^ (2 * k)) : Rˣ) : R) = -(U : R) * q (-m₃) := by
    rw [show raisingRatio η A N 1 m₀ * (A ^ (2 * ((N : ℤ) - m₁) + (E + 2 * (N - m₂))) *
        η ^ (2 * k)) = U * η ^ (4 : ℤ) * (A ^ (4 * m₃ - 2)) by
      simp only [raisingRatio_eq, hU, zpow_mul_zpow_mul, zpow_mul_mul_zpow]
      congr 2 <;> omega]
    simp only [Units.val_mul, hη', hqd, qUnit]
    rw [show A ^ (-4 * -m₃) = A ^ (2 : ℤ) * A ^ (4 * m₃ - 2) by rw [← zpow_add]; ring_nf]
    push_cast
    ring
  have u₂ : ((raisingRatio η A N 1 m₁ * raisingRatio η A N 1 m₀ *
      (A ^ (2 * (N - m₂) + (E - 2 * m₁)) * η ^ (2 * (k - 1))) : Rˣ) : R) =
      -(U : R) * q (m₁ - m₃) := by
    rw [show raisingRatio η A N 1 m₁ * raisingRatio η A N 1 m₀ *
        (A ^ (2 * ((N : ℤ) - m₂) + (E - 2 * m₁)) * η ^ (2 * (k - 1))) =
        U * η ^ (4 : ℤ) * (A ^ (4 * m₃ - 4 * m₁ - 2)) by
      simp only [raisingRatio_eq, hU, zpow_mul_zpow_mul, zpow_mul_mul_zpow]
      congr 2 <;> omega]
    simp only [Units.val_mul, hη', hqd, qUnit]
    rw [show A ^ (-4 * (m₁ - m₃)) = A ^ (2 : ℤ) * A ^ (4 * m₃ - 4 * m₁ - 2) by
      rw [← zpow_add]; ring_nf]
    push_cast
    ring
  have u₃ : ((raisingRatio η A N 1 m₂ * raisingRatio η A N 1 m₁ * raisingRatio η A N 1 m₀ *
      (A ^ (2 * (N - m₃) + (E + 2 * (N - m₀))) * η ^ (2 * k)) : Rˣ) : R) =
      (U : R) * q (-m₃) := by
    rw [show raisingRatio η A N 1 m₂ * raisingRatio η A N 1 m₁ * raisingRatio η A N 1 m₀ *
        (A ^ (2 * ((N : ℤ) - m₃) + (E + 2 * (N - m₀))) * η ^ (2 * k)) =
        U * (η ^ (4 : ℤ) * η ^ (4 : ℤ)) * (A ^ (4 * m₃ - 4)) by
      rw [← zpow_add η]
      simp only [raisingRatio_eq, hU, zpow_mul_zpow_mul, zpow_mul_mul_zpow]
      congr 2 <;> omega]
    simp only [Units.val_mul, hη', hqd, qUnit]
    rw [show A ^ (-4 * -m₃) = A ^ (2 : ℤ) * A ^ (2 : ℤ) * A ^ (4 * m₃ - 4) by
      rw [← zpow_add, ← zpow_add]; ring_nf]
    push_cast
    ring
  have u₀ : ((A ^ (2 * (N - m₀) + (E - 2 * m₃)) * η ^ (2 * (k - 1)) : Rˣ) : R) = (U : R) := by
    rw [hU, show 2 * ((N : ℤ) - m₀) + (E - 2 * m₃) = E + 2 * (N - m₀) - 2 * m₃ by ring]
  have hq₁ : q (k + m₃) = q k * q m₃ := by simp [hqd, qUnit_add]
  have hq₃ : q (k + m₁) = q k * q m₁ := by simp [hqd, qUnit_add]
  have hq₂ : q (m₁ - m₃) = q m₁ * q (-m₃) := by simp [hqd, ← Units.val_mul, ← qUnit_add]; ring_nf
  have hq₀ : q m₃ * q (-m₃) = 1 := by
    simp [hqd, ← Units.val_mul, ← qUnit_add, qUnit_zero]
  subst h₁ h₂ h₃
  simp only [Units.val_mul] at u₁ u₂ u₃ u₀ ⊢
  rw [hq₂] at u₂
  rw [hq₁] at t₁
  rw [hq₃] at t₃
  simp only [Units.val_mul] at t₀ t₁ t₂ t₃
  linear_combination c₀ * t₀ + (raisingRatio η A N 1 m₀ : R) * c₀ * t₁ +
    (raisingRatio η A N 1 m₁ : R) * ((raisingRatio η A N 1 m₀ : R) * c₀) * t₂ +
    (raisingRatio η A N 1 m₂ : R) * ((raisingRatio η A N 1 m₁ : R) *
      ((raisingRatio η A N 1 m₀ : R) * c₀)) * t₃ +
    c₀ * ((1 - q k) * B) * u₀ + c₀ * ((1 - q k * q m₃) * (1 - q m₁) * B) * u₁ +
    c₀ * ((1 - q k) * B) * u₂ + c₀ * ((1 - q k * q m₁) * (1 - q m₃) * B) * u₃ +
    c₀ * (U : R) * B * (q k - 1) * hq₀

/-- The coefficients of the raising identity are units for `1 ≤ i ≤ N`. -/
theorem isUnit_raisingFactor (hq : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (N : ℕ) (i : ℤ) (h₁ : 1 ≤ i)
    (h₂ : i ≤ N) : IsUnit (raisingFactor A N i) := by
  have key : ∀ j : ℤ, 1 ≤ j → IsUnit (1 - (qUnit A j : R)) := by
    intro j hj
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
    rw [← map_X_pow hq, ← map_one φ, ← map_sub]
    refine IsUnit.map φ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [show n ≠ 0 by omega]
  exact ((Units.isUnit _).mul (key _ (by omega))).mul (key _ h₁)

end ColoredJones.Tail
