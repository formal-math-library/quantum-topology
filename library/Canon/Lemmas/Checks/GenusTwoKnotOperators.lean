/-
The three genus two knot operators that shift the variables commute.
-/
import Canon.Lemmas.DAHA.GenusTwo.Setting

/-!
# The shifting genus two knot operators commute

The operators of the three loops `A₁`, `A₂`, `A₃` commute on all rational functions, for all values
of the parameters.  Each of them is a sum of four shifts with rational coefficients, and a wrong
coefficient or a wrong pair of shifted variables spoils this.

A coefficient depends on the two shifted variables, each to the power `±1` of its shift, and on the
third variable up to inversion.  In these terms two rational identities suffice, one where both
operators shift the common variable the same way and one where the two shifts of it cancel.

## Main results

* `Checks.GenusTwo.commute_knotOperator_A`: the operators of any two `A` loops commute.
-/

open GenusTwoDAHA

namespace Checks.GenusTwo

section Field

variable {F : Type*} [Field F]

/-- The coefficient of the shift of two variables in the operator of an `A` loop, in terms of these
variables `x` and `y`, each to the power of its shift, and of the third variable `v`. -/
def coefficient (t x y v : F) : F :=
  (1 - t * v * (x * y)) * (1 - t * v⁻¹ * (x * y)) / (t * (x * y) * (x - x⁻¹) * (y - y⁻¹))

/-- The coefficient does not change when the third variable is inverted. -/
theorem coefficient_inv (t x y v : F) : coefficient t x y v⁻¹ = coefficient t x y v := by
  rw [coefficient, coefficient, inv_inv, mul_comm (1 - t * v⁻¹ * (x * y))]

/-- The same for a power `±1` of the third variable. -/
theorem coefficient_zpow (t x y v : F) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    coefficient t x y (v ^ a) = coefficient t x y v := by
  rcases ha with rfl | rfl
  · rw [zpow_one]
  · rw [zpow_neg_one, coefficient_inv]

/-- A shift of the third variable by `s ^ a` with `a = ±1` may be read as one of its power `a`. -/
theorem coefficient_zpow_mul (t x y s v : F) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    coefficient t x y (s ^ a * v) = coefficient t x y (s * v ^ a) := by
  rcases ha with rfl | rfl
  · rw [zpow_one, zpow_one]
  · rw [← coefficient_inv, zpow_neg_one, zpow_neg_one, mul_inv, inv_inv]

/-- The identity for two operators that shift the common variable `y` the same way. -/
theorem coefficient_mul_of_same {s t x y v : F} (hs : s ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hv : v ≠ 0) :
    coefficient t x y v * coefficient t (s * y) v (s * x) =
      coefficient t y v x * coefficient t x (s * y) (s * v) := by
  unfold coefficient
  field_simp

/-- The identity for two operators whose shifts of the common variable `y` cancel. -/
theorem coefficient_mul_of_opposite {s t x y v : F} (hs : s ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hv : v ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hy1 : y ^ 2 - 1 ≠ 0) (hv1 : v ^ 2 - 1 ≠ 0)
    (hsy : s ^ 2 * y ^ 2 - 1 ≠ 0) (hys : y ^ 2 - s ^ 2 ≠ 0) :
    coefficient t x y v * coefficient t (s⁻¹ * y⁻¹) v (s * x) +
        coefficient t x y⁻¹ v * coefficient t (s⁻¹ * y) v (s * x) =
      coefficient t y⁻¹ v x * coefficient t x (s⁻¹ * y) (s * v) +
        coefficient t y v x * coefficient t x (s⁻¹ * y⁻¹) (s * v) := by
  have h1 : x - x⁻¹ = (x ^ 2 - 1) / x := by field_simp
  have h2 : y - y⁻¹ = (y ^ 2 - 1) / y := by field_simp
  have h3 : y⁻¹ - y⁻¹⁻¹ = -(y ^ 2 - 1) / y := by field_simp; ring
  have h4 : v - v⁻¹ = (v ^ 2 - 1) / v := by field_simp
  have h5 : s⁻¹ * y⁻¹ - (s⁻¹ * y⁻¹)⁻¹ = -(s ^ 2 * y ^ 2 - 1) / (s * y) := by field_simp; ring
  have h6 : s⁻¹ * y - (s⁻¹ * y)⁻¹ = (y ^ 2 - s ^ 2) / (s * y) := by field_simp
  unfold coefficient
  rw [h1, h2, h3, h4, h5, h6]
  clear h1 h2 h3 h4 h5 h6
  generalize x ^ 2 - 1 = A at *
  generalize y ^ 2 - 1 = B at *
  generalize v ^ 2 - 1 = C at *
  generalize hD : s ^ 2 * y ^ 2 - 1 = D at *
  generalize hE : y ^ 2 - s ^ 2 = E at *
  field_simp
  subst hD hE
  ring

end Field

variable {K : Type*} [Field K]

/-- The coefficients of the operators of the `A` loops in this form. -/
theorem shiftCoefficient_eq (w : Kˣ) (k : Fin 3) {a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) :
    shiftCoefficient w k a b = coefficient (algebraMap K (RatFun K) ((w : K) ^ 2))
      (X (k + 1) ^ a) (X (k + 2) ^ b) (X k) := by
  have h (x : RatFun K) : x⁻¹ - x = -(x - x⁻¹) := (neg_sub _ _).symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [shiftCoefficient, coefficient, zpow_one, zpow_neg, inv_inv, h, mul_neg, neg_mul,
      neg_neg, div_neg, mul_one, Int.cast_one, Int.cast_neg, one_mul, neg_div]

/-- The value of a shift at a variable, with the power taken in the rational functions. -/
theorem qShift_sq_X (u : Kˣ) (e : Fin 3 → ℤ) (k : Fin 3) :
    qShift (u ^ 2) e (X k) = algebraMap K (RatFun K) ((u : K) ^ 2) ^ e k * X k := by
  rw [qShift_X]
  simp

/-- A shift of a coefficient. -/
theorem qShift_coefficient (u : Kˣ) (e : Fin 3 → ℤ) (c : K) (x y v : RatFun K) :
    qShift (u ^ 2) e (coefficient (algebraMap K (RatFun K) c) x y v) =
      coefficient (algebraMap K (RatFun K) c) (qShift (u ^ 2) e x) (qShift (u ^ 2) e y)
        (qShift (u ^ 2) e v) := by
  simp [coefficient]

/-- No shifted variable squares to one. -/
theorem shift_sq_mul_X_sq_sub_one_ne_zero (u : Kˣ) (k : Fin 3) :
    algebraMap K (RatFun K) ((u : K) ^ 2) ^ 2 * X k ^ 2 - 1 ≠ 0 := by
  have h : qShift (u ^ 2) (Pi.single k 1) (X k ^ 2 - 1 : RatFun K) ≠ 0 :=
    (map_ne_zero _).2 (sub_ne_zero.2 (X_sq_ne_one k))
  rwa [map_sub, map_pow, qShift_sq_X, map_one, Pi.single_eq_same, zpow_one, mul_pow] at h

/-- No variable has the square of the step. -/
theorem X_sq_sub_shift_sq_ne_zero (u : Kˣ) (k : Fin 3) :
    X k ^ 2 - algebraMap K (RatFun K) ((u : K) ^ 2) ^ 2 ≠ 0 := by
  have h : qShift (u ^ 2) (Pi.single k (-1)) (X k ^ 2 - 1 : RatFun K) ≠ 0 :=
    (map_ne_zero _).2 (sub_ne_zero.2 (X_sq_ne_one k))
  have hu : algebraMap K (RatFun K) ((u : K) ^ 2) ≠ 0 :=
    (map_ne_zero (algebraMap K (RatFun K))).2 (pow_ne_zero 2 u.ne_zero)
  rw [map_sub, map_pow, qShift_sq_X, map_one, Pi.single_eq_same, zpow_neg_one] at h
  refine fun h0 => h ?_
  rw [mul_pow, sub_eq_zero.1 h0, ← mul_pow, inv_mul_cancel₀ hu, one_pow, sub_self]

/-- One term of the product of the operators of `A_k` and of the next loop. -/
theorem shift_mul_shift_next (u w : Kˣ) (k : Fin 3) (f : RatFun K) {a b c d : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    shiftCoefficient w k a b * qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) b)
        (shiftCoefficient w (k + 1) c d *
          qShift (u ^ 2) (Pi.single (k + 1 + 1) c + Pi.single (k + 1 + 2) d) f) =
      coefficient (algebraMap K (RatFun K) ((w : K) ^ 2)) (X (k + 1) ^ a) (X (k + 2) ^ b)
          (X k ^ d) *
        coefficient (algebraMap K (RatFun K) ((w : K) ^ 2))
          (algebraMap K (RatFun K) ((u : K) ^ 2) ^ (b * c) * X (k + 2) ^ c) (X k ^ d)
          (algebraMap K (RatFun K) ((u : K) ^ 2) * X (k + 1) ^ a) *
        qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) (b + c) + Pi.single k d) f := by
  have e1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have he : (Pi.single (k + 1) a + Pi.single (k + 2) b + (Pi.single (k + 2) c + Pi.single k d) :
      Fin 3 → ℤ) = Pi.single (k + 1) a + Pi.single (k + 2) (b + c) + Pi.single k d := by
    rw [Pi.single_add]; abel
  have n1 : (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) (k + 1) = a := by
    fin_cases k <;> simp
  have n2 : (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) (k + 2) = b := by
    fin_cases k <;> simp
  have n3 : (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) k = 0 := by
    fin_cases k <;> simp
  rw [shiftCoefficient_eq w k ha hb, shiftCoefficient_eq w (k + 1) hc hd, e1, e2, map_mul,
    qShift_coefficient, map_zpow₀, map_zpow₀, qShift_sq_X, qShift_sq_X, qShift_sq_X, n1, n2, n3,
    zpow_zero, one_mul, mul_zpow, ← zpow_mul, coefficient_zpow_mul _ _ _ _ _ ha,
    coefficient_zpow _ _ _ _ hd, ← AlgEquiv.trans_apply, qShift_trans, he, mul_assoc]

/-- One term of the product in the other order. -/
theorem shift_next_mul_shift (u w : Kˣ) (k : Fin 3) (f : RatFun K) {a b c d : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    shiftCoefficient w (k + 1) c d *
        qShift (u ^ 2) (Pi.single (k + 1 + 1) c + Pi.single (k + 1 + 2) d)
          (shiftCoefficient w k a b *
            qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) b) f) =
      coefficient (algebraMap K (RatFun K) ((w : K) ^ 2)) (X (k + 2) ^ c) (X k ^ d)
          (X (k + 1) ^ a) *
        coefficient (algebraMap K (RatFun K) ((w : K) ^ 2)) (X (k + 1) ^ a)
          (algebraMap K (RatFun K) ((u : K) ^ 2) ^ (c * b) * X (k + 2) ^ b)
          (algebraMap K (RatFun K) ((u : K) ^ 2) * X k ^ d) *
        qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) (b + c) + Pi.single k d) f := by
  have e1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have he : (Pi.single (k + 2) c + Pi.single k d + (Pi.single (k + 1) a + Pi.single (k + 2) b) :
      Fin 3 → ℤ) = Pi.single (k + 1) a + Pi.single (k + 2) (b + c) + Pi.single k d := by
    rw [Pi.single_add]; abel
  have n1 : (Pi.single (k + 2) c + Pi.single k d : Fin 3 → ℤ) (k + 1) = 0 := by
    fin_cases k <;> simp
  have n2 : (Pi.single (k + 2) c + Pi.single k d : Fin 3 → ℤ) (k + 2) = c := by
    fin_cases k <;> simp
  have n3 : (Pi.single (k + 2) c + Pi.single k d : Fin 3 → ℤ) k = d := by
    fin_cases k <;> simp
  rw [shiftCoefficient_eq w k ha hb, shiftCoefficient_eq w (k + 1) hc hd, e1, e2, map_mul,
    qShift_coefficient, map_zpow₀, map_zpow₀, qShift_sq_X, qShift_sq_X, qShift_sq_X, n1, n2, n3,
    zpow_zero, one_mul, mul_zpow, ← zpow_mul, coefficient_zpow_mul _ _ _ _ _ hd,
    coefficient_zpow _ _ _ _ ha, ← AlgEquiv.trans_apply, qShift_trans, he, mul_assoc]

/-- The terms of the two products with given shifts of the two variables that are not common. -/
theorem sum_shift_mul_shift_next (u w : Kˣ) (k : Fin 3) (f : RatFun K) {a d : ℤ}
    (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1) :
    ∑ b ∈ ({1, -1} : Finset ℤ), ∑ c ∈ ({1, -1} : Finset ℤ),
      shiftCoefficient w k a b * qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) b)
        (shiftCoefficient w (k + 1) c d *
          qShift (u ^ 2) (Pi.single (k + 1 + 1) c + Pi.single (k + 1 + 2) d) f) =
    ∑ b ∈ ({1, -1} : Finset ℤ), ∑ c ∈ ({1, -1} : Finset ℤ),
      shiftCoefficient w (k + 1) c d *
        qShift (u ^ 2) (Pi.single (k + 1 + 1) c + Pi.single (k + 1 + 2) d)
          (shiftCoefficient w k a b *
            qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) b) f) := by
  have p : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := .inl rfl
  have m : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := .inr rfl
  have hu : algebraMap K (RatFun K) ((u : K) ^ 2) ≠ 0 :=
    (map_ne_zero _).2 (pow_ne_zero 2 u.ne_zero)
  have hw : algebraMap K (RatFun K) ((w : K) ^ 2) ≠ 0 :=
    (map_ne_zero _).2 (pow_ne_zero 2 w.ne_zero)
  have hX (j : Fin 3) := X_ne_zero (K := K) j
  have hx : (X (k + 1) ^ a : RatFun K) ≠ 0 := zpow_ne_zero _ (hX _)
  have hv : (X k ^ d : RatFun K) ≠ 0 := zpow_ne_zero _ (hX _)
  have hq {e : ℤ} (he : e = 1 ∨ e = -1) (j : Fin 3) : (X j ^ e : RatFun K) ^ 2 - 1 ≠ 0 := by
    rcases he with rfl | rfl <;> simpa [sub_eq_zero] using X_sq_ne_one (K := K) j
  have i1 := coefficient_mul_of_same hu hw hx (hX (k + 2)) hv
  have i2 := coefficient_mul_of_same hu hw hx (inv_ne_zero (hX (k + 2))) hv
  have i3 := coefficient_mul_of_opposite hu hw hx (hX (k + 2)) hv (hq ha _)
    (sub_ne_zero.2 (X_sq_ne_one (k + 2))) (hq hd _) (shift_sq_mul_X_sq_sub_one_ne_zero u (k + 2))
    (X_sq_sub_shift_sq_ne_zero u (k + 2))
  simp only [Finset.sum_insert (show (1 : ℤ) ∉ ({-1} : Finset ℤ) by decide), Finset.sum_singleton]
  rw [shift_mul_shift_next u w k f ha p p hd, shift_mul_shift_next u w k f ha p m hd,
    shift_mul_shift_next u w k f ha m p hd, shift_mul_shift_next u w k f ha m m hd,
    shift_next_mul_shift u w k f ha p p hd, shift_next_mul_shift u w k f ha p m hd,
    shift_next_mul_shift u w k f ha m p hd, shift_next_mul_shift u w k f ha m m hd]
  simp only [zpow_one, zpow_neg_one, mul_one, mul_neg, neg_neg, add_neg_cancel, neg_add_cancel]
  linear_combination
    qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) (1 + 1) + Pi.single k d) f * i1 +
    qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) (-1 + -1) + Pi.single k d) f * i2 +
    qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) 0 + Pi.single k d) f * i3

/-- The operators of the loops `A₁`, `A₂` and `A₃` commute with one another. -/
theorem commute_knotOperator_A (u w : Kˣ) (i j : Fin 3) :
    Commute (knotOperator u w (.A i)) (knotOperator u w (.A j)) := by
  have next (k : Fin 3) : Commute (knotOperator u w (.A k)) (knotOperator u w (.A (k + 1))) := by
    refine LinearMap.ext fun f => ?_
    have p : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := .inl rfl
    have m : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := .inr rfl
    have e1 := sum_shift_mul_shift_next u w k f p p
    have e2 := sum_shift_mul_shift_next u w k f p m
    have e3 := sum_shift_mul_shift_next u w k f m p
    have e4 := sum_shift_mul_shift_next u w k f m m
    simp only [Module.End.mul_apply, knotOperator_A_apply, map_add, Finset.sum_singleton,
      Finset.sum_insert (show (1 : ℤ) ∉ ({-1} : Finset ℤ) by decide)] at e1 e2 e3 e4 ⊢
    linear_combination e1 + e2 + e3 + e4
  obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ i = j + 1 := by revert i j; decide
  · exact Commute.refl _
  · exact next i
  · exact (next j).symm

end Checks.GenusTwo
