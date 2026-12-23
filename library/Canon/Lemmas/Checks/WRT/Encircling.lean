/-
The Kirby colour with a twist, round a strand.
-/
import Canon.Lemmas.WRT.TwistedSum
import Canon.WRT.Bracket

/-!
# The twisted Kirby colour round a strand

An unknot with framing `±1` which carries the Kirby colour `Ω_r` and links a strand once puts a
full twist of the opposite sense into the strand, and multiplies by its own value.  In the
notation of Habiro (habiro-unified-wrt p. 37) this is formula (11.3),
`ev_ζ ⟨Ω_{r,±1}, x⟩ = ev_ζ J_{U_±}(x)` with `Ω_{r,±1} = t^{∓1}(Ω_r) / I_r(U_∓)`: the property
behind the invariance of `WRT.IsLinkValue` under handle slides.  Both sides are linear in `x`, and
here `x` is the Chebyshev polynomial `e_j`.  On the Hopf link with the colours `p` and `e_j` the
bracket is `p(-A^(2j+2) - A^(-2j-2)) * e_j(-A² - A⁻²)`.

## Main results

* `Checks.WRT.eval_twistedColor_mul`: formula (11.3).
-/

open Polynomial Finset WRT

namespace Checks.WRT

variable {R : Type*} [CommRing R]

section Gauss

variable {a b : R} {r : ℕ}

/-- Completing the square in a quadratic Gauss sum. -/
theorem sum_pow_sq_mul_pow (hab : a * b = 1) (ha : a ^ (2 * r) = -1) (k : ℕ) :
    ∑ n ∈ range (2 * r), a ^ (n ^ 2) * a ^ (2 * n * k) =
      b ^ k ^ 2 * ∑ n ∈ range (2 * r), a ^ (n ^ 2) := by
  rw [← sum_range_add_of_forall_add_eq (fun n => a ^ n ^ 2) _ (pow_sq_add_two_mul ha) k, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have h : a ^ k ^ 2 * b ^ k ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  rw [show (n + k) ^ 2 = n ^ 2 + 2 * n * k + k ^ 2 by ring, pow_add, pow_add]
  linear_combination -(a ^ n ^ 2 * a ^ (2 * n * k)) * h

/-- Completing the square in a quadratic Gauss sum, with the inverse. -/
theorem sum_pow_sq_mul_pow_inv (hab : a * b = 1) (ha : a ^ (2 * r) = -1) (k : ℕ) :
    ∑ n ∈ range (2 * r), a ^ (n ^ 2) * b ^ (2 * n * k) =
      b ^ k ^ 2 * ∑ n ∈ range (2 * r), a ^ (n ^ 2) := by
  have hab' (m : ℕ) : a ^ m * b ^ m = 1 := by rw [← mul_pow, hab, one_pow]
  have hb : b ^ (2 * r) = -1 := by linear_combination -hab' (2 * r) + b ^ (2 * r) * ha
  rw [← sum_range_add_of_forall_add_eq (fun n => a ^ n ^ 2 * b ^ (2 * n * k)) (2 * r)
    (fun n => by
      rw [pow_sq_add_two_mul ha, show 2 * (n + 2 * r) * k = 2 * n * k + 2 * r * (2 * k) by ring,
        pow_add, pow_mul b (2 * r), hb, (even_two_mul k).neg_one_pow, mul_one]) k, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [show (n + k) ^ 2 = n ^ 2 + 2 * n * k + k ^ 2 by ring, pow_add, pow_add,
    show 2 * (n + k) * k = 2 * n * k + k ^ 2 + k ^ 2 by ring, pow_add b, pow_add b]
  linear_combination a ^ n ^ 2 * b ^ k ^ 2 *
    (a ^ k ^ 2 * b ^ k ^ 2 * hab' (2 * n * k) + hab' (k ^ 2))

/-- The Gauss sum with two sines, folded. -/
theorem sum_pow_sq_mul_sub_mul_sub [IsDomain R] (hab : a * b = 1) (ha : a ^ (2 * r) = -1)
    (h2 : (2 : R) ≠ 0) (hr : 1 ≤ r) (j : ℕ) :
    ∑ i ∈ range (r - 1), a ^ (i + 1) ^ 2 * (a ^ (2 * (i + 1)) - b ^ (2 * (i + 1))) *
        ((a ^ (2 * (i + 1))) ^ (j + 1) - (b ^ (2 * (i + 1))) ^ (j + 1)) =
      (b ^ (j + 2) ^ 2 - b ^ j ^ 2) * ∑ n ∈ range (2 * r), a ^ (n ^ 2) := by
  have hab' (m : ℕ) : a ^ m * b ^ m = 1 := by rw [← mul_pow, hab, one_pow]
  have hb : b ^ (2 * r) = -1 := by linear_combination -hab' (2 * r) + b ^ (2 * r) * ha
  let g (n : ℕ) : R := a ^ n ^ 2 * (a ^ (2 * n) - b ^ (2 * n)) *
    ((a ^ (2 * n)) ^ (j + 1) - (b ^ (2 * n)) ^ (j + 1))
  have hg (n : ℕ) : g n = a ^ n ^ 2 * a ^ (2 * n * (j + 2)) + a ^ n ^ 2 * b ^ (2 * n * (j + 2)) -
      (a ^ n ^ 2 * a ^ (2 * n * j) + a ^ n ^ 2 * b ^ (2 * n * j)) := by
    simp only [g, pow_mul _ (2 * n)]
    linear_combination -(a ^ n ^ 2 * ((a ^ (2 * n)) ^ j + (b ^ (2 * n)) ^ j)) * hab' (2 * n)
  have hfull : ∑ n ∈ range (2 * r), g n =
      2 * ((b ^ (j + 2) ^ 2 - b ^ j ^ 2) * ∑ n ∈ range (2 * r), a ^ (n ^ 2)) := by
    simp only [hg, sum_sub_distrib, sum_add_distrib, sum_pow_sq_mul_pow hab ha,
      sum_pow_sq_mul_pow_inv hab ha]
    ring
  rw [sum_range_two_mul_eq_two_mul_sum g hr (by simp [g]) (by simp [g, ha, hb])
    (fun k l hkl => by
      have h4 : a ^ (2 * (r + l)) * a ^ (2 * k) = 1 := by
        rw [← pow_add, show 2 * (r + l) + 2 * k = 2 * r * 2 by omega, pow_mul, ha, neg_one_sq]
      have e1 : a ^ (2 * (r + l)) = b ^ (2 * k) := by
        linear_combination b ^ (2 * k) * h4 - a ^ (2 * (r + l)) * hab' (2 * k)
      have e2 : b ^ (2 * (r + l)) = a ^ (2 * k) := by
        linear_combination a ^ (2 * k) * hab' (2 * (r + l)) - b ^ (2 * (r + l)) * h4
      have e3 : a ^ (r + l) ^ 2 = a ^ k ^ 2 := by
        rw [← hkl, show (k + l + l) ^ 2 = k ^ 2 + 2 * (k + l) * (2 * l) by ring, pow_add, hkl,
          pow_mul a (2 * r), ha, pow_mul, neg_one_sq, one_pow, mul_one]
      simp only [g, e1, e2, e3]
      ring), ← two_mul] at hfull
  exact mul_left_cancel₀ h2 hfull

end Gauss

section Colours

variable {a b : R} {r : ℕ}

/-- The Chebyshev polynomials at `-x - x⁻¹`. -/
theorem eval_S_neg_sub {x y : R} (h : x * y = 1) (n : ℕ) :
    (Chebyshev.S R n).eval (-x - y) * (x - y) = (-1) ^ n * (x ^ (n + 1) - y ^ (n + 1)) := by
  have h1 := eval_S_mul_sub (x := -x) (y := -y) (by rw [neg_mul_neg, h]) n
  rw [neg_pow x, neg_pow y, ← sub_eq_add_neg] at h1
  linear_combination -h1

/-- The Kirby colour with one turn, with `j + 1` half turns of the parameter in the argument, as a
Gauss sum. -/
theorem sum_eval_S_mul_eval_S [IsDomain R] (hab : a * b = 1) (ha : a ^ (2 * r) = -1)
    (h2 : (2 : R) ≠ 0) (hr : 1 ≤ r) (j : ℕ) :
    (∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) * a ^ (i * (i + 2)) *
        (Chebyshev.S R i).eval (-a ^ (2 * (j + 1)) - b ^ (2 * (j + 1)))) *
        (a ^ (2 * (j + 1)) - b ^ (2 * (j + 1))) * (a ^ 2 - b ^ 2) * a =
      (b ^ (j + 2) ^ 2 - b ^ j ^ 2) * ∑ n ∈ range (2 * r), a ^ (n ^ 2) := by
  have hab' (m : ℕ) : a ^ m * b ^ m = 1 := by rw [← mul_pow, hab, one_pow]
  rw [← sum_pow_sq_mul_sub_mul_sub hab ha h2 hr j, sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h1 := eval_S_neg_sub (hab' 2) i
  have h3 := eval_S_neg_sub (hab' (2 * (j + 1))) i
  have hs : ((-1 : R) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [← pow_mul] at h1 h3 ⊢
  rw [show (i + 1) ^ 2 = i * (i + 2) + 1 by ring, pow_succ a (i * (i + 2)),
    show 2 * (i + 1) * (j + 1) = 2 * (j + 1) * (i + 1) by ring]
  linear_combination a ^ (i * (i + 2)) * a *
    ((Chebyshev.S R i).eval (-a ^ (2 * (j + 1)) - b ^ (2 * (j + 1))) *
        (a ^ (2 * (j + 1)) - b ^ (2 * (j + 1))) * h1 +
      (-1) ^ i * (a ^ (2 * (i + 1)) - b ^ (2 * (i + 1))) * h3 +
      (a ^ (2 * (i + 1)) - b ^ (2 * (i + 1))) *
        (a ^ (2 * (j + 1) * (i + 1)) - b ^ (2 * (j + 1) * (i + 1))) * hs)

/-- Formula (11.3) for the twist of one sense. -/
theorem eval_twistedColor_one_mul [IsDomain R] (A : Rˣ) (hA : IsPrimitiveRoot (A : R) (4 * r))
    (hr : 2 ≤ r) (j : ℕ) :
    (twistedColor A (range (r - 1)) 1).eval
          (-(A : R) ^ (2 * (j + 1)) - ((A⁻¹ : Rˣ) : R) ^ (2 * (j + 1))) *
        (Chebyshev.S R j).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      colouredStabilizer A (range (r - 1)) 1 * (((twistFactor A j)⁻¹ : Rˣ) : R) *
        (Chebyshev.S R j).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a = -(A : R) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -((A⁻¹ : Rˣ) : R) := ⟨_, rfl⟩
  have hab : a * b = 1 := by rw [ha, hb, neg_mul_neg, Units.mul_inv]
  have hab' (m : ℕ) : a ^ m * b ^ m = 1 := by rw [← mul_pow, hab, one_pow]
  have hpa (m : ℕ) : (A : R) ^ (2 * m) = a ^ (2 * m) := by rw [ha, (even_two_mul m).neg_pow]
  have hpb (m : ℕ) : ((A⁻¹ : Rˣ) : R) ^ (2 * m) = b ^ (2 * m) := by
    rw [hb, (even_two_mul m).neg_pow]
  have har : a ^ (2 * r) = -1 := by rw [← hpa, pow_two_mul_eq_neg_one hA (by omega)]
  have h2 : (2 : R) ≠ 0 := fun h => pow_ne_one_of_lt hA (k := 2 * r) (by omega) (by omega) (by
    rw [hpa, har]
    linear_combination -h)
  have hX : a ^ 2 - b ^ 2 ≠ 0 := fun h => pow_ne_one_of_lt hA (k := 2 * 2) (by omega) (by omega) (by
    rw [hpa]
    linear_combination a ^ 2 * h + hab' 2)
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have ht (i : ℕ) : ((twistFactor A i : Rˣ) : R) = a ^ (i * (i + 2)) := by
    rw [ha, neg_pow, neg_one_pow_mul_add_two_eq]
    simp [twistFactor]
  have ht' : (((twistFactor A j)⁻¹ : Rˣ) : R) = b ^ (j * (j + 2)) := by
    rw [← one_mul (b ^ _), ← Units.inv_mul (twistFactor A j), ht, mul_assoc, hab', mul_one]
  have hδ : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -a ^ 2 - b ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ha, hb, neg_sq, neg_sq]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → R, ∀ j, F j =
      ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-a ^ 2 - b ^ 2) * a ^ (i * (i + 2)) *
        (Chebyshev.S R i).eval (-a ^ (2 * (j + 1)) - b ^ (2 * (j + 1))) := ⟨_, fun _ => rfl⟩
  have hcol (j : ℕ) : (twistedColor A (range (r - 1)) 1).eval
      (-a ^ (2 * (j + 1)) - b ^ (2 * (j + 1))) = F j := by
    rw [twistedColor, eval_finsetSum, hF]
    exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, zpow_one, ht, hδ]
  have hG (j : ℕ) := sum_eval_S_mul_eval_S hab har h2 (by omega) j
  simp only [← hF] at hG
  have hc := eval_S_neg_sub (hab' 2) j
  have key : (b ^ (j + 2) ^ 2 - b ^ j ^ 2) * (a ^ 2 - b ^ 2) =
      (b ^ 4 - 1) * b ^ (j * (j + 2)) * (a ^ (2 * (j + 1)) - b ^ (2 * (j + 1))) := by
    rw [show (j + 2) ^ 2 = j ^ 2 + 2 * j + 2 * j + 4 by ring,
      show j * (j + 2) = j ^ 2 + 2 * j by ring, mul_add 2 j]
    simp only [pow_add, mul_one]
    linear_combination b ^ j ^ 2 * (b ^ (2 * j) * b ^ (2 * j) * b ^ 2 -
      b ^ 2 * b ^ (2 * j) * a ^ (2 * j)) * hab' 2 + b ^ j ^ 2 * (a ^ 2 - b ^ 2) * hab' (2 * j)
  have hA2 := hpa 1
  have hB2 := hpb 1
  rw [mul_one] at hA2 hB2
  rw [colouredStabilizer, hδ, show -a ^ 2 - b ^ 2 = -a ^ (2 * (0 + 1)) - b ^ (2 * (0 + 1)) from rfl,
    ht', hpa, hpb, hA2, hB2, hcol, hcol]
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hX) ha0) ?_
  linear_combination (a ^ 2 - b ^ 2) ^ 2 * a * (F j - F 0 * b ^ (j * (j + 2))) * hc +
    (a ^ 2 - b ^ 2) * (-1) ^ j * hG j +
    (-1) ^ j * (∑ n ∈ range (2 * r), a ^ n ^ 2) * key -
    b ^ (j * (j + 2)) * (-1) ^ j * (a ^ (2 * (j + 1)) - b ^ (2 * (j + 1))) * hG 0

/-- The twist factor at the inverse parameter. -/
theorem twistFactor_inv (A : Rˣ) (i : ℕ) : twistFactor A⁻¹ i = (twistFactor A i)⁻¹ := by
  rw [twistFactor, twistFactor, mul_inv, ← inv_pow, ← inv_pow, inv_neg, inv_one]

/-- The Kirby colour at the inverse parameter has the opposite twists. -/
theorem twistedColor_inv (A : Rˣ) (s : Finset ℕ) (k : ℤ) :
    twistedColor A⁻¹ s k = twistedColor A s (-k) := by
  refine sum_congr rfl fun i _ => ?_
  rw [twistFactor_inv, inv_zpow, zpow_neg, inv_pow, inv_inv, ← neg_add', ← neg_add', add_comm]

/-- **Formula (11.3).**  At a primitive `4r`-th root of unity `A`, `r ≥ 2`, an unknot with framing
`-ε = ∓1` and the Kirby colour which links a strand of colour `e_j` once puts the twist factor
`μ_j ^ ε` into the strand: the bracket of the coloured Hopf link is the value of the unknot with
framing `-ε` times that of the unknot with framing `ε` and colour `e_j`. -/
theorem eval_twistedColor_mul [IsDomain R] (A : Rˣ) (hA : IsPrimitiveRoot (A : R) (4 * r))
    (hr : 2 ≤ r) (ε : ℤˣ) (j : ℕ) :
    (twistedColor A (range (r - 1)) (-ε)).eval
          (-(A : R) ^ (2 * (j + 1)) - ((A⁻¹ : Rˣ) : R) ^ (2 * (j + 1))) *
        (Chebyshev.S R j).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      colouredStabilizer A (range (r - 1)) (-ε) * (((twistFactor A j) ^ (ε : ℤ) : Rˣ) *
        (Chebyshev.S R j).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h := eval_twistedColor_one_mul A⁻¹ (IsPrimitiveRoot.coe_units_iff.2
      (IsPrimitiveRoot.coe_units_iff.1 hA).inv) hr j
    have hs : colouredStabilizer A⁻¹ (range (r - 1)) 1 =
        colouredStabilizer A (range (r - 1)) (-1) := by
      rw [colouredStabilizer, colouredStabilizer, twistedColor_inv, inv_pow, inv_inv, ← neg_add',
        ← neg_add', add_comm]
    rw [twistedColor_inv, hs, twistFactor_inv, inv_inv, inv_inv, ← neg_add', ← neg_add', add_comm,
      add_comm (_ ^ 2), neg_add', neg_add', mul_assoc] at h
    rwa [Units.val_one, zpow_one]
  · rw [Units.val_neg, Units.val_one, neg_neg, zpow_neg_one, ← mul_assoc]
    exact eval_twistedColor_one_mul A hA hr j

end Colours

end Checks.WRT
