/-
The twist of a curve as a polynomial in the curve at a root of unity of order twice an odd number.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.OddColourVanishing
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Model

/-!
# The twist polynomial at order `2r`

At a primitive `2r`-th root of unity with `r = 2m + 1` an element killed by `S_(r-1)` and by
`T_r + 2` has the `m` values of a loop round `j < m` strands as its spectrum.  The polynomial with
the twist of the colour `j` at the `j`-th of them conjugates the second curve of a punctured torus
to the third, and for prime `r` the element is a polynomial in it.

## Main results

* `Canon.Skein.oddTwistPolynomial`: the polynomial;
* `Canon.Skein.aeval_oddTwistPolynomial_mul`: it carries the second curve to the third;
* `Canon.Skein.exists_aeval_oddTwistPolynomial`: the curve is a polynomial in it.
-/

noncomputable section

open Polynomial Finset

namespace Canon.Skein

open Encircling (loopEigen)
open Slide (twistValue)

/-- If the polynomials vanishing on finitely many values kill `x`, a polynomial in `x` with the
values `θ` conjugates `y` to `z` as soon as this holds between each two spectral parts. -/
theorem aeval_mul_of_spectral {K B : Type*} [Field K] [Ring B] [Algebra K B] {x y z : B}
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {v : ι → K} (hv : Set.InjOn v s)
    (hx : ∀ Q : K[X], (∀ j ∈ s, Q.eval (v j) = 0) → aeval x Q = 0) (P : K[X]) {a b d : K}
    (hd : d ≠ 0) (h₁ : a • (x * y) - b • (y * x) = d • z)
    (h₃ : a • (z * x) - b • (x * z) = d • y)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ c, a * v i - b * v j = d * c → (a * v j - b * v i) * c = d →
      P.eval (v j) * c = P.eval (v i)) :
    aeval x P * y = z * aeval x P := by
  classical
  set T := aeval x P
  let π : ι → B := fun j => aeval x (Lagrange.basis s v j)
  have hsum : ∑ j ∈ s, π j = 1 := by rw [← map_sum, Lagrange.sum_basis hv hs, map_one]
  have hbasis : ∀ {i j : ι}, i ∈ s → j ∈ s →
      (Lagrange.basis s v i).eval (v j) = if i = j then 1 else 0 := fun {i j} hi hj => by
    split_ifs with h
    · subst h; exact Lagrange.eval_basis_self hv hi
    · exact Lagrange.eval_basis_of_ne h hj
  have hP : ∀ (Q : K[X]) {i : ι}, i ∈ s →
      aeval x Q * π i = Q.eval (v i) • π i ∧ π i * aeval x Q = Q.eval (v i) • π i :=
    fun Q i hi => by
    have h := hx (Q * Lagrange.basis s v i - C (Q.eval (v i)) * Lagrange.basis s v i) fun j hj => by
      simp only [eval_sub, eval_mul, eval_C, hbasis hi hj]
      split_ifs with h <;> simp [h]
    rw [map_sub, sub_eq_zero, map_mul, map_mul, aeval_C, ← Algebra.smul_def] at h
    exact ⟨h, by rw [show π i * aeval x Q = aeval x Q * π i from
      by rw [← map_mul, ← map_mul, mul_comm], h]⟩
  have hX : ∀ {i : ι}, i ∈ s → x * π i = v i • π i ∧ π i * x = v i • π i := fun hi => by
    simpa using hP X hi
  suffices key : ∀ i ∈ s, ∀ j ∈ s, π i * (T * y) * π j = π i * (z * T) * π j by
    calc T * y = (∑ i ∈ s, π i) * (T * y) * ∑ j ∈ s, π j := by rw [hsum, one_mul, mul_one]
      _ = ∑ i ∈ s, ∑ j ∈ s, π i * (T * y) * π j := by rw [Finset.sum_mul, Finset.sum_mul_sum]
      _ = ∑ i ∈ s, ∑ j ∈ s, π i * (z * T) * π j :=
        sum_congr rfl fun i hi => sum_congr rfl (key i hi)
      _ = (∑ i ∈ s, π i) * (z * T) * ∑ j ∈ s, π j := by rw [Finset.sum_mul, Finset.sum_mul_sum]
      _ = z * T := by rw [hsum, one_mul, mul_one]
  intro i hi j hj
  have hb : ∀ w, π i * (x * w) * π j = v i • (π i * w * π j) ∧
      π i * (w * x) * π j = v j • (π i * w * π j) := fun w => by
    constructor
    · rw [← mul_assoc, (hX hi).2, smul_mul_assoc, smul_mul_assoc]
    · rw [mul_assoc, mul_assoc w, (hX hj).1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  have e₁ := congrArg (fun w => π i * w * π j) h₁
  have e₃ := congrArg (fun w => π i * w * π j) h₃
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, (hb y).1, (hb y).2, (hb z).1,
    (hb z).2, smul_smul, ← sub_smul] at e₁ e₃
  have hl : π i * (T * y) * π j = P.eval (v i) • (π i * y * π j) := by
    rw [← mul_assoc, (hP P hi).2, smul_mul_assoc, smul_mul_assoc]
  have hr' : π i * (z * T) * π j = P.eval (v j) • (π i * z * π j) := by
    rw [mul_assoc, mul_assoc z, (hP P hj).1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  rw [hl, hr']
  set c := d⁻¹ * (a * v i - b * v j)
  have hz : π i * z * π j = c • (π i * y * π j) := by
    rw [← smul_smul, e₁, inv_smul_smul₀ hd]
  rw [hz, smul_smul] at e₃ ⊢
  rcases eq_or_ne (π i * y * π j) 0 with h0 | h0
  · simp [h0]
  · congr 1
    exact (hc i hi j hj c (mul_inv_cancel_left₀ hd _).symm (smul_left_injective K h0 e₃)).symm

variable {A : ℂˣ} {m : ℕ}

/-- Powers of a primitive root agree exactly when the exponents agree modulo the order. -/
private theorem pow_eq_pow_iff {n : ℕ} (hA : IsPrimitiveRoot A n) {a b : ℕ} :
    (A : ℂ) ^ a = (A : ℂ) ^ b ↔ a % n = b % n := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_inj_mod,
    ← hA.eq_orderOf]

variable (hA : IsPrimitiveRoot A (2 * (2 * m + 1)))
include hA

/-- Half the order gives `-1`. -/
private theorem pow_half : (A : ℂ) ^ (2 * m + 1) = -1 := by
  have h : ((A : ℂ) ^ (2 * m + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  refine (sq_eq_one_iff.1 h).resolve_left fun h1 => ?_
  rw [← pow_zero (A : ℂ), pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h1
  omega

/-- The values of the loops round fewer than `m` strands and their negatives are distinct. -/
private theorem injOn_signedLoopEigen : Set.InjOn
    (fun j => if j < m then loopEigen A j else -loopEigen A (j - m))
    (range (2 * m) : Finset ℕ) := by
  have key : ∀ a b : ℕ, 0 < a → a < 2 * (2 * m + 1) → b < 2 * (2 * m + 1) →
      -((A : ℂ) ^ a + ((A : ℂ) ^ a)⁻¹) = -((A : ℂ) ^ b + ((A : ℂ) ^ b)⁻¹) →
      a = b ∨ a + b = 2 * (2 * m + 1) := by
    intro a b h0 ha hb h
    rw [neg_inj] at h
    have ha0 : (A : ℂ) ^ a ≠ 0 := pow_ne_zero _ A.ne_zero
    have hb0 : (A : ℂ) ^ b ≠ 0 := pow_ne_zero _ A.ne_zero
    rcases mul_eq_zero.1 (show ((A : ℂ) ^ a - (A : ℂ) ^ b) * ((A : ℂ) ^ a * (A : ℂ) ^ b - 1) = 0 by
      field_simp at h
      linear_combination h) with h1 | h1
    · refine .inl ?_
      rw [sub_eq_zero, pow_eq_pow_iff hA, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      exact h1
    · refine .inr ?_
      rw [sub_eq_zero, ← pow_add, ← pow_zero (A : ℂ), pow_eq_pow_iff hA, Nat.zero_mod] at h1
      rcases lt_or_ge (a + b) (2 * (2 * m + 1)) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h1
        omega
  let e : ℕ → ℕ := fun j => if j < m then 2 * j + 2 else 2 * m + 1 + (2 * (j - m) + 2)
  have he : ∀ j, (if j < m then loopEigen A j else -loopEigen A (j - m)) =
      -((A : ℂ) ^ e j + ((A : ℂ) ^ e j)⁻¹) := fun j => by
    simp only [e]
    split_ifs
    · exact loopEigen_eq A j
    · rw [loopEigen_eq, pow_add _ (2 * m + 1), pow_half hA, neg_one_mul, inv_neg]
      ring
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  simp only [he] at h
  have := key _ _ (by simp only [e]; split_ifs <;> omega) (by simp only [e]; split_ifs <;> omega)
    (by simp only [e]; split_ifs <;> omega) h
  simp only [e] at this
  split_ifs at this <;> omega

/-- The loops round fewer than `m` strands have distinct values. -/
theorem injOn_loopEigen_of_odd : Set.InjOn (loopEigen A) (range m : Finset ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact injOn_signedLoopEigen hA (by simp; omega) (by simp; omega) (by simp [hi, hj, h])

/-- The loops round fewer than `m` strands have values with distinct squares. -/
theorem injOn_sq_loopEigen_of_odd :
    Set.InjOn (fun j => loopEigen A j ^ 2) (range m : Finset ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
  · exact injOn_loopEigen_of_odd hA (by simpa using hi) (by simpa using hj) e
  · have := injOn_signedLoopEigen hA (x₁ := i) (by simp; omega) (x₂ := j + m) (by simp; omega)
      (by simp [hi, e])
    omega

/-- The values of the loops and their negatives are roots of `S_(r-1)`. -/
private theorem chebyshevS_eval_signedLoopEigen {j : ℕ} (hj : j < 2 * m) :
    (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)).eval
      (if j < m then loopEigen A j else -loopEigen A (j - m)) = 0 := by
  suffices key : ∀ i < m, (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)).eval (loopEigen A i) = 0 by
    split_ifs with h
    · exact key j h
    · have h2 := congrArg (eval (loopEigen A (j - m))) (chebyshevS_comp_neg_X ℂ (2 * m))
      rw [eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_neg, eval_one,
        key _ (by omega), mul_zero] at h2
      exact h2
  intro i hi
  have h := chebyshevS_eval_neg_add_inv_mul (pow_ne_zero (2 * i + 2) A.ne_zero) (2 * m)
  rw [← loopEigen_eq] at h
  have h1 : ((A : ℂ) ^ (2 * i + 2)) ^ (2 * m + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, pow_half hA, Even.neg_one_pow ⟨i + 1, by ring⟩]
  rw [inv_pow, h1, inv_one, sub_self, mul_zero] at h
  refine (mul_eq_zero.1 h).resolve_right fun h2 => ?_
  rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ A.ne_zero), ← pow_add,
    ← pow_zero (A : ℂ), pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
  omega

variable {B : Type*} [Ring B] [Algebra ℂ B] {x : B}

/-- A polynomial that vanishes at the values of the loops kills what `S_(r-1)` and `T_r + 2`
kill. -/
theorem aeval_eq_zero_of_eval_loopEigen_of_odd
    (hS : aeval x (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0)
    (hC : aeval x (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0) {Q : ℂ[X]}
    (hQ : ∀ j < m, Q.eval (loopEigen A j) = 0) : aeval x Q = 0 := by
  obtain ⟨hmon, hdeg⟩ := chebyshevS_monic_and_natDegree ℂ (2 * m)
  set Q' := Q * (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) - 2)
  have hdiv : Q' %ₘ Chebyshev.S ℂ ((2 * m : ℕ) : ℤ) = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := range (2 * m))
      (injOn_signedLoopEigen hA) ((degree_modByMonic_lt Q' hmon).trans_eq (by
        rw [card_range, degree_eq_natDegree hmon.ne_zero, hdeg])) fun j hj => ?_
    rw [modByMonic_eq_sub_mul_div Q', eval_sub, eval_mul (p := Chebyshev.S ℂ _),
      chebyshevS_eval_signedLoopEigen hA (mem_range.1 hj), zero_mul, sub_zero]
    simp only [Q', eval_mul, eval_sub, eval_ofNat]
    split_ifs with h
    · rw [hQ j h, zero_mul]
    · have h1 : ((A : ℂ) ^ (2 * (j - m) + 2)) ^ (2 * m + 1) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, pow_half hA, Even.neg_one_pow ⟨j - m + 1, by ring⟩]
      rw [loopEigen_eq, neg_neg, SkewCommModel.eval_C_add_inv (pow_ne_zero _ A.ne_zero),
        h1]
      norm_num
  have h0 : aeval x Q' = 0 := by
    rw [← modByMonic_add_div Q' (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)), hdiv, zero_add, map_mul, hS,
      zero_mul]
  simp only [Q', map_mul, map_sub, map_add, map_ofNat] at h0 hC
  rw [eq_neg_of_add_eq_zero_left hC, show (-2 - 2 : B) = algebraMap ℂ B (-4) by
    rw [map_neg, map_ofNat]; norm_num, ← Algebra.commutes, ← Algebra.smul_def] at h0
  exact (smul_eq_zero_iff_right (by norm_num : (-4 : ℂ) ≠ 0)).1 h0

omit hA in
/-- The twist of the colour `j` at the value of a loop round `j < m` strands, as a polynomial in
the loop. -/
def oddTwistPolynomial (A : ℂˣ) (m : ℕ) : ℂ[X] :=
  Lagrange.interpolate (range m) (loopEigen A) fun j => twistValue A j

/-- The twist polynomial takes the twists as values. -/
theorem eval_oddTwistPolynomial {j : ℕ} (hj : j < m) :
    (oddTwistPolynomial A m).eval (loopEigen A j) = twistValue A j :=
  Lagrange.eval_interpolate_at_node _ (injOn_loopEigen_of_odd hA) (mem_range.2 hj)

variable (hS : aeval x (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0)
  (hC : aeval x (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0)
include hS hC

/-- The value of the twist polynomial is invertible. -/
theorem isUnit_aeval_oddTwistPolynomial : IsUnit (aeval x (oddTwistPolynomial A m)) := by
  refine IsUnit.of_pow_eq_one (n := 2 * (2 * m + 1)) ?_ (by omega)
  refine sub_eq_zero.1 ?_
  rw [← map_pow, ← map_one (aeval (R := ℂ) x), ← map_sub]
  refine aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC fun j hj => ?_
  have h1 : (A : ℂ) ^ (2 * (2 * m + 1)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  rw [eval_sub, eval_pow, eval_one, eval_oddTwistPolynomial hA hj, twistValue, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm (j ^ 2 + 2 * j), pow_mul (A : ℂ), h1, one_pow, mul_one,
    Even.neg_one_pow ⟨(2 * m + 1) * j, by ring⟩, sub_self]

/-- If `y`, `z` satisfy with `x` the relations of the curves of a punctured torus, the twist
polynomial of `x` carries `y` to `z`. -/
theorem aeval_oddTwistPolynomial_mul (hm : 1 ≤ m) {y z : B}
    (h₁ : (A : ℂ) • (x * y) - (↑A⁻¹ : ℂ) • (y * x) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • z)
    (h₃ : (A : ℂ) • (z * x) - (↑A⁻¹ : ℂ) • (x * z) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • y) :
    aeval x (oddTwistPolynomial A m) * y = z * aeval x (oddTwistPolynomial A m) := by
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have hd : (A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2 ≠ 0 := fun h0 => by
    have h4 : (A : ℂ) ^ 4 = (A : ℂ) ^ 0 := by
      field_simp at h0
      linear_combination h0
    rw [pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h4
    omega
  refine aeval_mul_of_spectral (nonempty_range_iff.2 (by omega)) (injOn_loopEigen_of_odd hA)
    (fun Q hQ => aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC fun j hj =>
      hQ j (mem_range.2 hj)) _ (by rwa [Units.val_inv_eq_inv_val]) h₁ h₃
    fun i hi j hj c hc h => ?_
  rw [mem_range] at hi hj
  rw [eval_oddTwistPolynomial hA hi, eval_oddTwistPolynomial hA hj]
  simp only [loopEigen_eq, Units.val_inv_eq_inv_val] at hc h
  have hsucc : ∀ k : ℕ,
      twistValue A (k + 1) = -(A : ℂ) ^ (2 * k + 3) * twistValue A k := fun k => by
    rw [twistValue, twistValue, show (k + 1) ^ 2 + 2 * (k + 1) = (2 * k + 3) + (k ^ 2 + 2 * k) by
      ring, pow_add, pow_succ]
    ring
  set u := (A : ℂ) ^ (2 * i + 2) with hu
  set w := (A : ℂ) ^ (2 * j + 2) with hw
  have hu0 : u ≠ 0 := pow_ne_zero _ ha
  have hw0 : w ≠ 0 := pow_ne_zero _ ha
  have hq : (w - u * (A : ℂ) ^ 2) * (w * (u * (A : ℂ) ^ 2) - 1) * (u - w * (A : ℂ) ^ 2) *
      (u * w - (A : ℂ) ^ 2) / (w * u * (A : ℂ) ^ 2) ^ 2 = 0 := by
    have e : ((A : ℂ) * -(w + w⁻¹) - (A : ℂ)⁻¹ * -(u + u⁻¹)) *
        ((A : ℂ) * -(u + u⁻¹) - (A : ℂ)⁻¹ * -(w + w⁻¹)) -
          ((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 = 0 := by
      linear_combination ((A : ℂ) * -(w + w⁻¹) - (A : ℂ)⁻¹ * -(u + u⁻¹)) * hc +
        ((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * h
    rw [← e]
    field_simp
    ring
  simp only [div_eq_zero_iff, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff', or_assoc, hu0, hw0, ha,
    false_and, or_false] at hq
  rcases hq with hp | hp | hp | hp
  · obtain rfl : j = i + 1 := by
      rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hp
      omega
    have hc' : c = -(u * (A : ℂ))⁻¹ := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [hp]
      field_simp
      ring
    rw [hsucc, hc', show (A : ℂ) ^ (2 * i + 3) = u * A by rw [hu, ← pow_succ]]
    field_simp
  · -- only the two top values pair with themselves
    rw [hu, hw, ← pow_add, ← pow_add, ← pow_zero (A : ℂ), pow_eq_pow_iff hA, Nat.zero_mod,
      ← Nat.dvd_iff_mod_eq_zero] at hp
    have := Nat.le_of_dvd (by omega) hp
    obtain ⟨rfl, hjm⟩ : i = j ∧ j + 1 = m := ⟨by omega, by omega⟩
    have huA : u = -(A : ℂ)⁻¹ := by
      rw [eq_neg_iff_add_eq_zero, hu]
      field_simp
      rw [show (A : ℂ) ^ (2 * i + 2) * (A : ℂ) = (A : ℂ) ^ (2 * m + 1) by
        rw [← pow_succ]; congr 1; omega, pow_half hA, neg_add_cancel, mul_zero]
    have hc' : c = 1 := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [show w = u from hw.trans hu.symm, huA]
      field_simp
      ring
    rw [hc', mul_one]
  · obtain rfl : i = j + 1 := by
      rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hp
      omega
    have hc' : c = -(w * (A : ℂ)) := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [hp]
      field_simp
      ring
    rw [hsucc, hc', show (A : ℂ) ^ (2 * j + 3) = w * A by rw [hw, ← pow_succ]]
    ring
  · rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hp
    omega

/-- For a prime `r` the twists of the colours below `m` are distinct, so the loop is a polynomial
in its twist. -/
theorem exists_aeval_oddTwistPolynomial (hp : (2 * m + 1).Prime) :
    ∃ P : ℂ[X], aeval (aeval x (oddTwistPolynomial A m)) P = x := by
  have hinj : Set.InjOn (fun j => twistValue A j) (range m : Finset ℕ) := by
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    have hval : ∀ k, twistValue A k = (A : ℂ) ^ ((2 * m + 1) * k + (k ^ 2 + 2 * k)) := fun k => by
      rw [twistValue, pow_add _ ((2 * m + 1) * k), pow_mul (A : ℂ) (2 * m + 1), pow_half hA]
    simp only [hval] at h
    rw [pow_eq_pow_iff hA] at h
    have h' := Nat.ModEq.of_mul_left 2 h
    have hsq : ((i : ZMod (2 * m + 1)) + 1) ^ 2 = ((j : ZMod (2 * m + 1)) + 1) ^ 2 := by
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
      push_cast at h2
      simp only [show (2 * (m : ZMod (2 * m + 1)) + 1) = 0 by
        exact_mod_cast ZMod.natCast_self (2 * m + 1), zero_mul, zero_add] at h2
      linear_combination h2
    have : Fact (2 * m + 1).Prime := ⟨hp⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h2 | h2
    · have := (ZMod.natCast_eq_natCast_iff' i j (2 * m + 1)).1 (add_right_cancel h2)
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    · have h3 : ((i + j + 2 : ℕ) : ZMod (2 * m + 1)) = 0 := by push_cast; linear_combination h2
      rw [ZMod.natCast_eq_zero_iff] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
  refine ⟨Lagrange.interpolate (range m) (fun j => twistValue A j) (loopEigen A), ?_⟩
  rw [← aeval_comp, ← sub_eq_zero]
  nth_rw 2 [← aeval_X (R := ℂ) x]
  rw [← map_sub]
  refine aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC fun j hj => ?_
  rw [eval_sub, eval_comp, eval_oddTwistPolynomial hA hj, eval_X,
    Lagrange.eval_interpolate_at_node _ hinj (mem_range.2 hj), sub_self]

end Canon.Skein

end
