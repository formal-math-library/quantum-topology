import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

/-!
# Taylor polynomials for a derivation

Let `S` be a commutative ring in which the positive integers are units, with a derivation `d` and an
element `t` that is not a zero divisor and has derivative `1`.  A multiple of `t` is determined by
its derivative, order by order.  So the Taylor polynomials of the elements of a second ring `A` with
a derivation, whose values at `t = 0` are given by a map of rings `A → S`, are again additive and
multiplicative, up to powers of `t`.

## Main results

* `ComplementaryLemmas.HorizontalFamily.pow_dvd_of_dvd`
* `ComplementaryLemmas.HorizontalFamily.taylor_add`, `ComplementaryLemmas.HorizontalFamily.taylor_mul`,
  `ComplementaryLemmas.HorizontalFamily.taylor_map`
-/

namespace ComplementaryLemmas.HorizontalFamily

/-- **Integration.**  Let `d` be a derivation of an algebra over `ℚ` and `t` a regular element with
derivative `1`.  A multiple of `t` whose derivative is a multiple of `t ^ n` is a multiple of
`t ^ (n + 1)`. -/
theorem pow_dvd_of_dvd {S : Type*} [CommRing S] (hS : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : S))
    {d : S →+ S} (hd : ∀ x y, d (x * y) = x * d y + y * d x) {t : S} (ht : t ∈ nonZeroDivisors S)
    (h₁ : d t = 1) {e : S} (he : t ∣ e) {n : ℕ} (h : t ^ n ∣ d e) : t ^ (n + 1) ∣ e := by
  have hpow (n : ℕ) : d (t ^ (n + 1)) = (n + 1 : ℕ) * t ^ n := by
    induction n with
    | zero => simp [h₁]
    | succ n ih =>
      rw [pow_succ, hd, ih, h₁]
      push_cast
      ring
  suffices ∀ j ≤ n, t ^ (j + 1) ∣ e from this n le_rfl
  intro j
  induction j with
  | zero => simpa using he
  | succ j ih =>
    intro hj
    obtain ⟨g, rfl⟩ := ih (by omega)
    have h₂ : t ^ (j + 1) ∣ (j + 1 : ℕ) * t ^ j * g := by
      have := (pow_dvd_pow t hj).trans h
      rw [hd, hpow] at this
      simpa [mul_comm] using (dvd_add_right (Dvd.intro _ rfl)).1 this
    obtain ⟨x, hx⟩ := h₂
    have h₃ : t ^ j * ((j + 1 : ℕ) * g - t * x) = 0 := by
      rw [mul_sub, sub_eq_zero, ← mul_assoc, mul_comm (t ^ j), hx, pow_succ, mul_assoc]
    have h₄ := (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem ht j)).1 h₃
    obtain ⟨u, hu⟩ := hS j
    have h₅ : g = t * (↑u⁻¹ * x) := by
      have : (u : S) * g = t * x := by rw [hu]; exact sub_eq_zero.1 h₄
      rw [mul_left_comm, ← this, Units.inv_mul_cancel_left]
    rw [h₅, pow_succ _ (j + 1)]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)

section Taylor

variable {A S : Type*} [CommRing A] [CommRing S] (hS : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : S))
  {d : S →+ S} (hd : ∀ x y, d (x * y) = x * d y + y * d x) {t : S} (ht : t ∈ nonZeroDivisors S)
  (h₁ : d t = 1) {D : A →+ A} (hD : ∀ a b, D (a * b) = a * D b + b * D a) {σ : A →+* S}
  {P : ℕ → A → S} (hP : ∀ n a, d (P (n + 1) a) = P n (D a))
  (hσ : ∀ n a, t ∣ P (n + 1) a - σ a)
include hS hd ht h₁ hP hσ

/-- Taylor polynomials of different order agree up to the smaller one. -/
theorem taylor_succ (n : ℕ) (a : A) : t ^ n ∣ P (n + 1) a - P n a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    refine pow_dvd_of_dvd hS hd ht h₁ ?_ (by rw [map_sub, hP, hP]; exact ih _)
    simpa using dvd_sub (hσ (n + 1) a) (hσ n a)

/-- Taylor polynomials of any two orders agree up to the smaller one. -/
theorem taylor_le {n m : ℕ} (h : n ≤ m) (a : A) : t ^ n ∣ P m a - P n a := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    simpa using dvd_add ((pow_dvd_pow t h).trans (taylor_succ hS hd ht h₁ hP hσ m a)) ih

/-- Taylor polynomials are additive. -/
theorem taylor_add (n : ℕ) (a b : A) : t ^ n ∣ P n (a + b) - (P n a + P n b) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    refine pow_dvd_of_dvd hS hd ht h₁ ?_ (by
      rw [map_sub, map_add, hP, hP, hP, map_add]; exact ih _ _)
    have h := dvd_sub (hσ n (a + b)) (dvd_add (hσ n a) (hσ n b))
    rw [map_add] at h
    convert h using 1
    ring

include hD in
/-- Taylor polynomials are multiplicative. -/
theorem taylor_mul (n : ℕ) (a b : A) : t ^ n ∣ P n (a * b) - P n a * P n b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hs := taylor_succ hS hd ht h₁ hP hσ n
    refine pow_dvd_of_dvd hS hd ht h₁ ?_ ?_
    · have h := dvd_sub (hσ n (a * b)) (dvd_add ((hσ n a).mul_right (P (n + 1) b))
        ((hσ n b).mul_left (σ a)))
      rw [map_mul] at h
      convert h using 1
      ring
    · rw [map_sub, hd, hP, hP, hP, hD]
      have h := dvd_add (dvd_add (taylor_add hS hd ht h₁ hP hσ n (a * D b) (b * D a))
        (dvd_add (ih a (D b)) (ih b (D a))))
        (dvd_add ((hs a).mul_right (-P n (D b))) ((hs b).mul_right (-P n (D a))))
      convert h using 1
      ring

/-- The Taylor polynomials of a function on the base are the function itself. -/
theorem taylor_map {R : Type*} [CommRing R] {D₀ : R → R} {j : R →+* A}
    (hj : ∀ r, D (j r) = j (D₀ r)) {ρ : R →+* S} (hρ : ∀ r, d (ρ r) = ρ (D₀ r))
    (h : ∀ r, t ∣ σ (j r) - ρ r) (n : ℕ) (r : R) : t ^ n ∣ P n (j r) - ρ r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    refine pow_dvd_of_dvd hS hd ht h₁ ?_ (by rw [map_sub, hP, hj, hρ]; exact ih _)
    simpa using dvd_add (hσ n (j r)) (h r)

end Taylor

end ComplementaryLemmas.HorizontalFamily
