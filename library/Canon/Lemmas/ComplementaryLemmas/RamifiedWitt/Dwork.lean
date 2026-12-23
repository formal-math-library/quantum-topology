import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Dwork's criterion for ramified Witt vectors

Let `π` be an element of a commutative ring `A` that is not a zero divisor, and let `q` be a power
of a prime number divisible by `π`, such that `a ^ q` is `a` modulo `π` for every `a` in `A`. Over a
ring of polynomials over `A` every sequence `x` such that `x (n + 1)` is `φ (x n)` modulo
`π ^ (n + 1)`, for `φ` the `q`-th power on the variables, is the sequence of the ghost components
`∑ i ≤ n, π ^ i * c i ^ q ^ (n - i)` of exactly one sequence `c`.
-/

namespace ComplementaryLemmas.RamifiedWitt

/-- The conditions on `π` and `q` under which the ramified Witt vectors exist. -/
structure IsBase {A : Type*} [CommRing A] (π : A) (q : ℕ) : Prop where
  /-- `π` is not a zero divisor. -/
  eq_zero_of_mul (a : A) : π * a = 0 → a = 0
  /-- `q` is a power of a prime number divisible by `π`. -/
  exists_prime : ∃ p f : ℕ, p.Prime ∧ q = p ^ (f + 1) ∧ π ∣ (p : A)
  /-- The `q`-th power is the identity modulo `π`. -/
  dvd_pow_sub (a : A) : π ∣ a ^ q - a

section Powers

variable {B : Type*} [CommRing B] {ϖ : B} {q : ℕ}

/-- If `ϖ` divides `q`, the `q`-th power improves congruences modulo powers of `ϖ`. -/
theorem pow_succ_dvd_sub_pow (hq : ϖ ∣ (q : B)) {a b : B} {k : ℕ} (hk : 1 ≤ k)
    (h : ϖ ^ k ∣ a - b) : ϖ ^ (k + 1) ∣ a ^ q - b ^ q := by
  have h1 : ϖ ∣ a - b := (dvd_pow_self _ (by omega)).trans h
  rw [← geom_sum₂_mul, pow_succ']
  refine mul_dvd_mul ?_ h
  let f : B →+* B ⧸ Ideal.span {ϖ} := Ideal.Quotient.mk _
  have hf (r : B) : ϖ ∣ r ↔ f r = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [hf, map_sub, sub_eq_zero] at h1
  rw [hf, RingHom.map_geom_sum₂, h1, geom_sum₂_self, ← map_natCast f, (hf _).1 hq, zero_mul]

/-- If `ϖ` divides `q` and `a` is `b` modulo `ϖ`, then `a ^ q ^ k` is `b ^ q ^ k` modulo
`ϖ ^ (k + 1)`. -/
theorem pow_succ_dvd_sub_pow_pow (hq : ϖ ∣ (q : B)) {a b : B} (h : ϖ ∣ a - b) (k : ℕ) :
    ϖ ^ (k + 1) ∣ a ^ q ^ k - b ^ q ^ k := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ q, pow_mul, pow_mul]
    exact pow_succ_dvd_sub_pow hq (by omega) ih

/-- The ghost components of a sequence. -/
def ghost (ϖ : B) (q : ℕ) (c : ℕ → B) (n : ℕ) : B :=
  ∑ i ∈ Finset.range (n + 1), ϖ ^ i * c i ^ q ^ (n - i)

theorem ghost_eq_add (c : ℕ → B) (n : ℕ) :
    ghost ϖ q c n = ∑ i ∈ Finset.range n, ϖ ^ i * c i ^ q ^ (n - i) + ϖ ^ n * c n := by
  rw [ghost, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one]

/-- The ghost components of `(b, 0, 0, …)` are the powers of `b`. -/
theorem ghost_ite (hq : q ≠ 0) (b : B) (n : ℕ) :
    ghost ϖ q (fun k => if k = 0 then b else 0) n = b ^ q ^ n := by
  rw [ghost, Finset.sum_range_succ']
  simp [zero_pow (pow_ne_zero _ hq)]

/-- The sequence with the coordinates `b ^ q ^ i * c i` has the ghost components of `c` times the
powers of `b`. -/
theorem ghost_pow_mul (b : B) (c : ℕ → B) (n : ℕ) :
    ghost ϖ q (fun i => b ^ q ^ i * c i) n = b ^ q ^ n * ghost ϖ q c n := by
  rw [ghost, ghost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hi', mul_left_comm]

/-- If the `q`-th power is additive, so are the ghost components. -/
theorem ghost_add (h : ∀ a b : B, (a + b) ^ q = a ^ q + b ^ q) (c d : ℕ → B) (n : ℕ) :
    ghost ϖ q (c + d) n = ghost ϖ q c n + ghost ϖ q d n := by
  have h1 (k : ℕ) (a b : B) : (a + b) ^ q ^ k = a ^ q ^ k + b ^ q ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, h, ← pow_mul, ← pow_mul]
  simp only [ghost, Pi.add_apply, h1, mul_add, Finset.sum_add_distrib]

/-- If `ϖ` is not a zero divisor, a sequence is determined by its ghost components. -/
theorem ghost_injective (hϖ : ∀ b : B, ϖ * b = 0 → b = 0) : Function.Injective (ghost ϖ q) := by
  have h1 (n : ℕ) : ∀ b : B, ϖ ^ n * b = 0 → b = 0 := by
    induction n with
    | zero => simp
    | succ n ih => exact fun b hb => ih b (hϖ _ (by rw [← mul_assoc, ← pow_succ', hb]))
  intro c d h
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h2 := congrFun h n
    rw [ghost_eq_add, ghost_eq_add,
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]] at h2
    exact sub_eq_zero.1 (h1 n _ (by rw [mul_sub, sub_eq_zero, add_left_cancel h2]))

/-- If the ghost components of `d` are those of `c` shifted by one, then `d n` is `c n ^ q` modulo
`ϖ`. -/
theorem dvd_sub_pow_of_ghost (hϖ : ∀ b : B, ϖ * b = 0 → b = 0) (hq : ϖ ∣ (q : B)) {c d : ℕ → B}
    (h : ∀ n, ghost ϖ q d n = ghost ϖ q c (n + 1)) (n : ℕ) : ϖ ∣ d n - c n ^ q := by
  have h1 (n : ℕ) : ∀ b : B, ϖ ^ (n + 1) ∣ ϖ ^ n * b → ϖ ∣ b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro b ⟨r, hr⟩
      refine ih b ⟨r, sub_eq_zero.1 (hϖ _ ?_)⟩
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ', hr, sub_self]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h2 := h n
    rw [ghost_eq_add, ghost_eq_add, Finset.sum_range_succ] at h2
    refine h1 n _ ?_
    have h3 : ϖ ^ n * (d n - c n ^ q) = ϖ ^ (n + 1) * c (n + 1) -
        ∑ i ∈ Finset.range n, ϖ ^ i * (d i ^ q ^ (n - i) - (c i ^ q) ^ q ^ (n - i)) := by
      have h4 : ∑ i ∈ Finset.range n, ϖ ^ i * (c i ^ q) ^ q ^ (n - i) =
          ∑ i ∈ Finset.range n, ϖ ^ i * c i ^ q ^ (n + 1 - i) :=
        Finset.sum_congr rfl fun i hi => by
          rw [← pow_mul, ← pow_succ', Nat.succ_sub (Finset.mem_range.1 hi).le]
      simp only [mul_sub, Finset.sum_sub_distrib, h4]
      rw [show n + 1 - n = 1 by omega, pow_one] at h2
      linear_combination h2
    rw [h3]
    refine dvd_sub (dvd_mul_right _ _) (Finset.dvd_sum fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    rw [show n + 1 = i + (n - i + 1) by omega, pow_add]
    exact mul_dvd_mul_left _ (pow_succ_dvd_sub_pow_pow hq (ih i hi') _)

/-- The sequence whose ghost components are given, as far as they allow one. -/
noncomputable def ofGhost (ϖ : B) (q : ℕ) (x : ℕ → B) (n : ℕ) : B :=
  Classical.epsilon fun y =>
    ∑ i : Fin n, ϖ ^ (i : ℕ) * ofGhost ϖ q x i ^ q ^ (n - i) + ϖ ^ n * y = x n
termination_by n
decreasing_by exact i.2

theorem ghost_ofGhost_of_exists {x : ℕ → B} {n : ℕ} (h : ∃ y,
    ∑ i ∈ Finset.range n, ϖ ^ i * ofGhost ϖ q x i ^ q ^ (n - i) + ϖ ^ n * y = x n) :
    ghost ϖ q (ofGhost ϖ q x) n = x n := by
  rw [ghost_eq_add, ← Fin.sum_univ_eq_sum_range fun i => ϖ ^ i * ofGhost ϖ q x i ^ q ^ (n - i)]
  rw [← Fin.sum_univ_eq_sum_range fun i => ϖ ^ i * ofGhost ϖ q x i ^ q ^ (n - i)] at h
  have h1 := Classical.epsilon_spec h
  rw [ofGhost]
  exact h1

/-- The ghost components of `c` satisfy the congruences of Dwork's criterion up to the last
coordinate. -/
theorem pow_succ_dvd_sum_sub (hq : ϖ ∣ (q : B)) {φ : B →+* B} (hφ : φ ϖ = ϖ)
    (h : ∀ b, ϖ ∣ φ b - b ^ q) (c : ℕ → B) (n : ℕ) :
    ϖ ^ (n + 1) ∣ φ (ghost ϖ q c n) -
      ∑ i ∈ Finset.range (n + 1), ϖ ^ i * c i ^ q ^ (n + 1 - i) := by
  rw [ghost, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_pow, map_pow, hφ, ← mul_sub, Nat.succ_sub hi', pow_succ' q, pow_mul,
    show n + 1 = i + (n - i + 1) by omega, pow_add]
  exact mul_dvd_mul_left _ (pow_succ_dvd_sub_pow_pow hq (h _) _)

/-- Dwork's criterion. -/
theorem ghost_ofGhost (hq : ϖ ∣ (q : B)) {φ : B →+* B} (hφ : φ ϖ = ϖ) (h : ∀ b, ϖ ∣ φ b - b ^ q)
    {x : ℕ → B} (hx : ∀ n, ϖ ^ (n + 1) ∣ x (n + 1) - φ (x n)) (n : ℕ) :
    ghost ϖ q (ofGhost ϖ q x) n = x n := by
  induction n with
  | zero => exact ghost_ofGhost_of_exists ⟨x 0, by simp⟩
  | succ n ih =>
    have h1 := dvd_add (hx n) (pow_succ_dvd_sum_sub hq hφ h (ofGhost ϖ q x) n)
    rw [ih, sub_add_sub_cancel] at h1
    obtain ⟨y, hy⟩ := h1
    exact ghost_ofGhost_of_exists ⟨y, by rw [← hy, add_sub_cancel]⟩

end Powers

section Polynomials

open MvPolynomial

variable {A : Type*} [CommRing A] {π : A} {q : ℕ}

theorem IsBase.dvd_natCast (h : IsBase π q) : π ∣ (q : A) := by
  obtain ⟨p, f, -, rfl, hp⟩ := h.exists_prime
  rw [pow_succ', Nat.cast_mul]
  exact Dvd.dvd.mul_right hp _

theorem IsBase.ne_zero (h : IsBase π q) : q ≠ 0 := by
  obtain ⟨p, f, hp, rfl, -⟩ := h.exists_prime
  exact pow_ne_zero _ hp.ne_zero

/-- In every algebra the `q`-th power is additive modulo `π`. -/
theorem IsBase.dvd_add_pow_sub (h : IsBase π q) {B : Type*} [CommRing B] [Algebra A B] (a b : B) :
    algebraMap A B π ∣ (a + b) ^ q - (a ^ q + b ^ q) := by
  obtain ⟨p, f, hp, rfl, h1⟩ := h.exists_prime
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp a b (f + 1)
  rw [hr, add_sub_cancel_left, mul_assoc, mul_assoc]
  have h2 := map_dvd (algebraMap A B) h1
  rw [map_natCast] at h2
  exact Dvd.dvd.mul_right h2 _

variable {σ : Type*}

theorem IsBase.eq_zero_of_C_mul (h : IsBase π q) (b : MvPolynomial σ A) (hb : C π * b = 0) :
    b = 0 := by
  ext m
  have h1 := congrArg (coeff m) hb
  rw [coeff_C_mul, coeff_zero] at h1
  rw [coeff_zero, h.eq_zero_of_mul _ h1]

/-- The map raising the variables to the `q`-th power lifts the `q`-th power modulo `π`. -/
theorem IsBase.dvd_expand_sub_pow (h : IsBase π q) (b : MvPolynomial σ A) :
    C π ∣ expand q b - b ^ q := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [expand_C, ← C_pow, ← C_sub]
    exact map_dvd C ((dvd_neg.2 (h.dvd_pow_sub a)).trans (by rw [neg_sub]))
  | add a b ha hb =>
    have h1 := dvd_sub (dvd_add ha hb) (h.dvd_add_pow_sub a b)
    rwa [show expand q a - a ^ q + (expand q b - b ^ q) - ((a + b) ^ q - (a ^ q + b ^ q)) =
      expand q (a + b) - (a + b) ^ q by rw [map_add]; ring] at h1
  | mul_X a i ha =>
    rw [map_mul, expand_X, mul_pow, ← sub_mul]
    exact Dvd.dvd.mul_right ha _

variable (σ) in
/-- The sequences of polynomials that satisfy the congruences of Dwork's criterion. -/
def congruent (π : A) (q : ℕ) : Subalgebra A (ℕ → MvPolynomial σ A) where
  carrier := {x | ∀ n, (C π : MvPolynomial σ A) ^ (n + 1) ∣ x (n + 1) - expand q (x n)}
  mul_mem' {x y} hx hy n := by
    have h1 := dvd_add ((hx n).mul_right (y (n + 1))) ((hy n).mul_left (expand q (x n)))
    rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
  add_mem' {x y} hx hy n := by
    have h1 := dvd_add (hx n) (hy n)
    rwa [sub_add_sub_comm, ← map_add] at h1
  algebraMap_mem' a n := by
    simp [Pi.algebraMap_apply, algebraMap_eq]

theorem IsBase.C_dvd_natCast (h : IsBase π q) :
    (C π : MvPolynomial σ A) ∣ (q : MvPolynomial σ A) := by
  simpa using map_dvd (C (σ := σ)) h.dvd_natCast

theorem IsBase.ghost_mem (h : IsBase π q) (c : ℕ → MvPolynomial σ A) :
    ghost (C π) q c ∈ congruent σ π q := by
  intro n
  have h1 := pow_succ_dvd_sum_sub h.C_dvd_natCast
    (φ := (expand q : MvPolynomial σ A →ₐ[A] MvPolynomial σ A).toRingHom) (expand_C q π)
    h.dvd_expand_sub_pow c n
  have h2 := dvd_sub (dvd_mul_right (C π ^ (n + 1)) (c (n + 1))) h1
  rw [ghost_eq_add]
  rwa [sub_sub_eq_add_sub, add_comm (C π ^ (n + 1) * c (n + 1))] at h2

/-- Dwork's criterion for polynomials. -/
theorem IsBase.ghost_ofGhost (h : IsBase π q) {x : ℕ → MvPolynomial σ A}
    (hx : x ∈ congruent σ π q) : ghost (C π) q (ofGhost (C π) q x) = x :=
  funext fun n => RamifiedWitt.ghost_ofGhost h.C_dvd_natCast
    (φ := (expand q : MvPolynomial σ A →ₐ[A] MvPolynomial σ A).toRingHom) (expand_C q π)
    h.dvd_expand_sub_pow hx n

end Polynomials

end ComplementaryLemmas.RamifiedWitt
