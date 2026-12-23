/-
The logarithm of an element of an algebra that is congruent to one modulo nilpotent elements.
-/
import Canon.Lemmas.Algebra.LocallyNilpotentLog
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The logarithm of a unipotent element

In an algebra over a field of characteristic zero the series
`log a = ∑ (-1) ^ m / (m + 1) * (a - 1) ^ (m + 1)` is finite when `a - 1` is nilpotent. It carries
products to sums and commutes with homomorphisms of algebras.

## Main definitions

* `ComplementaryLemmas.LogCrystal.log`: the logarithm.

## Main results

* `ComplementaryLemmas.LogCrystal.log_mul`: the logarithm of a product.
* `ComplementaryLemmas.LogCrystal.map_log`: homomorphisms commute with the logarithm.
* `ComplementaryLemmas.LogCrystal.log_of_sq_eq_zero`: the logarithm of an element of first order.
-/

noncomputable section

namespace ComplementaryLemmas.LogCrystal

variable (k : Type*) [Field k] {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The logarithm `∑ (-1) ^ m / (m + 1) * (a - 1) ^ (m + 1)` of an element `a` with `a - 1`
nilpotent. -/
def log (a : R) : R := Module.End.logOneAdd (LinearMap.mulLeft k (a - 1)) 1

variable {k}

/-- The powers of a multiplication at one. -/
theorem mulLeft_pow_one (a : R) (n : ℕ) : (LinearMap.mulLeft k a ^ n) 1 = a ^ n := by
  rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one]

/-- The logarithm as a finite sum. -/
theorem log_eq_sum {a : R} {n : ℕ} (h : (a - 1) ^ n = 0) :
    log k a = ∑ m ∈ Finset.range n, ((-1 : k) ^ m / (m + 1)) • (a - 1) ^ (m + 1) := by
  rw [log, Module.End.logOneAdd_eq_sum (n := n) (by rw [mulLeft_pow_one, h])]
  simp only [mulLeft_pow_one]

/-- The logarithm of one. -/
theorem log_one : log k (1 : R) = 0 := by
  rw [log_eq_sum (n := 1) (by rw [sub_self, pow_one])]
  simp

/-- The logarithm of an element congruent to one to first order. -/
theorem log_of_sq_eq_zero {a : R} (h : (a - 1) ^ 2 = 0) : log k a = a - 1 := by
  rw [log_eq_sum h, Finset.sum_range_succ, Finset.sum_range_one]
  simp [h]

/-- Homomorphisms of algebras commute with the logarithm. -/
theorem map_log (f : R →ₐ[k] S) {a : R} (h : IsNilpotent (a - 1)) :
    f (log k a) = log k (f a) := by
  obtain ⟨n, hn⟩ := h
  rw [log_eq_sum hn, log_eq_sum (n := n) (by rw [← map_one f, ← map_sub, ← map_pow, hn, map_zero])]
  simp only [map_sum, map_smul, map_pow, map_sub, map_one]

/-- **The logarithm of a product** is the sum of the logarithms. -/
theorem log_mul [CharZero k] {a b : R} (ha : IsNilpotent (a - 1)) (hb : IsNilpotent (b - 1)) :
    log k (a * b) = log k a + log k b := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  obtain ⟨l, hl⟩ : IsNilpotent (a * b - 1) := by
    have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [this]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_left ⟨n, hn⟩)
      ⟨m, hm⟩
  have key := Module.End.logOneAdd_bilin (k := k) (C := LinearMap.mulLeft k (a * b - 1))
    (D := LinearMap.mulLeft k (a - 1)) (E := LinearMap.mulLeft k (b - 1)) (z := (1 : R))
    (x := (1 : R)) (y := (1 : R)) (l := l) (m := m) (n := n) (by rw [mulLeft_pow_one, hl])
    (by rw [mulLeft_pow_one, hm]) (by rw [mulLeft_pow_one, hn]) LinearMap.id (LinearMap.mul k R)
    fun t => by
      have e (c : R) : (1 : Module.End k R) + LinearMap.mulLeft k (c - 1) =
          LinearMap.mulLeft k c := by
        ext
        simp [sub_mul]
      simp only [e, mulLeft_pow_one, LinearMap.id_apply, LinearMap.mul_apply', mul_pow]
  simpa [log] using key

end ComplementaryLemmas.LogCrystal
