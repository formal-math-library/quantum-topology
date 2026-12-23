import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.PNat.Basic

/-!
# Compatible systems in divisible groups

An element of finite order of a divisible commutative group belongs to a system `(y_j)` with
`y_1 = 1` and `y_{ij}^j = y_i`.

## Main results

* `ComplementaryLemmas.WeilPairing.exists_compatible_system`.
-/

namespace ComplementaryLemmas.WeilPairing

/-- In a divisible group an element killed by `m` belongs to a compatible system. -/
theorem exists_compatible_system {G : Type*} [CommGroup G]
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ a : G, ∃ b, b ^ n = a) {m : ℕ+} {d : G} (hd : d ^ (m : ℕ) = 1) :
    ∃ y : ℕ+ → G, y 1 = 1 ∧ (∀ i j : ℕ+, y (i * j) ^ (j : ℕ) = y i) ∧ y m = d := by
  choose r hr using fun n : ℕ => hdiv (n + 1) n.succ_ne_zero
  let e : ℕ → G := fun k => Nat.rec d (fun k a => r k a) k
  have he (k : ℕ) : e (k + 1) ^ (k + 1) = e k := hr k (e k)
  have he' (k l : ℕ) (h : k ≤ l) : e l ^ (l.factorial / k.factorial) = e k := by
    induction l, h using Nat.le_induction with
    | base => rw [Nat.div_self k.factorial_pos, pow_one]
    | succ l hl ih =>
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hl), pow_mul, he, ih]
  have key (j k : ℕ) (hjk : j ∣ m * k.factorial) (l : ℕ) (h : k ≤ l) :
      e l ^ (m * l.factorial / j) = e k ^ (m * k.factorial / j) := by
    rw [← he' k l h, ← pow_mul]
    congr 1
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
    obtain ⟨t, ht⟩ := hjk
    have hj : 0 < j := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at ht
      exact (Nat.mul_pos m.pos k.factorial_pos).ne' ht
    rw [hc, Nat.mul_div_cancel_left _ k.factorial_pos, ht, Nat.mul_div_cancel_left _ hj,
      ← mul_assoc, ht, mul_assoc, Nat.mul_div_cancel_left _ hj, mul_comm]
  have hdvd (j : ℕ+) : (j : ℕ) ∣ m * (j : ℕ).factorial :=
    (Nat.dvd_factorial j.pos le_rfl).mul_left _
  refine ⟨fun j => e j ^ (m * (j : ℕ).factorial / j), ?_, fun i j => ?_, ?_⟩
  · refine (key _ 0 (by simp) _ (Nat.zero_le _)).trans ?_
    simpa [e] using hd
  · refine Eq.trans ?_ (key i i (hdvd i) (i * j : ℕ+) (Nat.le_mul_of_pos_right _ j.pos))
    rw [← pow_mul]
    congr 1
    obtain ⟨t, ht⟩ := hdvd (i * j)
    rw [ht, Nat.mul_div_cancel_left _ (i * j).pos, PNat.mul_coe, mul_assoc,
      Nat.mul_div_cancel_left _ i.pos, mul_comm]
  · refine (key _ 0 (by simp) _ (Nat.zero_le _)).trans ?_
    simp [e]

end ComplementaryLemmas.WeilPairing
