import Canon.Cluster.CoordinateSeed
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutations of seeds in coordinate form

A seed in coordinate form is mutated in the direction of a vertex that is not frozen: the
vertices, the frozen subset and the multipliers are kept and the exchange function changes by the
rule of Fock and Goncharov.

## Main definitions

* `Cluster.CoordinateSeed.mutate`: the mutation of a seed in the direction of a vertex that is
  not frozen.
-/

namespace Cluster

namespace CoordinateSeed

variable {I : Type*} [Finite I]

/-- The exchange function of the mutation in the direction `k`: the entries in the row and in the
column of `k` change sign, and `|ε i k| * ε k j` is added to the entry at `(i, j)` when
`ε i k * ε k j` is positive. -/
def mutateExchange [DecidableEq I] (ε : I → I → ℚ) (k : I) (i j : I) : ℚ :=
  if i = k ∨ j = k then -ε i j
  else if 0 < ε i k * ε k j then ε i j + |ε i k| * ε k j
  else ε i j

/-- In a seed, `ε i k * ε k j` and `ε j k * ε k i` are positive together. -/
theorem mul_pos_iff_mul_pos (s : CoordinateSeed I) (i j k : I) :
    0 < s.ε i k * s.ε k j ↔ 0 < s.ε j k * s.ε k i := by
  have hi := s.d_pos i
  have hj := s.d_pos j
  have hk := s.d_pos k
  have h1 : s.ε i k = -(s.ε k i / s.d i) * s.d k := by
    rw [← s.skew i k]
    field_simp
  have h2 : s.ε k j = -(s.ε j k / s.d k) * s.d j := by
    rw [← s.skew k j]
    field_simp
  have h3 : s.ε i k * s.ε k j = s.ε j k * s.ε k i * (s.d j / s.d i) := by
    rw [h1, h2]
    field_simp
  rw [h3]
  exact mul_pos_iff_of_pos_right (div_pos hj hi)

/-- The mutated exchange function is an integer at every pair of vertices that are not both
frozen, when `k` is not frozen. -/
theorem mutateExchange_integral [DecidableEq I] (s : CoordinateSeed I) {k : I}
    (hk : k ∉ s.frozen) (i j : I) (hij : ¬ (i ∈ s.frozen ∧ j ∈ s.frozen)) :
    ∃ n : ℤ, mutateExchange s.ε k i j = n := by
  obtain ⟨n, hn⟩ := s.integral i j hij
  obtain ⟨a, ha⟩ := s.integral i k fun h => hk h.2
  obtain ⟨b, hb⟩ := s.integral k j fun h => hk h.1
  unfold mutateExchange
  split_ifs
  · exact ⟨-n, by rw [hn, Int.cast_neg]⟩
  · exact ⟨n + |a| * b, by rw [hn, ha, hb, Int.cast_add, Int.cast_mul, Int.cast_abs]⟩
  · exact ⟨n, hn⟩

/-- The mutated exchange function divided by the multipliers is skew-symmetric. -/
theorem mutateExchange_skew [DecidableEq I] (s : CoordinateSeed I) (k i j : I) :
    mutateExchange s.ε k i j / s.d j = -(mutateExchange s.ε k j i / s.d i) := by
  have hj := s.d_pos j
  have hk := s.d_pos k
  have hpos := s.mul_pos_iff_mul_pos i j k
  have h1 := s.skew i j
  unfold mutateExchange
  by_cases hc : i = k ∨ j = k
  · rw [if_pos hc, if_pos (Or.symm hc), neg_div, neg_div, h1]
  · rw [if_neg hc, if_neg fun h => hc (Or.symm h)]
    by_cases hp : 0 < s.ε i k * s.ε k j
    · rw [if_pos hp, if_pos (hpos.1 hp), add_div, add_div, h1, neg_add]
      congr 1
      have h2 : s.ε k j / s.d j = -(s.ε j k / s.d k) := s.skew k j
      have h3 : s.ε k i / s.d i = -(s.ε i k / s.d k) := s.skew k i
      have h4 : s.ε i k * s.ε j k < 0 := by
        have h5 : s.ε k j = -(s.ε j k / s.d k) * s.d j := by
          rw [← h2]
          field_simp
        rw [h5] at hp
        have h6 : s.ε i k * (-(s.ε j k / s.d k) * s.d j) =
            -(s.ε i k * s.ε j k) * (s.d j / s.d k) := by
          field_simp
        rw [h6] at hp
        have h7 := (mul_pos_iff_of_pos_right (div_pos hj hk)).1 hp
        linarith
      have h8 : |s.ε i k| * s.ε j k = -(|s.ε j k| * s.ε i k) := by
        rcases lt_trichotomy (s.ε i k) 0 with ha | ha | ha
        · have hb : 0 < s.ε j k := pos_of_mul_neg_right h4 ha.le
          rw [abs_of_neg ha, abs_of_pos hb]
          ring
        · rw [ha, zero_mul] at h4
          exact absurd h4 (lt_irrefl 0)
        · have hb : s.ε j k < 0 := neg_of_mul_neg_right h4 ha.le
          rw [abs_of_pos ha, abs_of_neg hb]
          ring
      rw [mul_div_assoc, h2, mul_div_assoc, h3, mul_neg, mul_neg, neg_neg, ← mul_div_assoc,
        ← mul_div_assoc, h8, neg_div, neg_neg]
    · rw [if_neg hp, if_neg fun h => hp (hpos.2 h), h1]

/-- The mutation `μ_k` of a seed in coordinate form in the direction of a vertex `k` that is not
frozen: the vertices, the frozen subset and the multipliers are kept, and the new exchange
function `ε'` is given by `ε' i j = -ε i j` when `k` is `i` or `j`, and otherwise by
`ε' i j = ε i j + |ε i k| * ε k j` when `ε i k * ε k j > 0` and by `ε' i j = ε i j` when
`ε i k * ε k j ≤ 0`.

See more: fock-goncharov-cluster-ensembles p.8
See more: fock-goncharov-moduli-local-systems p.153 -/
def mutate [DecidableEq I] (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen) :
    CoordinateSeed I where
  frozen := s.frozen
  ε := mutateExchange s.ε k
  d := s.d
  integral := mutateExchange_integral s hk
  d_pos := s.d_pos
  skew := mutateExchange_skew s k

end CoordinateSeed

end Cluster
