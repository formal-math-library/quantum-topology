import Canon.Cluster.CoordinateSeed
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Langlands dual seeds

The Langlands dual of a seed in coordinate form, in the sense of Fock and Goncharov: the vertices
and the frozen subset are kept, the exchange function is replaced by its negative transpose, and
each multiplier `d i` by `D / d i`, where `D` is the least common multiple of the multipliers.

## Main definitions

* `Cluster.CoordinateSeed.langlandsDual`: the Langlands dual seed.
-/

namespace Cluster

namespace CoordinateSeed

variable {I : Type*} [Finite I]

/-- The least common multiple of the numerators of the multipliers of a seed. -/
noncomputable def multiplierLcm (s : CoordinateSeed I) : ℕ :=
  (Set.finite_range fun i => (s.d i).num.natAbs).toFinset.lcm id

/-- The least common multiple of the numerators of the multipliers is positive. -/
theorem multiplierLcm_pos (s : CoordinateSeed I) : 0 < s.multiplierLcm := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨n, hn, h0⟩ := Finset.lcm_eq_zero_iff.1 h
  obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 hn
  exact (Rat.num_pos.2 (s.d_pos i)).ne' (Int.natAbs_eq_zero.1 h0)

/-- The **Langlands dual seed** `i^∨ = (I, I₀, ε^∨, d^∨)` of a seed `i = (I, I₀, ε, d)` in
coordinate form: the same vertices and the same frozen subset, the exchange function
`ε^∨ i j = -ε j i`, and the multipliers `d^∨ i = D / d i`, where `D` is the least common multiple
of the multipliers `d i`.

See more: fock-goncharov-cluster-ensembles p.10
See more: fock-goncharov-cluster-ensembles p.10
Convention: the source's multipliers are positive integers; for the positive rational multipliers of `Cluster.CoordinateSeed`, `D` is the least common multiple of their numerators, which for integer multipliers is their least common multiple. -/
noncomputable def langlandsDual (s : CoordinateSeed I) : CoordinateSeed I where
  frozen := s.frozen
  ε i j := -s.ε j i
  d i := s.multiplierLcm / s.d i
  integral i j hij := by
    obtain ⟨n, hn⟩ := s.integral j i fun h => hij h.symm
    exact ⟨-n, by rw [hn, Int.cast_neg]⟩
  d_pos i := div_pos (Nat.cast_pos.2 s.multiplierLcm_pos) (s.d_pos i)
  skew i j := by
    have hi := (s.d_pos i).ne'
    have hj := (s.d_pos j).ne'
    have hD : (s.multiplierLcm : ℚ) ≠ 0 := (Nat.cast_pos.2 s.multiplierLcm_pos).ne'
    have h := s.skew i j
    field_simp at h ⊢
    linear_combination -h

end CoordinateSeed

end Cluster
