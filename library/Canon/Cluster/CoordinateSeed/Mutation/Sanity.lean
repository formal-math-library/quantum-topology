import Canon.Cluster.CoordinateSeed.Mutation
import Canon.Cluster.ExchangeMatrix
import Canon.Skein.Cluster.Ensemble.Seed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for mutations of seeds in coordinate form

A mutation keeps the frozen subset and the multipliers, changes the sign of the row and of the
column of its direction, is given off them by the symmetric formula of Fomin and Zelevinsky, and
is an involution. Its values are computed on seeds of types `A₃` and `B₃`, on an acyclic
triangle at its source, and on a seed with a half-integer entry at a pair of frozen vertices. On
integer exchange matrices it agrees with the matrix mutation and with the mutation of feeds.
-/

namespace Cluster.CoordinateSeed

/-- The seed of type `A₃` with the linear orientation `0 → 1 → 2`. -/
def linearA3 : CoordinateSeed (Fin 3) where
  frozen := ∅
  ε i j := (!![0, 1, 0; -1, 0, 1; 0, -1, 0] i j : ℤ)
  d _ := 1
  integral i j _ := ⟨_, rfl⟩
  d_pos _ := one_pos
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- A seed of type `B₃`: the multipliers are `2, 1, 1` and the exchange function is not
skew-symmetric. -/
def linearB3 : CoordinateSeed (Fin 3) where
  frozen := ∅
  ε i j := (!![0, 1, 0; -2, 0, 1; 0, -1, 0] i j : ℤ)
  d := ![2, 1, 1]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by
    fin_cases i <;> simp
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- A seed with two frozen vertices `1` and `2` and the half-integer entry `1 / 2` at them. -/
def halfFrozenPair : CoordinateSeed (Fin 3) where
  frozen := {1, 2}
  ε := !![0, -1, 1; 1, 0, 1 / 2; -1, -1 / 2, 0]
  d _ := 1
  integral i j hij := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact absurd ⟨by simp, by simp⟩ hij
    · exact ⟨-1, by simp⟩
    · exact absurd ⟨by simp, by simp⟩ hij
    · exact ⟨0, by simp⟩
  d_pos _ := one_pos
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The acyclic triangle `0 → 1`, `0 → 2`, `1 → 2`, whose vertex `0` is a source. -/
def acyclicTriangle : CoordinateSeed (Fin 3) where
  frozen := ∅
  ε i j := (!![0, 1, 1; -1, 0, 1; -1, -1, 0] i j : ℤ)
  d _ := 1
  integral i j _ := ⟨_, rfl⟩
  d_pos _ := one_pos
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

section Mutation

variable {I : Type*} [Finite I] [DecidableEq I]

/-- A mutation keeps the frozen subset. -/
theorem mutate_frozen (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen) :
    (s.mutate k hk).frozen = s.frozen :=
  rfl

/-- A mutation keeps the multipliers. -/
theorem mutate_d (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen) : (s.mutate k hk).d = s.d :=
  rfl

/-- A mutation changes the sign of the column of its direction. -/
theorem mutate_ε_left (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen) (i : I) :
    (s.mutate k hk).ε i k = -s.ε i k := by
  simp [mutate, mutateExchange]

/-- A mutation changes the sign of the row of its direction. -/
theorem mutate_ε_right (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen) (j : I) :
    (s.mutate k hk).ε k j = -s.ε k j := by
  simp [mutate, mutateExchange]

/-- Half the bracket of Fomin and Zelevinsky is `|a| * b` when `a * b` is positive and `0`
otherwise. -/
theorem bracket_half (a b : ℚ) :
    (|a| * b + a * |b|) / 2 = if 0 < a * b then |a| * b else 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [if_pos (mul_pos_of_neg_of_neg ha hb), abs_of_neg ha, abs_of_neg hb]
    ring
  · simp [hb]
  · rw [if_neg (mul_neg_of_neg_of_pos ha hb).not_gt, abs_of_neg ha, abs_of_pos hb]
    ring
  · simp [ha]
  · simp [ha]
  · simp [ha]
  · rw [if_neg (mul_neg_of_pos_of_neg ha hb).not_gt, abs_of_pos ha, abs_of_neg hb]
    ring
  · simp [hb]
  · rw [if_pos (mul_pos ha hb), abs_of_pos ha, abs_of_pos hb]
    ring

/-- Off the row and the column of its direction, a mutation is given by the symmetric formula
of Fomin and Zelevinsky. -/
theorem mutate_ε_of_ne (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen) {i j : I}
    (hi : i ≠ k) (hj : j ≠ k) :
    (s.mutate k hk).ε i j = s.ε i j + (|s.ε i k| * s.ε k j + s.ε i k * |s.ε k j|) / 2 := by
  rw [bracket_half]
  simp only [mutate, mutateExchange, hi, hj, or_self, if_false]
  split_ifs
  · rfl
  · rw [add_zero]

/-- Mutation in a fixed direction is an involution. -/
theorem mutate_mutate (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen)
    (hk' : k ∉ (s.mutate k hk).frozen) : (s.mutate k hk).mutate k hk' = s := by
  refine CoordinateSeed.ext rfl ?_ rfl
  funext i j
  by_cases hi : i = k
  · rw [hi, mutate_ε_right, mutate_ε_right, neg_neg]
  · by_cases hj : j = k
    · rw [hj, mutate_ε_left, mutate_ε_left, neg_neg]
    · rw [mutate_ε_of_ne _ k hk' hi hj, mutate_ε_left, mutate_ε_right,
        mutate_ε_of_ne s k hk hi hj, abs_neg, abs_neg]
      ring

/-- On an integer exchange matrix the mutation is the matrix mutation. -/
theorem mutate_ε_eq_matrixMutation (s : CoordinateSeed I) (B : Matrix I I ℤ)
    (hB : ∀ i j, s.ε i j = B i j) (k : I) (hk : k ∉ s.frozen) (i j : I) :
    (s.mutate k hk).ε i j = (Cluster.matrixMutation id B k i j : ℤ) := by
  have key : ∀ a b : ℤ, (((|a| * b + a * |b|) / 2 : ℤ) : ℚ) =
      if 0 < (a : ℚ) * b then |(a : ℚ)| * b else 0 := by
    intro a b
    rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
    · have h : (|a| * b + a * |b|) / 2 = |a| * b := by
        rw [abs_of_neg ha, abs_of_neg hb]
        have : -a * b + a * -b = 2 * (-a * b) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [h, if_pos (by exact_mod_cast mul_pos_of_neg_of_neg ha hb)]
      push_cast
      rfl
    · simp [hb]
    · have h : (|a| * b + a * |b|) / 2 = 0 := by
        rw [abs_of_neg ha, abs_of_pos hb]
        have : -a * b + a * b = 0 := by ring
        rw [this]
        rfl
      rw [h, if_neg (by
        have := mul_neg_of_neg_of_pos ha hb
        exact_mod_cast this.not_gt)]
      rfl
    · simp [ha]
    · simp [ha]
    · simp [ha]
    · have h : (|a| * b + a * |b|) / 2 = 0 := by
        rw [abs_of_pos ha, abs_of_neg hb]
        have : a * b + a * -b = 0 := by ring
        rw [this]
        rfl
      rw [h, if_neg (by
        have := mul_neg_of_pos_of_neg ha hb
        exact_mod_cast this.not_gt)]
      rfl
    · simp [hb]
    · have h : (|a| * b + a * |b|) / 2 = |a| * b := by
        rw [abs_of_pos ha, abs_of_pos hb]
        have : a * b + a * b = 2 * (a * b) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [h, if_pos (by exact_mod_cast mul_pos ha hb)]
      push_cast
      rfl
  by_cases hc : i = k ∨ j = k
  · simp only [mutate, mutateExchange, Cluster.matrixMutation, Matrix.of_apply, id, if_pos hc,
      hB, Int.cast_neg]
  · simp only [mutate, mutateExchange, Cluster.matrixMutation, Matrix.of_apply, id, if_neg hc,
      hB, Int.cast_add, key]
    split_ifs
    · rfl
    · rw [add_zero]

/-- A feed, an integer exchange matrix with integer multipliers and no frozen vertex, as a seed
in coordinate form. -/
def ofFeed {J : Type*} [Fintype J] (t : ClusterAlgebra.Feed J) : CoordinateSeed J where
  frozen := ∅
  ε i j := t.ε i j
  d i := t.d i
  integral i j _ := ⟨t.ε i j, rfl⟩
  d_pos i := by exact_mod_cast t.d_pos i
  skew i j := by
    have hi : ((t.d i : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (t.d_pos i).ne'
    have hj : ((t.d j : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (t.d_pos j).ne'
    have h : ((t.ε i j : ℤ) : ℚ) * t.d i = -(t.ε j i * t.d j) := by exact_mod_cast t.skew i j
    field_simp
    linarith

/-- The mutation of seeds in coordinate form restricts to the mutation of feeds. -/
theorem ofFeed_mutate {J : Type*} [Fintype J] [DecidableEq J] (t : ClusterAlgebra.Feed J)
    (k : J) : ofFeed (t.mutate k) = (ofFeed t).mutate k (Set.notMem_empty k) := by
  refine CoordinateSeed.ext rfl ?_ rfl
  funext i j
  have key : ∀ a b : ℤ, ((max a 0 * max b 0 - max (-a) 0 * max (-b) 0 : ℤ) : ℚ) =
      if 0 < (a : ℚ) * b then |(a : ℚ)| * b else 0 := by
    intro a b
    rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [if_pos (by exact_mod_cast mul_pos_of_neg_of_neg ha hb), max_eq_right ha.le,
        max_eq_right hb.le, max_eq_left (by omega), max_eq_left (by omega),
        abs_of_neg (by exact_mod_cast ha)]
      push_cast
      ring
    · simp [hb]
    · rw [if_neg (by
        have := mul_neg_of_neg_of_pos ha hb
        exact_mod_cast this.not_gt), max_eq_right ha.le, max_eq_left hb.le,
        max_eq_left (by omega), max_eq_right (by omega)]
      simp
    · simp [ha]
    · simp [ha]
    · simp [ha]
    · rw [if_neg (by
        have := mul_neg_of_pos_of_neg ha hb
        exact_mod_cast this.not_gt), max_eq_left ha.le, max_eq_right hb.le,
        max_eq_right (by omega), max_eq_left (by omega)]
      simp
    · simp [hb]
    · rw [if_pos (by exact_mod_cast mul_pos ha hb), max_eq_left ha.le, max_eq_left hb.le,
        max_eq_right (by omega), max_eq_right (by omega), abs_of_pos (by exact_mod_cast ha)]
      push_cast
      ring
  by_cases hc : i = k ∨ j = k
  · simp only [ofFeed, mutate, mutateExchange, ClusterAlgebra.Feed.mutate, Matrix.of_apply,
      if_pos hc, Int.cast_neg]
  · simp only [ofFeed, mutate, mutateExchange, ClusterAlgebra.Feed.mutate, Matrix.of_apply,
      if_neg hc, add_sub_assoc, Int.cast_add, key]
    split_ifs
    · rfl
    · rw [add_zero]

/-- The mutation of the seed of type `A₃` at its middle vertex: the orientation at `1` is
reversed and an arrow `0 → 2` appears. -/
theorem linearA3_mutate_one :
    (linearA3.mutate 1 (Set.notMem_empty 1)).ε =
      fun i j => ((!![0, -1, 1; 1, 0, -1; -1, 1, 0] i j : ℤ) : ℚ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mutate, mutateExchange, linearA3]

/-- The mutation of the seed of type `B₃` at its middle vertex: the entries at `(0, 2)` and
`(2, 0)` become `1` and `-2`. -/
theorem linearB3_mutate_one :
    (linearB3.mutate 1 (Set.notMem_empty 1)).ε =
      fun i j => ((!![0, -1, 1; 2, 0, -1; -2, 1, 0] i j : ℤ) : ℚ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mutate, mutateExchange, linearB3]

/-- Mutation at the vertex that is not frozen changes the half-integer entry at the two frozen
vertices to `3 / 2`. -/
theorem halfFrozenPair_mutate_zero :
    (halfFrozenPair.mutate 0 (by simp [halfFrozenPair])).ε 1 2 = 3 / 2 ∧
      (halfFrozenPair.mutate 0 (by simp [halfFrozenPair])).ε 2 1 = -3 / 2 := by
  constructor <;> simp [mutate, mutateExchange, halfFrozenPair] <;> norm_num

/-- Mutation at a source only reverses the arrows at it. In the acyclic triangle the products
`ε 1 0 * ε 0 2` and `ε 2 0 * ε 0 1` are negative, and the entries at `(1, 2)` and `(2, 1)` keep
their values `1` and `-1`. -/
theorem acyclicTriangle_mutate_zero :
    (acyclicTriangle.mutate 0 (Set.notMem_empty 0)).ε =
      fun i j => ((!![0, -1, -1; 1, 0, 1; 1, -1, 0] i j : ℤ) : ℚ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mutate, mutateExchange, acyclicTriangle]

/-- A mutation is not the identity: it changes the seed of type `A₃`. -/
theorem linearA3_mutate_one_ne : linearA3.mutate 1 (Set.notMem_empty 1) ≠ linearA3 := by
  intro h
  have h1 := congrFun (congrFun (congrArg CoordinateSeed.ε h) 0) 2
  rw [linearA3_mutate_one] at h1
  simp [linearA3] at h1

end Mutation

end Cluster.CoordinateSeed
