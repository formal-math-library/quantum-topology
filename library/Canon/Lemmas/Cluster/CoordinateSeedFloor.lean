import Canon.Cluster.CoordinateSeed.Mutation
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integer parts of the exchange function of a seed, and seeds of integer matrices

The exchange function of a seed in coordinate form has integer values in the row and in the
column of a vertex that is not frozen, and the integer parts of its values follow the mutation
rule.  Seeds without frozen vertices are made from integer matrices, with the seeds of the types
`A₁`, `A₂` and `B₂` as examples.
-/

namespace Cluster

namespace CoordinateSeed

variable {I : Type*} [Finite I]

/-- The exchange function vanishes on the diagonal. -/
theorem ε_self_eq_zero (s : CoordinateSeed I) (i : I) : s.ε i i = 0 := by
  have h := s.skew i i
  have hd := (s.d_pos i).ne'
  have h2 : s.ε i i / s.d i = 0 := by linarith
  rcases div_eq_zero_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 hd

/-- In the column of a vertex that is not frozen the exchange function is its integer part. -/
theorem intCast_floor_ε_right (s : CoordinateSeed I) {k : I} (hk : k ∉ s.frozen) (i : I) :
    ((⌊s.ε i k⌋ : ℤ) : ℚ) = s.ε i k := by
  obtain ⟨n, hn⟩ := s.integral i k fun h => hk h.2
  rw [hn, Int.floor_intCast]

/-- In the row of a vertex that is not frozen the exchange function is its integer part. -/
theorem intCast_floor_ε_left (s : CoordinateSeed I) {k : I} (hk : k ∉ s.frozen) (j : I) :
    ((⌊s.ε k j⌋ : ℤ) : ℚ) = s.ε k j := by
  obtain ⟨n, hn⟩ := s.integral k j fun h => hk h.1
  rw [hn, Int.floor_intCast]

/-- The integer part of the exchange function vanishes on the diagonal. -/
theorem floor_ε_self (s : CoordinateSeed I) (i : I) : ⌊s.ε i i⌋ = 0 := by
  rw [ε_self_eq_zero, Int.floor_zero]

/-- The integer parts of the exchange function of a mutated seed are given by the mutation rule
applied to the integer parts of the exchange function of the seed. -/
theorem floor_mutate_ε [DecidableEq I] (s : CoordinateSeed I) {k : I} (hk : k ∉ s.frozen)
    (i j : I) :
    ⌊(s.mutate k hk).ε i j⌋ =
      if i = k ∨ j = k then -⌊s.ε i j⌋
      else if 0 < ⌊s.ε i k⌋ * ⌊s.ε k j⌋ then ⌊s.ε i j⌋ + |⌊s.ε i k⌋| * ⌊s.ε k j⌋
      else ⌊s.ε i j⌋ := by
  obtain ⟨a, ha⟩ := s.integral i k fun h => hk h.2
  obtain ⟨b, hb⟩ := s.integral k j fun h => hk h.1
  show ⌊mutateExchange s.ε k i j⌋ = _
  unfold mutateExchange
  by_cases hc : i = k ∨ j = k
  · rw [if_pos hc, if_pos hc]
    have hn : ((⌊s.ε i j⌋ : ℤ) : ℚ) = s.ε i j := by
      rcases hc with rfl | rfl
      · exact s.intCast_floor_ε_left hk j
      · exact s.intCast_floor_ε_right hk i
    rw [← hn, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]
  · rw [if_neg hc, if_neg hc, ha, hb, Int.floor_intCast, Int.floor_intCast]
    have hpos : 0 < (a : ℚ) * (b : ℚ) ↔ 0 < a * b := by
      rw [← Int.cast_mul, Int.cast_pos]
    by_cases hp : 0 < (a : ℚ) * (b : ℚ)
    · rw [if_pos hp, if_pos (hpos.1 hp), ← Int.cast_abs, ← Int.cast_mul, Int.floor_add_intCast]
    · rw [if_neg hp, if_neg fun h => hp (hpos.2 h)]

/-- In the column of the direction the integer parts of the exchange function change sign under
a mutation. -/
theorem floor_mutate_ε_right [DecidableEq I] (s : CoordinateSeed I) {k : I} (hk : k ∉ s.frozen)
    (i : I) : ⌊(s.mutate k hk).ε i k⌋ = -⌊s.ε i k⌋ := by
  rw [floor_mutate_ε, if_pos (Or.inr rfl)]

/-- In the row of the direction the integer parts of the exchange function change sign under a
mutation. -/
theorem floor_mutate_ε_left [DecidableEq I] (s : CoordinateSeed I) {k : I} (hk : k ∉ s.frozen)
    (j : I) : ⌊(s.mutate k hk).ε k j⌋ = -⌊s.ε k j⌋ := by
  rw [floor_mutate_ε, if_pos (Or.inl rfl)]

/-- The seed without frozen vertices of an integer matrix `B` and of positive rational
multipliers `d` such that `B i j / d j` is skew-symmetric. -/
def ofMatrix (B : Matrix I I ℤ) (d : I → ℚ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (B i j : ℚ) / d j = -((B j i : ℚ) / d i)) : CoordinateSeed I where
  frozen := ∅
  ε i j := B i j
  d := d
  integral i j _ := ⟨B i j, rfl⟩
  d_pos := hd
  skew := h

/-- The integer parts of the exchange function of the seed of an integer matrix are the entries
of the matrix. -/
@[simp]
theorem floor_ofMatrix_ε (B : Matrix I I ℤ) (d : I → ℚ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (B i j : ℚ) / d j = -((B j i : ℚ) / d i)) (i j : I) :
    ⌊(ofMatrix B d hd h).ε i j⌋ = B i j :=
  Int.floor_intCast _

/-- No vertex of the seed of an integer matrix is frozen. -/
theorem notMem_frozen_ofMatrix (B : Matrix I I ℤ) (d : I → ℚ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (B i j : ℚ) / d j = -((B j i : ℚ) / d i)) (k : I) :
    k ∉ (ofMatrix B d hd h).frozen :=
  Set.notMem_empty k

/-- The seed of type `A₁`: one vertex and the exchange function `0`. -/
def typeA1 : CoordinateSeed (Fin 1) :=
  ofMatrix 0 (fun _ => 1) (fun _ => one_pos) fun i j => by simp

/-- The seed of type `A₂`: two vertices, `ε 0 1 = 1` and `ε 1 0 = -1`. -/
def typeA2 : CoordinateSeed (Fin 2) :=
  ofMatrix !![0, 1; -1, 0] (fun _ => 1) (fun _ => one_pos) fun i j => by
    fin_cases i <;> fin_cases j <;> simp

/-- The seed of type `B₂`: two vertices, `ε 0 1 = 1` and `ε 1 0 = -2`, with the multipliers
`2` and `1`. -/
def typeB2 : CoordinateSeed (Fin 2) :=
  ofMatrix !![0, 1; -2, 0] ![2, 1] (fun i => by fin_cases i <;> simp) fun i j => by
    fin_cases i <;> fin_cases j <;> simp

/-- The seed of type `A₂` with the opposite orientation: `ε 0 1 = -1` and `ε 1 0 = 1`. -/
def typeA2Op : CoordinateSeed (Fin 2) :=
  ofMatrix !![0, -1; 1, 0] (fun _ => 1) (fun _ => one_pos) fun i j => by
    fin_cases i <;> fin_cases j <;> simp

/-- The seed of type `B₂` with the opposite orientation: `ε 0 1 = -1` and `ε 1 0 = 2`, with the
multipliers `2` and `1`. -/
def typeB2Op : CoordinateSeed (Fin 2) :=
  ofMatrix !![0, -1; 2, 0] ![2, 1] (fun i => by fin_cases i <;> simp) fun i j => by
    fin_cases i <;> fin_cases j <;> simp

/-- Each of the two mutations of the seed of type `A₂` is the seed with the opposite
orientation. -/
theorem typeA2_mutate (k : Fin 2) (hk : k ∉ typeA2.frozen) : typeA2.mutate k hk = typeA2Op := by
  refine CoordinateSeed.ext rfl ?_ rfl
  funext i j
  show mutateExchange typeA2.ε k i j = typeA2Op.ε i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [mutateExchange, typeA2, typeA2Op, ofMatrix]

/-- Each of the two mutations of the seed of type `A₂` with the opposite orientation is the seed
of type `A₂`. -/
theorem typeA2Op_mutate (k : Fin 2) (hk : k ∉ typeA2Op.frozen) :
    typeA2Op.mutate k hk = typeA2 := by
  refine CoordinateSeed.ext rfl ?_ rfl
  funext i j
  show mutateExchange typeA2Op.ε k i j = typeA2.ε i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [mutateExchange, typeA2, typeA2Op, ofMatrix]

/-- Each of the two mutations of the seed of type `B₂` is the seed with the opposite
orientation. -/
theorem typeB2_mutate (k : Fin 2) (hk : k ∉ typeB2.frozen) : typeB2.mutate k hk = typeB2Op := by
  refine CoordinateSeed.ext rfl ?_ rfl
  funext i j
  show mutateExchange typeB2.ε k i j = typeB2Op.ε i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [mutateExchange, typeB2, typeB2Op, ofMatrix]

/-- Each of the two mutations of the seed of type `B₂` with the opposite orientation is the seed
of type `B₂`. -/
theorem typeB2Op_mutate (k : Fin 2) (hk : k ∉ typeB2Op.frozen) :
    typeB2Op.mutate k hk = typeB2 := by
  refine CoordinateSeed.ext rfl ?_ rfl
  funext i j
  show mutateExchange typeB2Op.ε k i j = typeB2.ε i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [mutateExchange, typeB2, typeB2Op, ofMatrix]

/-- The integer parts of the exchange function of the seed of type `A₁`. -/
@[simp]
theorem floor_typeA1_ε (i j : Fin 1) : ⌊typeA1.ε i j⌋ = 0 :=
  floor_ofMatrix_ε _ _ _ _ i j

/-- The integer parts of the exchange function of the seed of type `A₂`. -/
@[simp]
theorem floor_typeA2_ε (i j : Fin 2) : ⌊typeA2.ε i j⌋ = (!![0, 1; -1, 0] : Matrix _ _ ℤ) i j :=
  floor_ofMatrix_ε _ _ _ _ i j

/-- The integer parts of the exchange function of the seed of type `B₂`. -/
@[simp]
theorem floor_typeB2_ε (i j : Fin 2) : ⌊typeB2.ε i j⌋ = (!![0, 1; -2, 0] : Matrix _ _ ℤ) i j :=
  floor_ofMatrix_ε _ _ _ _ i j

/-- The integer parts of the exchange function of the seed of type `A₂` with the opposite
orientation. -/
@[simp]
theorem floor_typeA2Op_ε (i j : Fin 2) :
    ⌊typeA2Op.ε i j⌋ = (!![0, -1; 1, 0] : Matrix _ _ ℤ) i j :=
  floor_ofMatrix_ε _ _ _ _ i j

/-- The integer parts of the exchange function of the seed of type `B₂` with the opposite
orientation. -/
@[simp]
theorem floor_typeB2Op_ε (i j : Fin 2) :
    ⌊typeB2Op.ε i j⌋ = (!![0, -1; 2, 0] : Matrix _ _ ℤ) i j :=
  floor_ofMatrix_ε _ _ _ _ i j

end CoordinateSeed

end Cluster
