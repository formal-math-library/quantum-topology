import Canon.Cluster.CoordinateSeed
import Canon.Cluster.Seed
import Canon.Skein.Cluster.FockGoncharov.Seed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for seeds in coordinate form

The exchange function of a seed vanishes on the diagonal and is sign-skew-symmetric, and the
form on the lattice of integer vectors whose value at two basis vectors is `ε i j / d j` is
skew-symmetric. Seeds of types `A₃` and `B₃`, and a seed with a half-integer entry at a pair of
frozen vertices, are built; a half-integer entry at a pair that is not frozen, and a symmetric
exchange function, are excluded. With multipliers `2` and `1` the entry `ε 0 1 = 1` forces
`ε 1 0 = -2`. The seeds with integer multipliers of greatest common divisor `1`, and the seeds
with an integer cluster function and a symmetrizer, are seeds in coordinate form.
-/

namespace Cluster.CoordinateSeed

section Seed

variable {I : Type*} [Finite I]

/-- The exchange function vanishes on the diagonal. -/
theorem ε_self (s : CoordinateSeed I) (i : I) : s.ε i i = 0 := by
  have h := s.skew i i
  have hd := (s.d_pos i).ne'
  have h2 : s.ε i i / s.d i = 0 := by linarith
  rcases div_eq_zero_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 hd

/-- The exchange function is sign-skew-symmetric: `ε i j` is positive exactly when `ε j i` is
negative. -/
theorem ε_pos_iff (s : CoordinateSeed I) (i j : I) : 0 < s.ε i j ↔ s.ε j i < 0 := by
  have h := s.skew i j
  rw [← div_pos_iff_of_pos_right (s.d_pos j), h, neg_pos, div_lt_iff₀ (s.d_pos i), zero_mul]

/-- With constant multipliers the exchange function is skew-symmetric. -/
theorem ε_skew_of_d_eq (s : CoordinateSeed I) (h : ∀ i j, s.d i = s.d j) (i j : I) :
    s.ε i j = -s.ε j i := by
  have h1 := s.skew i j
  have hd := (s.d_pos j).ne'
  rw [h i j, ← neg_div] at h1
  exact (div_left_inj' hd).1 h1

/-- A seed with integer multipliers of greatest common divisor `1` is a seed in coordinate
form. -/
theorem exists_of_ensembleSeed {J : Type*} [Fintype J] (t : ClusterEnsemble.Seed J) :
    ∃ s : CoordinateSeed J, s.frozen = t.frozen ∧ s.ε = t.ε ∧ ∀ i, s.d i = t.d i :=
  ⟨⟨t.frozen, t.ε, fun i => t.d i, t.ε_int, fun i => by exact_mod_cast t.d_pos i, t.skew⟩,
    rfl, rfl, fun _ => rfl⟩

/-- Conversely, a seed in coordinate form whose multipliers are integers of greatest common
divisor `1` is such a seed. -/
theorem exists_ensembleSeed {J : Type*} [Fintype J] (s : CoordinateSeed J) (d : J → ℤ)
    (hd : ∀ i, s.d i = d i) (hgcd : Finset.univ.gcd d = 1) :
    ∃ t : ClusterEnsemble.Seed J, t.frozen = s.frozen ∧ t.ε = s.ε ∧ t.d = d :=
  ⟨⟨s.frozen, s.ε, s.integral, d, fun i => by
      have h := s.d_pos i
      rw [hd i] at h
      exact_mod_cast h, fun _ => hgcd, fun i j => by
      rw [← hd i, ← hd j]
      exact s.skew i j⟩, rfl, rfl, rfl⟩

/-- A seed with an integer cluster function and a symmetrizer is a seed in coordinate form with
the same multipliers, whose frozen subset is the complement of the distinguished subset. -/
theorem exists_of_seed (t : Cluster.Seed I) :
    ∃ s : CoordinateSeed I, s.frozen = t.Jᶜ ∧ (∀ i j, s.ε i j = t.ε i j) ∧ s.d = t.d :=
  ⟨⟨t.Jᶜ, fun i j => t.ε i j, t.d, fun i j _ => ⟨t.ε i j, rfl⟩, t.d_pos, fun i j => by
      have hi := (t.d_pos i).ne'
      have hj := (t.d_pos j).ne'
      have h := t.skew i j
      field_simp
      linarith⟩, rfl, fun _ _ => rfl, rfl⟩

/-- The seed of type `A₃` with the linear orientation `0 → 1 → 2`. -/
def a3 : CoordinateSeed (Fin 3) where
  frozen := ∅
  ε i j := (!![0, 1, 0; -1, 0, 1; 0, -1, 0] i j : ℤ)
  d _ := 1
  integral i j _ := ⟨_, rfl⟩
  d_pos _ := one_pos
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- A seed of type `B₃`: the multipliers are `2, 1, 1` and the exchange function is not
skew-symmetric. -/
def b3 : CoordinateSeed (Fin 3) where
  frozen := ∅
  ε i j := (!![0, 1, 0; -2, 0, 1; 0, -1, 0] i j : ℤ)
  d := ![2, 1, 1]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by
    fin_cases i <;> simp
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- A seed with two frozen vertices `1` and `2` and the half-integer entry `1 / 2` at them. -/
def halfFrozen : CoordinateSeed (Fin 3) where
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

/-- An entry at a pair of frozen vertices need not be an integer. -/
theorem halfFrozen_ε_one_two : halfFrozen.ε 1 2 = 1 / 2 := by
  simp [halfFrozen]

/-- Some seed on three vertices has all its multipliers equal to `1`. -/
theorem exists_d_eq_one : ∃ s : CoordinateSeed (Fin 3), ∀ i, s.d i = 1 :=
  ⟨a3, fun _ => rfl⟩

/-- Some seed on three vertices has the entry `1 / 2`. -/
theorem exists_ε_eq_half : ∃ s : CoordinateSeed (Fin 3), s.ε 1 2 = 1 / 2 :=
  ⟨halfFrozen, halfFrozen_ε_one_two⟩

/-- An entry at a pair of vertices that are not both frozen is an integer: `1 / 2` is excluded. -/
theorem ε_ne_half (s : CoordinateSeed I) (i j : I) (hi : i ∉ s.frozen) : s.ε i j ≠ 1 / 2 := by
  intro h
  obtain ⟨n, hn⟩ := s.integral i j fun hij => hi hij.1
  rw [h] at hn
  have h2 : (2 : ℚ) * n = 1 := by
    rw [← hn]
    norm_num
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- A symmetric exchange function with a nonzero entry is excluded. -/
theorem not_symmetric (s : CoordinateSeed I) (i j : I) (h : s.ε i j = s.ε j i) : s.ε i j = 0 := by
  by_contra h0
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have h1 := (s.ε_pos_iff j i).2 hn
    rw [← h] at h1
    exact lt_asymm hn h1
  · have h1 := (s.ε_pos_iff i j).1 hp
    rw [← h] at h1
    exact lt_asymm hp h1

/-- With multipliers `2` and `1`, the entry `1` at `(0, 1)` forces the entry `-2` at `(1, 0)`:
the multiplier of the column divides. -/
theorem ε_one_zero_eq_neg_two (s : CoordinateSeed (Fin 2)) (h0 : s.d 0 = 2) (h1 : s.d 1 = 1)
    (h : s.ε 0 1 = 1) : s.ε 1 0 = -2 := by
  have h2 := s.skew 0 1
  rw [h0, h1, h] at h2
  linarith

/-- The form on integer vectors whose value at the basis vectors `e_i` and `e_j` is
`ε i j / d j` vanishes on the diagonal. -/
theorem form_self [Fintype I] (s : CoordinateSeed I) (x : I → ℤ) :
    ∑ i, ∑ j, (x i : ℚ) * x j * (s.ε i j / s.d j) = 0 := by
  have h : ∑ i, ∑ j, (x i : ℚ) * x j * (s.ε i j / s.d j) =
      -∑ i, ∑ j, (x i : ℚ) * x j * (s.ε i j / s.d j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [s.skew j i]
    ring
  linarith

/-- The form on integer vectors whose value at the basis vectors `e_i` and `e_j` is
`ε i j / d j` is skew-symmetric. -/
theorem form_skew [Fintype I] (s : CoordinateSeed I) (x y : I → ℤ) :
    ∑ i, ∑ j, (x i : ℚ) * y j * (s.ε i j / s.d j) =
      -∑ i, ∑ j, (y i : ℚ) * x j * (s.ε i j / s.d j) := by
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.skew i j]
  ring

end Seed

end Cluster.CoordinateSeed
