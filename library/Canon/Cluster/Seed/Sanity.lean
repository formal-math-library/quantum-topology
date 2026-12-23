import Canon.Cluster.Seed
import Canon.Cluster.CoordinateSeed
import Canon.Cluster.ExchangeMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Cluster.Seed

variable {I : Type*} [Finite I]

/-! ### First properties -/

/-- Property: the cluster function of a seed vanishes on the diagonal. -/
theorem ε_self (s : Seed I) (i : I) : s.ε i i = 0 := by
  have h := s.skew i i
  have hd := s.d_pos i
  have h2 : s.d i * (s.ε i i : ℚ) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h2).resolve_left hd.ne'

/-- Property: the cluster function is sign-skew-symmetric, `ε i j > 0` exactly when
`ε j i < 0`. -/
theorem ε_pos_iff (s : Seed I) (i j : I) : 0 < s.ε i j ↔ s.ε j i < 0 := by
  have h := s.skew i j
  have hi := s.d_pos i
  have hj := s.d_pos j
  constructor
  · intro hp
    have hp' : (0 : ℚ) < s.ε i j := by exact_mod_cast hp
    have : (s.ε j i : ℚ) < 0 := by nlinarith
    exact_mod_cast this
  · intro hn
    have hn' : (s.ε j i : ℚ) < 0 := by exact_mod_cast hn
    have : (0 : ℚ) < s.ε i j := by nlinarith
    exact_mod_cast this

/-- Property: `ε i j` vanishes exactly when `ε j i` does. -/
theorem ε_eq_zero_iff (s : Seed I) (i j : I) : s.ε i j = 0 ↔ s.ε j i = 0 := by
  have key : ∀ i j, s.ε i j = 0 → s.ε j i = 0 := fun i j h0 => by
    have h := s.skew j i
    rw [h0, Int.cast_zero, mul_zero, neg_zero] at h
    exact_mod_cast (mul_eq_zero.1 h).resolve_left (s.d_pos j).ne'
  exact ⟨key i j, key j i⟩

/-- Property: the skew-symmetric function `d i * ε i j` has the signs of the cluster
function. -/
theorem d_mul_ε_pos_iff (s : Seed I) (i j : I) : 0 < s.d i * s.ε i j ↔ 0 < s.ε i j := by
  rw [mul_pos_iff_of_pos_left (s.d_pos i), Int.cast_pos]

/-- Property: a seed with a constant symmetrizer has a skew-symmetric cluster function. -/
theorem ε_skew_of_d_eq (s : Seed I) (h : ∀ i j, s.d i = s.d j) (i j : I) :
    s.ε i j = -s.ε j i := by
  have h1 := s.skew i j
  rw [h i j, ← mul_neg] at h1
  exact_mod_cast mul_left_cancel₀ (s.d_pos j).ne' h1

/-- Example: every skew-symmetric integer function is the cluster function of a seed with the
symmetrizer `1`, for every subset `J`. -/
theorem exists_of_skew (J : Set I) (ε : Matrix I I ℤ) (h : ∀ i j, ε i j = -ε j i) :
    ∃ s : Seed I, s.J = J ∧ s.ε = ε ∧ ∀ i, s.d i = 1 :=
  ⟨⟨J, ε, fun _ => 1, fun _ => one_pos, fun i j => by rw [h i j]; push_cast; ring⟩, rfl, rfl,
    fun _ => rfl⟩

/-- Property: the symmetrizer of a seed may be rescaled by any positive rational number. -/
theorem exists_smul_d (s : Seed I) {c : ℚ} (hc : 0 < c) :
    ∃ t : Seed I, t.J = s.J ∧ t.ε = s.ε ∧ ∀ i, t.d i = c * s.d i :=
  ⟨⟨s.J, s.ε, fun i => c * s.d i, fun i => mul_pos hc (s.d_pos i), fun i j => by
    linear_combination c * s.skew i j⟩, rfl, rfl, fun _ => rfl⟩

/-- Property: the Langlands dual seed, with the cluster function `-ε j i` and the inverse
symmetrizer. -/
theorem exists_langlandsDual (s : Seed I) :
    ∃ t : Seed I, t.J = s.J ∧ (∀ i j, t.ε i j = -s.ε j i) ∧ ∀ i, t.d i = (s.d i)⁻¹ :=
  ⟨⟨s.J, fun i j => -s.ε j i, fun i => (s.d i)⁻¹, fun i => inv_pos.2 (s.d_pos i), fun i j => by
    have hi := (s.d_pos i).ne'
    have hj := (s.d_pos j).ne'
    have h := s.skew i j
    push_cast
    field_simp
    linear_combination -h⟩, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-! ### Mutation -/

omit [Finite I] in
/-- Away from the row and the column of `k`, the mutated matrix has the entries of the
exchange relation, here as rational numbers. -/
theorem matrixMutation_cast [DecidableEq I] (B : Matrix I I ℤ) (k j l : I) (hj : j ≠ k)
    (hl : l ≠ k) :
    (matrixMutation id B k j l : ℚ) =
      B j l + (|(B j k : ℚ)| * B k l + B j k * |(B k l : ℚ)|) / 2 := by
  have hb : ∀ a b : ℤ, |a| * b + a * |b| =
      2 * (max a 0 * max b 0 - max (-a) 0 * max (-b) 0) := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> ring
  have h : matrixMutation id B k j l =
      B j l + (max (B j k) 0 * max (B k l) 0 - max (-B j k) 0 * max (-B k l) 0) := by
    simp only [matrixMutation, Matrix.of_apply, id, hj, hl, or_self, if_false, hb]
    rw [Int.mul_ediv_cancel_left _ two_ne_zero]
  have hb' := congrArg (Int.cast : ℤ → ℚ) (hb (B j k) (B k l))
  push_cast at hb'
  rw [h, hb']
  push_cast
  ring

/-- Property: mutation in a direction `k` turns a seed into a seed with the same subset `J`
and the same symmetrizer, whose cluster function is the mutated one:
`ε' i j = -ε i j` if `k ∈ {i, j}` and `ε i j + (|ε i k| ε k j + ε i k |ε k j|) / 2` otherwise. -/
theorem exists_mutation [DecidableEq I] (s : Seed I) (k : I) :
    ∃ t : Seed I, t.J = s.J ∧ t.d = s.d ∧ t.ε = matrixMutation id s.ε k := by
  refine ⟨⟨s.J, matrixMutation id s.ε k, s.d, s.d_pos, fun j l => ?_⟩, rfl, rfl, rfl⟩
  have h1 := s.skew j l
  by_cases hj : j = k
  · subst hj
    simp only [matrixMutation, Matrix.of_apply, id, true_or, or_true, if_true]
    push_cast
    linear_combination -h1
  by_cases hl : l = k
  · subst hl
    simp only [matrixMutation, Matrix.of_apply, id, true_or, or_true, if_true]
    push_cast
    linear_combination -h1
  rw [matrixMutation_cast _ _ _ _ hj hl, matrixMutation_cast _ _ _ _ hl hj]
  have h2 := s.skew j k
  have h3 := s.skew k l
  have habs : ∀ a b, s.d a * |(s.ε a b : ℚ)| = s.d b * |(s.ε b a : ℚ)| := fun a b => by
    have h := congrArg abs (s.skew a b)
    rwa [abs_neg, abs_mul, abs_mul, abs_of_pos (s.d_pos a), abs_of_pos (s.d_pos b)] at h
  linear_combination h1 + ((s.ε k l : ℚ) / 2) * habs j k + (|(s.ε k j : ℚ)| / 2) * h3 +
    (|(s.ε k l : ℚ)| / 2) * h2 - ((s.ε k j : ℚ) / 2) * habs k l

/-! ### Examples -/

/-- Example (type `B₂`): the function with `ε 0 1 = 1` and `ε 1 0 = -2` is not skew-symmetric;
it is the cluster function of a seed with the symmetrizer `(1, 1/2)`, which is not
integer-valued. -/
theorem exists_b2 :
    ∃ s : Seed (Fin 2), s.ε = !![0, 1; -2, 0] ∧ s.d = ![1, 1 / 2] ∧ s.J = Set.univ :=
  ⟨⟨Set.univ, !![0, 1; -2, 0], ![1, 1 / 2], fun i => by fin_cases i <;> norm_num,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩, rfl, rfl, rfl⟩

/-- Value: the cluster function of type `B₂` determines its symmetrizer up to scaling, the
second value being half of the first. -/
theorem d_one_of_b2 (s : Seed (Fin 2)) (h : s.ε = !![0, 1; -2, 0]) : s.d 1 = s.d 0 / 2 := by
  have h1 := s.skew 0 1
  rw [h] at h1
  norm_num at h1
  linarith

/-- Non-example: the cluster function of type `B₂` admits no constant symmetrizer. -/
theorem not_exists_b2_const :
    ¬∃ s : Seed (Fin 2), s.ε = !![0, 1; -2, 0] ∧ s.d 0 = s.d 1 := by
  rintro ⟨s, h, hd⟩
  have h1 := d_one_of_b2 s h
  have := s.d_pos 0
  linarith

/-- Non-example: a symmetric function with a nonzero entry is not the cluster function of a
seed, whatever the symmetrizer. -/
theorem not_exists_symmetric : ¬∃ s : Seed (Fin 2), s.ε = !![0, 1; 1, 0] := by
  rintro ⟨s, h⟩
  have h1 := (s.ε_pos_iff 0 1).1 (by rw [h]; decide)
  rw [h] at h1
  revert h1
  decide

/-- Non-example: a function with a nonzero diagonal entry is not the cluster function of a
seed. -/
theorem not_exists_diagonal : ¬∃ s : Seed (Fin 1), s.ε = !![1] := by
  rintro ⟨s, h⟩
  have h1 := s.ε_self 0
  rw [h] at h1
  revert h1
  decide

/-- Example (a frozen vertex): on three vertices, the chain `0 → 1 → 2` with `J = {0, 1}`,
so that the frozen subset is `{2}`; its mutation in the direction `1` is the oriented
triangle with the arrows `1 → 0`, `2 → 1` and `0 → 2`. -/
theorem exists_a3_frozen :
    ∃ s : Seed (Fin 3), s.ε = !![0, 1, 0; -1, 0, 1; 0, -1, 0] ∧ s.Jᶜ = {2} ∧
      matrixMutation id s.ε 1 = !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  obtain ⟨s, hJ, hε, -⟩ := exists_of_skew ({0, 1} : Set (Fin 3))
    !![0, 1, 0; -1, 0, 1; 0, -1, 0] (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  refine ⟨s, hε, ?_, ?_⟩
  · rw [hJ]
    ext i
    fin_cases i <;> simp
  · rw [hε]
    decide

/-! ### Seeds in coordinate form -/

/-- Link with `Cluster.CoordinateSeed`, the seeds in coordinate form, which carry the frozen
subset itself and a rational exchange function `ε` with `ε i j / d j` skew-symmetric: a seed is
exactly one seed in coordinate form with the frozen subset `Jᶜ`, the same function and the same
symmetrizer. -/
theorem existsUnique_coordinateSeed (s : Seed I) :
    ∃! c : CoordinateSeed I, c.frozen = s.Jᶜ ∧ (∀ i j, c.ε i j = s.ε i j) ∧ c.d = s.d := by
  refine ⟨⟨s.Jᶜ, fun i j => s.ε i j, s.d, fun i j _ => ⟨s.ε i j, rfl⟩, s.d_pos, fun i j => ?_⟩,
    ⟨rfl, fun _ _ => rfl, rfl⟩, fun c ⟨h1, h2, h3⟩ => ?_⟩
  · have hi := (s.d_pos i).ne'
    have hj := (s.d_pos j).ne'
    have h := s.skew i j
    field_simp
    linear_combination h
  · exact CoordinateSeed.ext h1 (funext fun i => funext fun j => h2 i j) h3

/-- Link with `Cluster.CoordinateSeed`, conversely: a seed in coordinate form whose exchange
function is an integer at all pairs of vertices, the pairs of frozen vertices too, comes from
exactly one seed. -/
theorem existsUnique_of_coordinateSeed (c : CoordinateSeed I)
    (h : ∀ i j, ∃ n : ℤ, c.ε i j = n) :
    ∃! s : Seed I, s.Jᶜ = c.frozen ∧ (∀ i j, (s.ε i j : ℚ) = c.ε i j) ∧ s.d = c.d := by
  choose n hn using h
  refine ⟨⟨c.frozenᶜ, n, c.d, c.d_pos, fun i j => ?_⟩,
    ⟨compl_compl _, fun i j => (hn i j).symm, rfl⟩, ?_⟩
  · have hi := (c.d_pos i).ne'
    have hj := (c.d_pos j).ne'
    have h := c.skew i j
    rw [← hn i j, ← hn j i]
    field_simp at h
    linear_combination h
  · rintro ⟨J, ε, d, hd, hs⟩ ⟨h1, h2, h3⟩
    obtain rfl : J = c.frozenᶜ := compl_eq_comm.1 h1 ▸ rfl
    obtain rfl : ε = n := funext fun i => funext fun j => by
      exact_mod_cast (h2 i j).trans (hn i j)
    obtain rfl : d = c.d := h3
    rfl

end Cluster.Seed
