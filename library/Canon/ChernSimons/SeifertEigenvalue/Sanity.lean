/-
Tests for the surgery sum and the eigenvalue integral of Seifert homology spheres.
-/
import Canon.ChernSimons.SeifertEigenvalue
import Canon.ChernSimons.SeifertEigenvalue.Witnesses.LoopExpansion
import Canon.ChernSimons.UnitaryMatrixModel
import Canon.ChernSimons.UnitaryPlumbing.Sanity
import Canon.Lemmas.FurtherTheory.DiagonalResidue
import Canon.Lemmas.FurtherTheory.SeifertAlcove
import Canon.Lemmas.FurtherTheory.SeifertEigenvalues
import Canon.Lemmas.FurtherTheory.SeifertIteratedResidue
import Canon.Lemmas.FurtherTheory.SeifertResidueRankOne
import Canon.Lemmas.FurtherTheory.SeifertResidueSplitting
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Tests of the eigenvalue integral

* The numbers `H` and `φ` of the Poincaré sphere.
* The function `f(β, x)`: its values, its law under translations by the root lattice, and the
  summand of the first display as a signed sum of such functions.
* The walls as congruences, and the surgery sum: its values, its period, its link with the first
  display, and, with its constants, the invariants of the 3-sphere, of lens spaces and of the
  Poincaré sphere.  The constant of `U(N)` is that of `SU(N)` times that of `U(1)`.
* The residue terms: at weights off the walls they are the terms of the surgery sum and the limit
  that the page names, which diverges on a wall; a value there, with the order of the variables,
  which is harmless in the sum over all walls.
* The identity of the sum, the integrals over `t` and the residue terms: for `SU(2)` and for `U(1)`,
  and for `H = ± 1` in every rank.
* The contribution of the trivial connection: the contour of the page, the directions that give
  the same value, and the mirror image; one of `|H|` terms in the abelian theory; in `U(2)` its
  values on the lens spaces and on the 3-sphere with two exceptional fibres; the final display, in
  eigenvalues, and the link with the matrix model of the 3-sphere.
* Its perturbative series to second order, whose first coefficient is the Casson invariant, with the
  values of two Brieskorn spheres.
-/

namespace ChernSimons

open Finset MeasureTheory FurtherTheory.UnitaryPlumbing
open scoped Real

/-- The Poincaré sphere: `H = -1` for the data `2/1, 3/(-1), 5/(-1)`, and `1` for the reversed. -/
theorem seifertH_poincare :
    seifertH ![2, 3, 5] ![1, -1, -1] = -1 ∧ seifertH ![2, 3, 5] ![-1, 1, 1] = 1 ∧
      seifertH ![2, 3, 7] ![-1, 1, 1] = -1 := by
  decide

/-- The lens space with the one datum `q` over `p` has `H = p`; surgery on the `(2, m)` torus knot
with framing `t`, with the data of the page at `m = 3`, `t = 7`, has `H = t + m`. -/
theorem seifertH_lens_and_torus (p : ℕ) (q : ℕ) (hq : 0 < q) :
    seifertH ![q] ![(p : ℤ)] = p ∧ seifertH ![2, 3, 4] ![-1, 2, 1] = 10 := by
  refine ⟨by simp [seifertH, Nat.div_self hq], by decide⟩

/-- `H` is `P ∑ q_j / p_j`. -/
theorem seifertH_cast {n : ℕ} (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ j, p j ≠ 0) :
    (seifertH p q : ℚ) = (∏ m, p m : ℕ) * ∑ j, (q j : ℚ) / (p j : ℚ) := by
  rw [seifertH, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, Int.cast_natCast,
    Nat.cast_div (dvd_prod_of_mem p (mem_univ j)) (Nat.cast_ne_zero.2 (hp j))]
  ring

/-- `φ` of the Poincaré sphere, and its sign under a change of orientation. -/
theorem seifertPhi_poincare :
    seifertPhi ![2, 3, 5] ![1, -1, -1] = -181 / 30 ∧
      seifertPhi ![2, 3, 5] ![-1, 1, 1] = 181 / 30 := by
  decide +kernel

/-- `φ` of the 3-sphere as surgery with coefficient `1`. -/
theorem seifertPhi_one : seifertPhi ![1] ![1] = 2 ∧ seifertPhi ![1] ![-1] = -2 := by
  decide +kernel

/-- A value of `f(β, x)` for the Poincaré sphere in `U(2)` at level `0`: one factor `2i` below. -/
theorem seifertWeightFunction_value (x : Fin 2 → ℂ) :
    seifertWeightFunction 0 ![2, 3, 5] ![-1, 1, 1] ![1, 0] x =
      Complex.exp (-(π * Complex.I) / 60) * Complex.exp (π * Complex.I * x 0) /
        (2 * Complex.I) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hH : seifertH ![2, 3, 5] ![-1, 1, 1] = 1 := by decide
  have hI : Complex.exp (π * Complex.I / 2) = Complex.I := by
    rw [show (π : ℂ) * Complex.I / 2 = π / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  norm_num [seifertWeightFunction, hH, h0, h1, Fin.prod_univ_succ, Complex.exp_neg, hI]
  rw [show 2 * (π : ℂ) * Complex.I / 2 * x 0 = π * Complex.I * x 0 by ring, two_mul]

/-- In `U(1)` it is a Gaussian wave, with no denominator. -/
theorem seifertWeightFunction_one {n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (β x : ℂ) :
    seifertWeightFunction k p q (fun _ : Fin 1 => β) (fun _ => x) =
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * β ^ 2) /
        (((k + 1) * ∏ m, p m : ℕ) : ℂ) + 2 * π * Complex.I * β * x / ((k + 1 : ℕ) : ℂ)) := by
  rw [seifertWeightFunction, Fin.prod_univ_one, show (Ioi (0 : Fin 1)) = ∅ from rfl, prod_empty,
    div_one, Fin.sum_univ_one, Fin.sum_univ_one, ← Complex.exp_add, Nat.cast_mul]
  congr 2
  ring

/-- The Weyl reflection of `U(2)` on both arguments changes the sign once for each power below. -/
theorem seifertWeightFunction_swap {n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (a b x y : ℂ) :
    seifertWeightFunction k p q ![b, a] ![y, x] =
      (-1) ^ n * seifertWeightFunction k p q ![a, b] ![x, y] := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hs : ∀ c : ℂ, Complex.exp (c * (b - a)) - Complex.exp (-(c * (b - a))) =
      -1 * (Complex.exp (c * (a - b)) - Complex.exp (-(c * (a - b)))) := fun c => by
    rw [← neg_sub a b, mul_neg, neg_neg]; ring
  have hz : ((-1 : ℂ) ^ ((n : ℤ) - 2))⁻¹ = (-1) ^ n := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, inv_div, div_eq_mul_inv, ← inv_pow, inv_neg_one]
    norm_num
  simp only [seifertWeightFunction, Fin.sum_univ_two, Fin.prod_univ_two, h0, h1, prod_singleton,
    prod_empty, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs,
    mul_zpow]
  rw [div_eq_mul_inv, mul_inv, hz, add_comm (b ^ 2), add_comm (b * y), div_eq_mul_inv]
  ring

/-- **The law of the page.**  A translation of `β` by `l P α`, `α` in the root lattice, is one of
`x` by `-l H α` and a phase. -/
theorem seifertWeightFunction_add_root {N n : ℕ} (k : ℕ) (hl : 0 < k + N) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hp : ∀ m, p m ≠ 0) (β x : Fin N → ℂ) (α : Fin N → ℤ) (hα : ∑ i, α i = 0) :
    seifertWeightFunction k p q
        (fun i => β i + ((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ) * α i) x =
      Complex.exp (2 * π * Complex.I * ((∏ m, p m : ℕ) : ℂ) * ∑ i, α i * x i) *
        seifertWeightFunction k p q β fun i =>
          x i - ((k + N : ℕ) : ℂ) * (seifertH p q : ℂ) * α i := by
  have hl' : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hP : ((∏ m, p m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  have hα' : ∑ i, (α i : ℂ) = 0 := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hα
  unfold seifertWeightFunction
  set l : ℂ := ((k + N : ℕ) : ℂ)
  set P : ℕ := ∏ m, p m
  -- the denominators
  have hden : ∀ i j, Complex.exp (π * Complex.I / l * (β i + l * P * α i - (β j + l * P * α j))) -
      Complex.exp (-(π * Complex.I / l * (β i + l * P * α i - (β j + l * P * α j)))) =
      Complex.exp (π * Complex.I * P * α i + π * Complex.I * P * α j) *
        (Complex.exp (π * Complex.I / l * (β i - β j)) -
          Complex.exp (-(π * Complex.I / l * (β i - β j)))) := fun i j => by
    rw [mul_sub (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(P * α j), ?_⟩
      field_simp
      push_cast
      ring
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(P * α i), ?_⟩
      field_simp
      push_cast
      ring
  have hprod : ∏ i : Fin N, ∏ j ∈ Ioi i,
      Complex.exp (π * Complex.I * P * α i + π * Complex.I * P * α j) ^ ((n : ℤ) - 2) = 1 := by
    simp only [prod_zpow, ← Complex.exp_sum]
    rw [FurtherTheory.sum_pairs_add, ← mul_sum, hα', mul_zero, mul_zero, Complex.exp_zero, one_zpow]
  simp only [hden, mul_zpow, prod_mul_distrib, hprod, one_mul]
  rw [← Complex.exp_add, ← Complex.exp_add, ← mul_div_assoc, ← Complex.exp_add]
  congr 1
  -- the numerators
  obtain ⟨t, ht⟩ : Even (∑ i, α i ^ 2) := by
    rw [← ZMod.intCast_eq_zero_iff_even]
    have : ∀ a : ZMod 2, a ^ 2 = a := by decide
    push_cast
    simp only [this]
    exact_mod_cast congrArg (Int.cast (R := ZMod 2)) hα
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(seifertH p q * ((k + N : ℕ) * P * t)), ?_⟩
  have htc : ∑ i, (α i : ℂ) ^ 2 = t + t := by exact_mod_cast congrArg (Int.cast (R := ℂ)) ht
  have h1 : ∑ i, (β i + l * P * α i) ^ 2 =
      ∑ i, β i ^ 2 + 2 * l * P * ∑ i, β i * α i + l ^ 2 * P ^ 2 * ∑ i, (α i : ℂ) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (β i + l * P * α i) * x i = ∑ i, β i * x i + l * P * ∑ i, α i * x i := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, β i * (x i - l * (seifertH p q : ℂ) * α i) =
      ∑ i, β i * x i - l * (seifertH p q : ℂ) * ∑ i, β i * α i := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, htc]
  push_cast
  rw [show ((k : ℂ) + N) = l by simp [l]]
  field_simp
  ring

/-- The summand of the first display is `(2i)^((n-2) D)` times the signed sum of the functions
`f(β, x)` at `x = -∑ w_m ρ / p_m`. -/
theorem seifertSurgerySummand_eq_f {N n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (β : Fin N → ℂ) :
    seifertSurgerySummand k p q β =
      ((2 * Complex.I) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) *
        ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
          seifertWeightFunction k p q β fun i =>
            -∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ)) / (p m : ℂ) :=
  FurtherTheory.seifertSurgerySummand_eq_sum_weightFunction k p q β

/-- A value of the summand: the sines are of `x / (l p_m)` above and of `x / l` below. -/
theorem seifertSurgerySummand_value :
    seifertSurgerySummand 0 ![2] ![0] (![1, 0] : Fin 2 → ℂ) = -(Real.sqrt 2 : ℂ) * Complex.I := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  norm_num [seifertSurgerySummand, seifertH, Fin.prod_univ_two, h0, h1, zpow_neg_one,
    Complex.sin_pi_div_two]
  rw [show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
    Real.sin_pi_div_four]
  push_cast
  ring

/-- One eigenvalue: the Gaussian of the weight. -/
theorem seifertSurgerySummand_one :
    seifertSurgerySummand 0 ![1] ![1] (fun _ : Fin 1 => (1 / 2 : ℂ)) =
      Complex.exp (-((π : ℂ) * Complex.I) / 4) := by
  norm_num [seifertSurgerySummand, seifertH]
  ring_nf

/-- Fibres with `p = 1` are no exceptional fibres: four of them leave the squared sine of the
difference, up to the constant, the density of the 3-sphere. -/
theorem seifertSurgerySummand_trivial_fibres :
    seifertSurgerySummand 0 (fun _ : Fin 4 => 1) 0 (![1 / 3, 0] : Fin 2 → ℂ) = 4 := by
  have hl : (Ioi (0 : Fin 2)) = {1} := by decide
  have hr : (Ioi (1 : Fin 2)) = ∅ := by decide
  norm_num [seifertSurgerySummand, seifertH, Fin.prod_univ_two, hl, hr]
  rw [show (π : ℂ) * (1 / 3) / 2 = ((π / 6 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
    Real.sin_pi_div_six]
  norm_num [mul_pow]

/-- The Weyl reflection of `U(2)` fixes the summand. -/
theorem seifertSurgerySummand_swap (k : ℕ) {n : ℕ} (p : Fin n → ℕ) (q : Fin n → ℤ) (x y : ℂ) :
    seifertSurgerySummand k p q ![y, x] = seifertSurgerySummand k p q ![x, y] := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hf : ∀ c : ℂ, Complex.sin (π * (y - x) / c) = -1 * Complex.sin (π * (x - y) / c) := by
    intro c
    rw [show π * (y - x) / c = -(π * (x - y) / c) by ring, Complex.sin_neg, neg_one_mul]
  simp only [seifertSurgerySummand, Fin.sum_univ_two, Fin.prod_univ_two, h0, h1, prod_singleton,
    prod_empty, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_comm (y ^ 2)]
  congr 1
  rw [hf, mul_zpow, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
  simp only [hf, mul_left_comm _ (-1 : ℂ), prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin]
  norm_num [mul_div_mul_left]

/-- The Weyl group fixes the summand in every rank. -/
theorem seifertSurgerySummand_weyl {N n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) :
    seifertSurgerySummand k p q (x ∘ σ) = seifertSurgerySummand k p q x :=
  FurtherTheory.seifertSurgerySummand_comp_perm k p q σ x

/-- At an even level and odd `P` the summand of `U(1)` has not the period `l P` at the integers, but
at the weights moved by `1/2`. -/
theorem seifertSurgerySummand_not_periodic :
    seifertSurgerySummand 0 ![1] ![1] (fun _ : Fin 1 => (0 : ℂ) + 1) ≠
      seifertSurgerySummand 0 ![1] ![1] (fun _ : Fin 1 => (0 : ℂ)) := by
  norm_num [seifertSurgerySummand, seifertH, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The walls are the congruences of two coordinates mod `l`. -/
theorem seifertWalls_iff {N l : ℕ} (hl : 0 < l) (β : Fin N → ℝ) :
    β ∈ seifertWalls N l ↔ ∃ i j, i ≠ j ∧ ∃ t : ℤ, β i - β j = (l : ℝ) * t :=
  FurtherTheory.mem_seifertWalls_iff hl β

/-- The walls of the copies `a + l s`, `0 ≤ s_i < P`, of the alcove in the extended range, with
their reflections and translations by `l P ℤ^N`, make up the same set for every `P ≥ 1`. -/
theorem seifertWalls_iff_extendedRange {N l P : ℕ} (hP : 0 < P) (β : Fin N → ℝ) :
    β ∈ seifertWalls N l ↔
      ∃ (w : Equiv.Perm (Fin N)) (s : Fin N → Fin P) (u : Fin N → ℤ) (a : Fin N → ℝ),
        (Monotone a ∧ ∀ i j, a j - a i ≤ (l : ℝ)) ∧
          (∃ i j, i < j ∧ (a i = a j ∨ a j - a i = (l : ℝ))) ∧
          ∀ i, β (w i) = a i + (l : ℝ) * ((s i : ℕ) : ℝ) + (l : ℝ) * (P : ℝ) * (u i : ℝ) := by
  have hP' : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  constructor
  · rintro ⟨w, t, a, ha, hw, h⟩
    refine ⟨w, fun i => ⟨(t i % P).toNat, ?_⟩, fun i => t i / P, a, ha, hw, fun i => ?_⟩
    · have := Int.emod_lt_of_pos (t i) (b := (P : ℤ)) (by exact_mod_cast hP)
      omega
    · have e : (((t i % P).toNat : ℕ) : ℝ) = ((t i % P : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg (t i) hP')
      have e' : (t i : ℝ) = ((t i % P : ℤ) : ℝ) + (P : ℝ) * ((t i / P : ℤ) : ℝ) := by
        exact_mod_cast (Int.emod_add_mul_ediv (t i) P).symm
      rw [h i, e', e]
      ring
  · rintro ⟨w, s, u, a, ha, hw, h⟩
    exact ⟨w, fun i => ((s i : ℕ) : ℤ) + P * u i, a, ha, hw, fun i => by
      rw [h i]
      push_cast
      ring⟩

/-- The walls are where the denominator of the summand vanishes. -/
theorem seifertWalls_iff_sin {N l : ℕ} (hl : 0 < l) (β : Fin N → ℝ) :
    β ∈ seifertWalls N l ↔ ∃ i j, i < j ∧ Real.sin (π * (β i - β j) / l) = 0 := by
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have key : ∀ i j, Real.sin (π * (β i - β j) / l) = 0 ↔ ∃ t : ℤ, β i - β j = (l : ℝ) * t := by
    intro i j
    rw [Real.sin_eq_zero_iff]
    refine exists_congr fun t => ⟨fun h => ?_, fun h => ?_⟩
    · field_simp at h
      linarith
    · rw [h]
      field_simp
  simp only [seifertWalls_iff hl, key]
  refine ⟨fun ⟨i, j, hij, t, h⟩ => ?_, fun ⟨i, j, hij, h⟩ => ⟨i, j, hij.ne, h⟩⟩
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact ⟨i, j, hij, t, h⟩
  · exact ⟨j, i, hij, -t, by push_cast; linarith⟩

/-- Walls of `U(2)` at `l = 2`: the lower wall of the alcove, its upper wall, and a reflected
translate; `(0, 1)`, in the alcove, and `(1/2, 7/2)` are on none, and `U(1)` has no walls. -/
theorem seifertWalls_examples :
    (![1 / 3, 1 / 3] : Fin 2 → ℝ) ∈ seifertWalls 2 2 ∧ (![0, 2] : Fin 2 → ℝ) ∈ seifertWalls 2 2 ∧
      (![9, -1] : Fin 2 → ℝ) ∈ seifertWalls 2 2 ∧ (![0, 1] : Fin 2 → ℝ) ∉ seifertWalls 2 2 ∧
      (![1 / 2, 7 / 2] : Fin 2 → ℝ) ∉ seifertWalls 2 2 ∧ seifertWalls 1 2 = ∅ := by
  have hodd : ∀ (x : Fin 2 → ℝ) (e : ℤ), x 0 - x 1 = 2 * (e : ℝ) + 1 →
      x ∉ seifertWalls 2 2 := by
    intro x e he h
    obtain ⟨i, j, hij, t, ht⟩ := (seifertWalls_iff two_pos x).1 h
    obtain ⟨u, hu⟩ : ∃ u : ℤ, 2 * (e : ℝ) + 1 = 2 * (u : ℝ) := by
      fin_cases i <;> fin_cases j <;> simp at hij ht
      · exact ⟨t, by linarith⟩
      · exact ⟨-t, by push_cast; linarith⟩
    have : ((2 * e + 1 : ℤ) : ℝ) = ((2 * u : ℤ) : ℝ) := by push_cast; exact hu
    have := Int.cast_inj.1 this
    omega
  refine ⟨(seifertWalls_iff two_pos _).2 ⟨0, 1, by decide, 0, by simp⟩,
    (seifertWalls_iff two_pos _).2 ⟨0, 1, by decide, -1, by norm_num⟩,
    (seifertWalls_iff two_pos _).2 ⟨0, 1, by decide, 5, by norm_num⟩,
    hodd _ (-1) (by norm_num), hodd _ (-2) (by norm_num), ?_⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun x h => ?_
  obtain ⟨i, j, hij, -⟩ := (seifertWalls_iff two_pos x).1 h
  exact hij (Subsingleton.elim i j)

open Classical in
/-- The sum, with its walls as congruences of the integers of the period. -/
theorem seifertSurgerySum_congruences {N n : ℕ} (k : ℕ) (hl : 0 < k + N) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (x : Fin N → ℂ) :
    seifertSurgerySum k p q x =
      ∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
          ∀ i j, i ≠ j → ¬ ((k + N : ℕ) : ℤ) ∣ ((m i : ℕ) : ℤ) - ((m j : ℕ) : ℤ),
        seifertWeightFunction k p q (fun i => ((m i : ℕ) : ℂ)) x := by
  rw [seifertSurgerySum]
  refine sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [mem_filter, mem_univ, true_and]
  have h := FurtherTheory.translate_mem_seifertWalls_iff hl (fun i => ((m i : ℕ) : ℤ)) 0
  simp only [Int.cast_natCast, add_zero] at h
  rw [h]
  simp only [not_exists, not_and]

/-- The walls are the differences in `l ℤ`, not only those in `l P ℤ`: with two fibres and `H = 0`,
where `f(n, 0) = 1`, half of the `64` weights of the period are left out; at `x = (1, 1)` each of
the others gives `-1`. -/
theorem seifertSurgerySum_walls :
    seifertSurgerySum 0 ![2, 2] ![1, -1] (0 : Fin 2 → ℂ) = 32 ∧
      seifertSurgerySum 0 ![2, 2] ![1, -1] (1 : Fin 2 → ℂ) = -32 := by
  classical
  have hH : seifertH ![2, 2] ![1, -1] = 0 := by decide
  have hcard : ((univ.filter fun r : Fin 2 → Fin ((0 + 2) * ∏ m, (![2, 2] : Fin 2 → ℕ) m) =>
      ∀ i j, i ≠ j → ¬ ((0 + 2 : ℕ) : ℤ) ∣ ((r i : ℕ) : ℤ) - ((r j : ℕ) : ℤ)).card) = 32 := by
    decide +kernel
  constructor
  · rw [seifertSurgerySum_congruences 0 two_pos, sum_congr rfl (g := fun _ => (1 : ℂ)), sum_const,
      hcard]
    · norm_num
    · intro m _
      simp [seifertWeightFunction, hH]
  · rw [seifertSurgerySum_congruences 0 two_pos, sum_congr rfl (g := fun _ => (-1 : ℂ)), sum_const,
      hcard]
    · norm_num
    · intro m hm
      have h := (mem_filter.1 hm).2 0 1 (by decide)
      obtain ⟨t, ht⟩ : ∃ t : ℤ, ((m 0 : ℕ) : ℤ) + ((m 1 : ℕ) : ℤ) = 2 * t + 1 :=
        ⟨(((m 0 : ℕ) : ℤ) + ((m 1 : ℕ) : ℤ)) / 2, by push_cast at h; omega⟩
      have htc : ((m 0 : ℕ) : ℂ) + ((m 1 : ℕ) : ℂ) = 2 * (t : ℂ) + 1 := by exact_mod_cast ht
      simp only [seifertWeightFunction, hH, Fin.sum_univ_two, Pi.one_apply, mul_one, htc]
      norm_num
      rw [← Complex.exp_pi_mul_I]
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨t, by ring⟩

/-- In `U(1)` there are no walls: the sum is that of the Gaussian waves over a period. -/
theorem seifertSurgerySum_one {n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (x : ℂ) :
    seifertSurgerySum k p q (fun _ : Fin 1 => x) = ∑ m ∈ range ((k + 1) * ∏ j, p j),
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (m : ℂ) ^ 2) /
        (((k + 1) * ∏ m, p m : ℕ) : ℂ) + 2 * π * Complex.I * m * x / ((k + 1 : ℕ) : ℂ)) := by
  classical
  rw [seifertSurgerySum_congruences k (by omega),
    filter_true_of_mem fun r _ i j h => absurd (Subsingleton.elim i j) h, Finset.sum_range,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin ((k + 1) * ∏ j, p j))).symm]
  exact sum_congr rfl fun m _ => seifertWeightFunction_one k p q (m : ℕ) x

open Classical in
/-- **The first display.**  The signed sum of the surgery sums at the points of the fibres is, with
its constants, the sum of the summand of the first display over the same weights, moved by `δ`. -/
theorem seifertSurgerySum_eq_firstDisplay {N n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (δ : ℂ) :
    Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
        (((k + N) * ∏ m, p m : ℕ) : ℂ)) *
        ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
          seifertSurgerySum k p q (fun i =>
            ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ) - (q m : ℂ) * δ) / (p m : ℂ)) =
      (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        ∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
            (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N),
          seifertSurgerySummand k p q fun i => ((m i : ℕ) : ℂ) + δ :=
  FurtherTheory.sum_seifertSurgerySum_eq_sum_summand k p q hp δ

/-- For every `H`, pairwise coprime orders and numerators prime to them, and the `δ` of the
statement, the signed sum of the `f(β, x)` has the period `l P` in each coordinate at the weights:
so the sum over the quotient does not depend on its representatives. -/
theorem seifertSurgerySum_translate {N n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hq : ∀ j, IsCoprime (q j) (p j : ℤ)) (m : Fin N → ℂ) (i : Fin N) (z : ℤ) :
    let δ : ℂ := ((((N : ℤ) - 1 + ((k : ℤ) + 1) * (seifertH p q * (∏ j, p j : ℕ))) % 2 : ℤ) : ℂ) / 2
    let F : (Fin N → ℂ) → ℂ := fun β => ∑ w : Fin n → Equiv.Perm (Fin N),
      (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertWeightFunction k p q β fun i =>
        ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ) - (q m : ℂ) * δ) / (p m : ℂ)
    F (Function.update m i ((z : ℂ) + (((k + N) * ∏ j, p j : ℕ) : ℂ))) =
      F (Function.update m i (z : ℂ)) := by
  intro δ F
  have hN : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨c, hc⟩ := FurtherTheory.SeifertSplitting.exists_fibreSum_eq (N := N) k p q hp δ
  obtain ⟨e, he⟩ := FurtherTheory.even_period_parity N k hN p q hp hcop hq
  have hupd : ∀ z : ℂ, (fun j => Function.update m i z j + δ) =
      Function.update (fun j => m j + δ) i (z + δ) := fun z => by
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [Function.update_of_ne h]
  refine (hc _).trans (Eq.trans ?_ (hc _).symm)
  rw [hupd, hupd, add_right_comm, FurtherTheory.seifertSurgerySummand_add_period k p q (by omega) hp
    (FurtherTheory.weightShift N k (seifertH p q * ((∏ j, p j : ℕ) : ℤ))),
    show seifertH p q * _ + _ = e + e from he, Even.neg_one_zpow ⟨e, rfl⟩, one_mul,
    show (FurtherTheory.weightShift N k (seifertH p q * ((∏ j, p j : ℕ) : ℤ)) : ℂ) / 2 = δ from rfl,
    add_sub_cancel_right,
    Complex.exp_eq_one_iff.2 ⟨-(seifertH p q * z), by push_cast; ring⟩, one_mul]

open Classical in
/-- The display before: the sum of the summand, with its phase, over the weights of the period off
the walls is `N!` times the sum over the chamber `F_l` and its translates `a + l t`, `0 ≤ t_i < P`,
of the product over the fibres of the alternating Weyl sums. -/
theorem sum_summand_eq_alcove {N n : ℕ} (k : ℕ) (hl : 0 < k + N) (p : Fin n → ℕ)
    (q r : Fin n → ℤ) (hp : ∀ j, p j ≠ 0) (c : ℤ) :
    Complex.exp (π * Complex.I / ((k + N : ℕ) : ℂ) * ((N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12) *
        ∑ m, (r m : ℂ) / (p m : ℂ)) *
        ∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
            (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N),
          seifertSurgerySummand k p q (fun i => ((m i : ℕ) : ℂ) +
            ((((N : ℤ) - 1 + ((k : ℤ) + 1) * c) % 2 : ℤ) : ℂ) / 2) =
      (N.factorial : ℂ) * ∑ᶠ a ∈ unitaryChamber N k (((k : ℤ) + 1) * c),
        ∑ t : Fin N → Fin (∏ j, p j),
          let β : Fin N → ℂ := fun i => (a i : ℂ) + ((k + N : ℕ) : ℂ) * ((t i : ℕ) : ℂ)
          let ρ : Fin N → ℂ := fun i => ((N : ℂ) - 1) / 2 - (i : ℕ)
          (∏ m, ∑ w : Equiv.Perm (Fin N), ((Equiv.Perm.sign w : ℤ) : ℂ) *
            Complex.exp (π * Complex.I / (((k + N : ℕ) : ℂ) * (p m : ℂ)) *
              (-(q m : ℂ) * ∑ i, β i ^ 2 - 2 * ∑ i, β i * ρ (w i) +
                (r m : ℂ) * ∑ i, ρ (w i) ^ 2))) /
            ∏ i, ∏ j ∈ Ioi i,
              Complex.sin (π * (β i - β j) / ((k + N : ℕ) : ℂ)) ^ ((n : ℤ) - 2) := by
  have hfin : (unitaryChamber N k (((k : ℤ) + 1) * c)).Finite := by
    rw [FurtherTheory.unitaryChamber_eq_image]
    exact (Set.toFinite _).image _
  have h := FurtherTheory.sum_summand_eq_sum_chamber k hl p q c
  rw [FurtherTheory.weightShift] at h
  rw [h, finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    mul_left_comm, mul_sum]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun t _ => FurtherTheory.seifertSurgerySummand_eq_weylSums k p q r hp _

/-- The constant for `U(2)` at level `0` on the 3-sphere. -/
theorem seifertSurgeryPrefactor_two :
    seifertSurgeryPrefactor 2 0 ![1] ![1] = Complex.I / (8 * (π : ℂ) ^ 2) := by
  have hH : seifertH ![1] ![1] = 1 := by decide
  norm_num [seifertSurgeryPrefactor, hH, seifertPhi_one.1]
  rw [show 2 * (π : ℂ) * Complex.I / 2 * (1 / 2) = (π : ℂ) / 2 * Complex.I by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  field_simp
  linear_combination -8 * Complex.I_sq

/-- The constant of the Poincaré sphere in `U(2)` at level `0`. -/
theorem seifertSurgeryPrefactor_poincare :
    seifertSurgeryPrefactor 2 0 ![2, 3, 5] ![-1, 1, 1] =
      -Complex.exp (-(181 * π * Complex.I) / 120) / (240 * (π : ℂ) ^ 2) := by
  have hH : seifertH ![2, 3, 5] ![-1, 1, 1] = 1 := by decide
  have hφ : seifertPhi ![2, 3, 5] ![-1, 1, 1] = 181 / 30 := by decide +kernel
  have hP : ∏ m, (![2, 3, 5] : Fin 3 → ℕ) m = 30 := by decide
  have hs : ((Real.sqrt ((30 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 30 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
  rw [seifertSurgeryPrefactor, hH, hφ, hP, hs,
    show (π : ℂ) * Complex.I * ((1 : ℤ).sign : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4 = π * Complex.I by
      norm_num,
    Complex.exp_pi_mul_I,
    show 2 * (π : ℂ) * Complex.I / ((0 + 2 : ℕ) : ℂ) *
      (-(((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) ^ 2 - 1)) * ((181 / 30 : ℚ) : ℂ) / 24) =
      -(181 * π * Complex.I) / 120 by push_cast; ring]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  norm_num [mul_pow]
  field_simp
  norm_num

/-- The constant for `U(N)` is the page's for `SU(N)`, with `d = N² - 1`, `y = N`, rank `N - 1` and
without the ratio of the volumes of its lattices, times that of `U(1)`, with `d = 1` and `y = 0`. -/
theorem seifertSurgeryPrefactor_eq_special_mul {n : ℕ} (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) :
    let l : ℂ := ((k + (N + 1) : ℕ) : ℂ)
    let d : ℂ := ((N + 1 : ℕ) : ℂ) ^ 2 - 1
    let y : ℂ := ((N + 1 : ℕ) : ℂ)
    seifertSurgeryPrefactor (N + 1) k p q =
      (-1) ^ ((N + 1) * N / 2) / (((N + 1).factorial : ℂ) * (2 * π * Complex.I) ^ N) /
          ((Real.sqrt ((∏ m, p m : ℕ) : ℝ) : ℂ)) ^ N *
        Complex.exp (π * Complex.I * d / 4 * ((seifertH p q).sign : ℂ) -
          π * Complex.I * d * y / (12 * l) * (seifertPhi p q : ℂ)) *
        seifertSurgeryPrefactor 1 (k + N) p q := by
  intro l d y
  have h1 : Complex.exp (π * Complex.I * ((seifertH p q).sign : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2 / 4) *
      Complex.exp (2 * π * Complex.I / ((k + (N + 1) : ℕ) : ℂ) * (-(((N + 1 : ℕ) : ℂ) *
        (((N + 1 : ℕ) : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) =
      Complex.exp (π * Complex.I * d / 4 * ((seifertH p q).sign : ℂ) -
        π * Complex.I * d * y / (12 * l) * (seifertPhi p q : ℂ)) *
      Complex.exp (π * Complex.I * ((seifertH p q).sign : ℂ) / 4) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [d, y, l]
    ring
  rw [seifertSurgeryPrefactor, seifertSurgeryPrefactor, mul_assoc _ (Complex.exp _), h1,
    Nat.add_sub_cancel]
  norm_num
  ring

/-- The 3-sphere at level `0` of `U(1)`, `L(2, 1)` and `L(3, 1)`, where the theory is trivial: the
constants of the statement times the sum are `1`. -/
theorem seifertSurgery_abelian :
    seifertSurgeryPrefactor 1 0 ![1] ![1] * (2 * π * Complex.I) *
        Complex.exp (-(π * Complex.I) / 4) *
          seifertSurgerySum 0 ![1] ![1] (fun _ : Fin 1 => -1 / 2) = 1 ∧
      seifertSurgeryPrefactor 1 0 ![2] ![1] * (2 * π * Complex.I) *
          seifertSurgerySum 0 ![2] ![1] (fun _ : Fin 1 => 0) = 1 ∧
      seifertSurgeryPrefactor 1 0 ![3] ![1] * (2 * π * Complex.I) *
        Complex.exp (-(π * Complex.I) / 12) *
          seifertSurgerySum 0 ![3] ![1] (fun _ : Fin 1 => -1 / 6) = 1 := by
  have hH : seifertH ![1] ![1] = 1 ∧ seifertH ![2] ![1] = 1 ∧ seifertH ![3] ![1] = 1 := by decide
  have hpre : ∀ P : ℕ, seifertH ![P] ![1] = 1 →
      seifertSurgeryPrefactor 1 0 ![P] ![1] * (2 * π * Complex.I) =
        Complex.exp (π * Complex.I / 4) / (Real.sqrt P : ℂ) := fun P h => by
    norm_num [seifertSurgeryPrefactor, h]
    field_simp [Real.pi_ne_zero]
  have hs : ∀ P : ℕ, P ≠ 0 → ((Real.sqrt P : ℝ) : ℂ) ^ 2 = P ∧ ((Real.sqrt P : ℝ) : ℂ) ≠ 0 :=
    fun P h => ⟨by rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg P)]; norm_num,
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hpre 1 hH.1, seifertSurgerySum_one, hH.1]
    norm_num
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  · rw [hpre 2 hH.2.1, seifertSurgerySum_one, hH.2.1]
    norm_num [sum_range_succ]
    rw [show -((π : ℂ) * Complex.I) / 2 = -((π : ℂ) / 2 * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I,
      show (π : ℂ) * Complex.I / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have h := (hs 2 two_ne_zero).2
    push_cast at h ⊢
    field_simp
    linear_combination -Complex.I_sq
  · rw [hpre 3 hH.2.2, seifertSurgerySum_one, hH.2.2]
    norm_num [sum_range_succ]
    have h := hs 3 three_ne_zero
    have hw : Complex.exp ((π : ℂ) * Complex.I / 6) = ((Real.sqrt 3 : ℂ) + Complex.I) / 2 := by
      rw [show (π : ℂ) * Complex.I / 6 = ((π / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
        Real.sin_pi_div_six]
      push_cast
      ring
    rw [show -((π : ℂ) * Complex.I) / 3 + -(2 * π * Complex.I * (1 / 6)) =
        -(π * Complex.I / 6 + π / 2 * Complex.I) by ring,
      show -((π : ℂ) * Complex.I * 4) / 3 + -(2 * π * Complex.I * 2 * (1 / 6)) =
        -(2 * π * Complex.I) by ring, div_mul_eq_mul_div, ← Complex.exp_add,
      show (π : ℂ) * Complex.I / 4 + -(π * Complex.I) / 12 = π * Complex.I / 6 by ring,
      Complex.exp_neg, Complex.exp_neg, Complex.exp_add, Complex.exp_two_pi_mul_I,
      Complex.exp_pi_div_two_mul_I, hw]
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h.1
    have h0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.2
    have hinv : (((Real.sqrt 3 : ℂ) + Complex.I) / 2 * Complex.I)⁻¹ =
        (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination (-(Real.sqrt 3 : ℂ) ^ 2 / 4 - 1 / 4 - (Real.sqrt 3 : ℂ) * Complex.I / 4) *
        Complex.I_sq + h3 / 4
    rw [hinv]
    field_simp
    linear_combination -(Real.sqrt 3 : ℂ) * Complex.I_sq - Complex.I * h3

/-- The 3-sphere at level `0` of `U(2)`: the constants of the statement times the signed sum of the
surgery sums at `x = ± (1/2, -1/2)` are `1`. -/
theorem seifertSurgery_sphere_two :
    seifertSurgeryPrefactor 2 0 ![1] ![1] * (2 * π * Complex.I / ((0 + 2 : ℕ) : ℂ)) ^ 2 *
        (seifertSurgerySum 0 ![1] ![1] ![1 / 2, -1 / 2] -
          seifertSurgerySum 0 ![1] ![1] ![-1 / 2, 1 / 2]) = 1 := by
  classical
  have hH : seifertH ![1] ![1] = 1 := by decide
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hI : Complex.exp (π * Complex.I / 2) = Complex.I := by
    rw [show (π : ℂ) * Complex.I / 2 = π / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  have hS : ∀ a b : ℂ, seifertSurgerySum 0 ![1] ![1] ![a, b] = 2 *
      (Complex.exp (π * Complex.I * a) - Complex.exp (π * Complex.I * b)) := fun a b => by
    rw [seifertSurgerySum_congruences 0 two_pos, Finset.sum_congr
      (s₂ := ({![⟨0, by decide⟩, ⟨1, by decide⟩], ![⟨1, by decide⟩, ⟨0, by decide⟩]} :
        Finset (Fin 2 → Fin ((0 + 2) * ∏ m, (![1] : Fin 1 → ℕ) m)))) ?_ (fun _ _ => rfl)]
    swap
    · ext r
      simp only [mem_filter, mem_univ, true_and]
      revert r
      decide
    rw [sum_insert (by decide), sum_singleton]
    norm_num [seifertWeightFunction, hH, h0, h1, Fin.prod_univ_two, Complex.exp_neg, hI, neg_div]
    rw [show 2 * (π : ℂ) * Complex.I / 2 * a = π * Complex.I * a by ring,
      show 2 * (π : ℂ) * Complex.I / 2 * b = π * Complex.I * b by ring]
    linear_combination (2 * Complex.exp (π * Complex.I * b) - 2 * Complex.exp (π * Complex.I * a)) *
      Complex.I_sq
  rw [seifertSurgeryPrefactor_two, hS, hS,
    show (π : ℂ) * Complex.I * (1 / 2) = π * Complex.I / 2 by ring,
    show (π : ℂ) * Complex.I * (-1 / 2) = -(π * Complex.I / 2) by ring, Complex.exp_neg, hI,
    Complex.inv_I]
  push_cast
  field_simp [Real.pi_ne_zero]
  rw [Complex.I_pow_four]
  norm_num

/-- **The Poincaré sphere** at level `0` of `U(2)`, where the theory is trivial: the constants of
the statement times the signed sum of the surgery sums are `1`. -/
theorem seifertSurgery_poincare_two :
    let x : (Fin 3 → Equiv.Perm (Fin 2)) → Fin 2 → ℂ := fun w i =>
      ∑ m, (1 / 2 - ((w m i : ℕ) : ℂ) - ((![-1, 1, 1] m : ℤ) : ℂ) / 2) / ((![2, 3, 5] m : ℕ) : ℂ)
    seifertSurgeryPrefactor 2 0 ![2, 3, 5] ![-1, 1, 1] * (π * Complex.I) ^ 2 *
        Complex.exp (-(π * Complex.I) / 120) *
          ∑ w : Fin 3 → Equiv.Perm (Fin 2), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
            seifertSurgerySum 0 ![2, 3, 5] ![-1, 1, 1] (x w) = 1 := by
  classical
  intro x
  have hH : seifertH ![2, 3, 5] ![-1, 1, 1] = 1 := by decide
  have hP : ∏ m, (![2, 3, 5] : Fin 3 → ℕ) m = 30 := by decide
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  -- the Gauss sums in both coordinates
  set g : ℤ → Fin 60 → ℂ := fun c m => Complex.exp (-(π * Complex.I * (((m : ℕ) : ℂ) + 1 / 2) ^ 2) /
    (60 : ℕ) + π * Complex.I * c * (((m : ℕ) : ℂ) + 1 / 2) / (60 : ℕ))
  have hT : ∀ c : ℤ, Odd c → ∑ m : Fin 2 → Fin 60, g c (m 0) * g (-c) (m 1) =
      -60 * Complex.I * Complex.exp (π * Complex.I * (c : ℂ) ^ 2 / 120) := by
    intro c hc
    have hs : ((Real.sqrt ((60 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 60 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
    have h := prod_univ_sum (fun _ : Fin 2 => (univ : Finset (Fin 60))) fun i => g (![c, -c] i)
    rw [Fin.prod_univ_two, Fintype.piFinset_univ] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hsum : ∀ c : ℤ, Odd c → ∑ m, g c m = _ := fun c hc =>
      (Finset.sum_range _).symm.trans
        (FurtherTheory.SeifertRankOne.sum_exp_sq_add_half (L := 60) (by decide) (by decide) hc)
    rw [← h, hsum c hc, hsum (-c) hc.neg, mul_mul_mul_comm, ← Complex.exp_add, ← pow_two (_ * _),
      mul_pow, SurgerySplitting.sq_dualLine (Or.inl rfl), hs, mul_comm]
    push_cast
    ring_nf
  -- the sixteen terms of the product of the four sines
  set a : (Fin 4 → ℤˣ) → ℤ := fun s => ∑ i, (s i : ℤ) * ![30, 15, 10, 6] i with ha
  have hterm : ∀ s : Fin 4 → ℤˣ, (((∏ i, s i : ℤˣ) : ℤ) : ℂ) *
      ∑ m : Fin 2 → Fin 60, g (a s) (m 0) * g (-a s) (m 1) =
        60 * Complex.I * Complex.exp (π * Complex.I / 120) := by
    intro s
    have hsq : ∀ s : Fin 4 → ℤˣ,
        a s ^ 2 % 240 = 61 + 60 * ((∏ i, s i : ℤˣ) : ℤ) ∧ a s % 2 = 1 := by decide
    obtain ⟨h2, h1⟩ := hsq s
    have hq : ((a s : ℤ) : ℂ) ^ 2 =
        240 * ((a s ^ 2 / 240 : ℤ) : ℂ) + (61 + 60 * (((∏ i, s i : ℤˣ) : ℤ) : ℂ)) := by
      have h := Int.mul_ediv_add_emod (a s ^ 2) 240
      rw [h2] at h
      exact_mod_cast h.symm
    rw [hT _ (Int.odd_iff.2 h1), hq]
    rcases Int.units_eq_one_or (∏ i, s i) with h | h <;> rw [h]
    · rw [show (π : ℂ) * Complex.I * (240 * ((a s ^ 2 / 240 : ℤ) : ℂ) +
          (61 + 60 * (((1 : ℤˣ) : ℤ) : ℂ))) / 120 = π * Complex.I / 120 + π * Complex.I +
            ((a s ^ 2 / 240 : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
      push_cast
      ring
    · rw [show (π : ℂ) * Complex.I * (240 * ((a s ^ 2 / 240 : ℤ) : ℂ) +
          (61 + 60 * (((-1 : ℤˣ) : ℤ) : ℂ))) / 120 = π * Complex.I / 120 +
            ((a s ^ 2 / 240 : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
      push_cast
      ring
  have hsin : ∀ u : ℂ, ∑ s : Fin 4 → ℤˣ, (((∏ i, s i : ℤˣ) : ℤ) : ℂ) *
      Complex.exp (π * Complex.I * a s * u / 60) = 16 * (Complex.sin (π * u / 2) *
        Complex.sin (π * u / 4) * Complex.sin (π * u / 6) * Complex.sin (π * u / 10)) := by
    intro u
    have e : ∀ z : ℂ, 2 * Complex.I * Complex.sin z =
        ∑ ε : ℤˣ, ((ε : ℤ) : ℂ) * Complex.exp (((ε : ℤ) : ℂ) * (z * Complex.I)) := fun z => by
      rw [UnitsInt.univ, sum_pair (by decide), Complex.sin]
      push_cast
      rw [one_mul, neg_one_mul, one_mul, neg_one_mul, neg_mul]
      linear_combination
        (Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) * Complex.I_sq
    have h := prod_univ_sum (fun _ : Fin 4 => (univ : Finset ℤˣ)) fun i ε =>
      ((ε : ℤ) : ℂ) * Complex.exp (((ε : ℤ) : ℂ) *
        ((π * ((![30, 15, 10, 6] i : ℤ) : ℂ) * u / 60) * Complex.I))
    simp only [← e, Fintype.piFinset_univ] at h
    rw [Fin.prod_univ_four] at h
    simp only [prod_mul_distrib, ← Complex.exp_sum] at h
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (h.symm.trans ?_)
    · rw [ha]
      push_cast
      congr 2
      rw [mul_sum, sum_mul, sum_div]
      exact sum_congr rfl fun i _ => by ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      rw [show (π : ℂ) * 30 * u / 60 = π * u / 2 by ring,
        show (π : ℂ) * 15 * u / 60 = π * u / 4 by ring,
        show (π : ℂ) * 10 * u / 60 = π * u / 6 by ring,
        show (π : ℂ) * 6 * u / 60 = π * u / 10 by ring]
      linear_combination (16 * (Complex.sin (π * u / 2) * Complex.sin (π * u / 4) *
        Complex.sin (π * u / 6) * Complex.sin (π * u / 10))) * Complex.I_pow_four
  -- the summand of the first display at level `0`, where the sine below is its own inverse
  set f : (Fin 2 → Fin 60) → ℂ := fun m => seifertSurgerySummand 0 ![2, 3, 5] ![-1, 1, 1]
    fun i => ((m i : ℕ) : ℂ) + 1 / 2 with hf
  have hsummand : ∀ m, f m = 8 * Complex.I *
      Complex.exp (-(π * Complex.I * ((((m 0 : ℕ) : ℂ) + 1 / 2) ^ 2 +
        (((m 1 : ℕ) : ℂ) + 1 / 2) ^ 2)) / 60) *
      (Complex.sin (π * (((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ)) / 2) *
        Complex.sin (π * (((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ)) / 4) *
        Complex.sin (π * (((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ)) / 6) *
        Complex.sin (π * (((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ)) / 10)) := by
    intro m
    set u : ℂ := ((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ) with hu
    have hs : (Complex.sin (π * u / 2))⁻¹ = Complex.sin (π * u / 2) := by
      have h : Complex.sin (π * u / 2) * Complex.cos (π * u / 2) = 0 := by
        have h := Complex.sin_two_mul (π * u / 2)
        rw [show 2 * ((π : ℂ) * u / 2) = (((m 0 : ℕ) : ℤ) - ((m 1 : ℕ) : ℤ) : ℤ) * π by
          rw [hu]; push_cast; ring, Complex.sin_int_mul_pi] at h
        linear_combination -h / 2
      rcases mul_eq_zero.1 h with h | h
      · rw [h, inv_zero]
      · refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_two, Complex.sin_sq, h]
        norm_num
    simp only [hf]
    rw [seifertSurgerySummand, hH, hP]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, h0, h1, prod_singleton, prod_empty, mul_one,
      Fin.prod_univ_three, add_sub_add_right_eq_sub]
    rw [← hu]
    norm_num [show (![2, 3, 5] : Fin 3 → ℕ) 2 = 5 from rfl]
    rw [div_eq_mul_inv _ (Complex.sin (π * u / 2)), hs]
    ring_nf
    rw [Complex.I_pow_three]
    ring
  have hwall : ∀ m ∈ (univ : Finset (Fin 2 → Fin 60)), f m ≠ 0 →
      (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls 2 (0 + 2) := fun m _ hm hw => hm (by
    obtain ⟨i, j, hij, hs⟩ := (seifertWalls_iff_sin two_pos _).1 hw
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    rw [hsummand, show Complex.sin (π * (((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ)) / 2) = 0 by
      exact_mod_cast congrArg Complex.ofReal hs]
    ring)
  have hS : ∑ m, f m = -480 * Complex.exp (π * Complex.I / 120) := by
    have e : ∀ m, f m = Complex.I / 2 * ∑ s : Fin 4 → ℤˣ,
        (((∏ i, s i : ℤˣ) : ℤ) : ℂ) * (g (a s) (m 0) * g (-a s) (m 1)) := fun m => by
      have hm : ∀ c : ℤ, g c (m 0) * g (-c) (m 1) = Complex.exp (-(π * Complex.I *
          ((((m 0 : ℕ) : ℂ) + 1 / 2) ^ 2 + (((m 1 : ℕ) : ℂ) + 1 / 2) ^ 2)) / 60) *
            Complex.exp (π * Complex.I * c * (((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ)) / 60) := by
        intro c
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [hm, mul_left_comm _ (Complex.exp (-(π * Complex.I *
        ((((m 0 : ℕ) : ℂ) + 1 / 2) ^ 2 + (((m 1 : ℕ) : ℂ) + 1 / 2) ^ 2)) / 60))]
      rw [← mul_sum, hsin, hsummand]
      ring
    rw [sum_congr rfl fun m _ => e m, ← mul_sum, sum_comm]
    simp only [← mul_sum, hterm, sum_const, card_univ]
    norm_num [Fintype.card_pi]
    linear_combination 480 * Complex.exp (π * Complex.I / 120) * Complex.I_sq
  -- the constants
  have hx : ∀ w : Fin 3 → Equiv.Perm (Fin 2), (fun i => ∑ m, ((((2 : ℕ) : ℂ) - 1) / 2 -
      ((w m i : ℕ) : ℂ) - ((![-1, 1, 1] m : ℤ) : ℂ) * (1 / 2)) / ((![2, 3, 5] m : ℕ) : ℂ)) = x w :=
    fun w => funext fun i => sum_congr rfl fun m _ => by norm_num [div_eq_mul_inv]
  have h := seifertSurgerySum_eq_firstDisplay (N := 2) 0 ![2, 3, 5] ![-1, 1, 1] (by decide) (1 / 2)
  have hK : (0 + 2) * ∏ m, (![2, 3, 5] : Fin 3 → ℕ) m = 60 := by decide
  rw [hK, hH, sum_filter_of_ne hwall, hS] at h
  simp only [hx] at h
  have he : Complex.exp (-(181 * π * Complex.I / 120)) * Complex.exp (π * Complex.I / 120) =
      Complex.I := by
    rw [← Complex.exp_add, show -(181 * (π : ℂ) * Complex.I / 120) + π * Complex.I / 120 =
      π / 2 * Complex.I - 2 * π * Complex.I by ring, Complex.exp_sub, Complex.exp_two_pi_mul_I,
      Complex.exp_pi_div_two_mul_I, div_one]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [mul_assoc, show -((π : ℂ) * Complex.I) / 120 =
    -(π * Complex.I * ((1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) * (1 / 2) ^ 2) / ((60 : ℕ) : ℂ) by
      push_cast; ring, h, seifertSurgeryPrefactor_poincare]
  norm_num
  field_simp
  linear_combination 480 * Complex.I ^ 3 * he + 480 * Complex.I_pow_four

/-- The partition function of the surgery formula and the surgery sum, with its constants, agree on
the 3-sphere as the star with the one chain `[1]`, in `U(1)` at level `0`. -/
theorem seifertSurgery_eq_plumbing :
    (∀ hΓ hdet c hc, (unitaryVacuumEntry 1 0 : ℂ) *
        unitaryPlumbingValue 1 0 (twoPoints 0 1) hΓ hdet c hc =
        seifertSurgeryPrefactor 1 0 ![1] ![1] * (2 * π * Complex.I) *
          Complex.exp (-(π * Complex.I) / 4) *
            seifertSurgerySum 0 ![1] ![1] (fun _ : Fin 1 => -1 / 2)) ∧
      ∃ h : ∀ j : Fin 1, IsSurgeryChain (![(1 : ℤ)] j) (![(1 : ℤ)] j) (![[(1 : ℤ)]] j),
        seifertStar 0 h = twoPoints 0 1 := by
  have hc : ∀ j : Fin 1, IsSurgeryChain (![(1 : ℤ)] j) (![(1 : ℤ)] j) (![[(1 : ℤ)]] j) := by
    intro j
    fin_cases j
    refine ⟨by simp [Prod.ext_iff], fun t ht hta h => ?_, by norm_num [Plumbing.chainPair]⟩
    rcases List.suffix_cons_iff.1 ht with rfl | ht
    · exact absurd rfl hta
    · exact absurd (List.suffix_nil.1 ht) h
  refine ⟨fun hΓ hdet c hc => ?_, hc, ?_⟩
  · rw [seifertSurgery_abelian.1, show unitaryVacuumEntry 1 0 = 1 by simp [unitaryVacuumEntry],
      Complex.ofReal_one, one_mul]
    exact unitaryPlumbingValue_hopf 1 0 one_pos (-1) 1 (Or.inr rfl) (Or.inl rfl) hΓ hdet c hc
  · have hg : (seifertStar 0 hc).graph = (twoPoints 0 1).graph := by
      ext u v
      change ((u : Fin 2) ≠ v ∧ (_ ∨ _)) ↔ (u : Fin 2) ≠ v
      revert u v
      decide
    have hw : (seifertStar 0 hc).weight = (twoPoints 0 1).weight := by
      funext u
      revert u
      change ∀ u : Fin 2, _
      intro u; fin_cases u <;> rfl
    have key : ∀ Γ Δ : Plumbing.Graph 2, Γ.graph = Δ.graph → Γ.weight = Δ.weight → Γ = Δ := by
      rintro ⟨g, w⟩ ⟨g', w'⟩ rfl rfl
      rfl
    exact key _ _ hg hw

/-- In rank one: the constant `1` has the term `1` at the origin, and `1 / β`, with a pole there,
`πi`. -/
theorem seifertResidueTerms_rank_one :
    seifertResidueTerms (fun _ : Fin 1 → ℂ => 1) {0} = 1 ∧
      seifertResidueTerms (fun β : Fin 1 → ℂ => 1 / β 0) {0} = π * Complex.I := by
  constructor
  · have h := ChernSimons.two_pi_I_mul_residue_expKernel (g := fun _ => 1) (δ := 0) (a := 0) 0
      (by simp) analyticAt_const
    simpa [seifertResidueTerms, iteratedResidue] using h
  · have h := FurtherTheory.residue_odd_div_expKernel (F := fun w => 1 / w)
      ((analyticAt_const.meromorphicAt).div analyticAt_id.meromorphicAt) fun w => by rw [div_neg]
    have h1 := TopologicalRecursion.residue_div_sub (g := fun _ => 1) (a := 0) analyticAt_const
    simp only [sub_zero] at h1
    rw [h1, mul_one] at h
    simpa [seifertResidueTerms, iteratedResidue] using h

open Filter Topology in
/-- **Off the walls** the residue term of `f(β, x)` at a weight is its value there, and the limit
that the page names is that value over `(2πi)^r`. -/
theorem seifertResidueTerms_off_walls {N n : ℕ} (k : ℕ) (hl : 0 < k + N) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (x : Fin N → ℂ) (m : Fin N → ℤ)
    (hm : (fun i => (m i : ℝ)) ∉ seifertWalls N (k + N)) :
    seifertResidueTerms (fun β => seifertWeightFunction k p q β x) {fun i => (m i : ℂ)} =
        seifertWeightFunction k p q (fun i => (m i : ℂ)) x ∧
      Tendsto (fun β : Fin N → ℂ => (∏ i, (β i - (m i : ℂ))) * (seifertWeightFunction k p q β x /
          ∏ i, (1 - Complex.exp (-(2 * π * Complex.I) * β i))))
        (𝓝[{β | ∀ i, β i ≠ (m i : ℂ)}] fun i => (m i : ℂ))
        (𝓝 (seifertWeightFunction k p q (fun i => (m i : ℂ)) x / (2 * π * Complex.I) ^ N)) := by
  have hf := FurtherTheory.analyticAt_seifertWeightFunction hl p q x hm
  rw [seifertResidueTerms, sum_singleton]
  exact ⟨FurtherTheory.two_pi_I_pow_mul_iteratedResidue m hf,
    FurtherTheory.tendsto_prod_sub_mul_div_expKernel m hf.continuousAt⟩

open Classical in
/-- So the surgery sum is the sum of the residue terms at the weights of the period off the walls.
-/
theorem seifertSurgerySum_eq_residueTerms {N n : ℕ} (k : ℕ) (hl : 0 < k + N) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (x : Fin N → ℂ) :
    seifertSurgerySum k p q x = seifertResidueTerms (fun β => seifertWeightFunction k p q β x)
      ((univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
        (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N)).image fun m i => ((m i : ℕ) : ℂ)) := by
  rw [seifertSurgerySum, seifertResidueTerms, sum_image fun a _ b _ h => funext fun i => Fin.ext (by
    exact_mod_cast congrFun h i), mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have h := (seifertResidueTerms_off_walls k hl p q x (fun i => ((m i : ℕ) : ℤ))
    (by simpa using (mem_filter.1 hm).2)).1
  rw [seifertResidueTerms, sum_singleton] at h
  exact_mod_cast h.symm

/-- **On a wall** the order of the variables matters: at the origin the term of the Poincaré sphere
in `U(2)` at level `0` is `-1`, with `β_2` first it would be `1`. -/
theorem seifertResidueTerms_wall :
    seifertResidueTerms (fun β : Fin 2 → ℂ =>
        seifertWeightFunction 0 ![2, 3, 5] ![-1, 1, 1] β 0) {0} = -1 ∧
      seifertResidueTerms (fun β : Fin 2 → ℂ =>
        seifertWeightFunction 0 ![2, 3, 5] ![-1, 1, 1] ![β 1, β 0] 0) {0} = 1 := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hH : seifertH ![2, 3, 5] ![-1, 1, 1] = 1 := by decide
  have hf : ∀ β : Fin 2 → ℂ, seifertWeightFunction 0 ![2, 3, 5] ![-1, 1, 1] β 0 =
      Complex.exp (-(π * Complex.I) / 60 * (β 0 ^ 2 + β 1 ^ 2)) /
        (Complex.exp (π * Complex.I / 2 * (β 0 - β 1)) -
          Complex.exp (-(π * Complex.I / 2 * (β 0 - β 1)))) := fun β => by
    norm_num [seifertWeightFunction, hH, h0, h1, Fin.prod_univ_succ]
    congr 2
    ring
  have hI : (π * Complex.I / 2 : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rw [seifertResidueTerms, sum_singleton]
    simp only [hf, Fin.prod_univ_two]
    refine (FurtherTheory.two_pi_I_sq_mul_residue_residue_diagonal _ hI).trans ?_
    field_simp
  · have e : ∀ β : Fin 2 → ℂ, seifertWeightFunction 0 ![2, 3, 5] ![-1, 1, 1] ![β 1, β 0] 0 =
        Complex.exp (-(π * Complex.I) / 60 * (β 0 ^ 2 + β 1 ^ 2)) /
          (Complex.exp (-(π * Complex.I / 2) * (β 0 - β 1)) -
            Complex.exp (-(-(π * Complex.I / 2) * (β 0 - β 1)))) := fun β => by
      rw [hf]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      congr 2 <;> ring_nf
    rw [seifertResidueTerms, sum_singleton]
    simp only [e, Fin.prod_univ_two]
    refine (FurtherTheory.two_pi_I_sq_mul_residue_residue_diagonal _ (neg_ne_zero.2 hI)).trans ?_
    field_simp

open Filter Topology in
/-- On the wall the limit that the page names is infinite: `∏ β_i h` is unbounded along `(2w, w)` at
the origin for the Poincaré sphere in `U(2)` at level `0`.  So the residue terms are no such limits,
but residues in one variable after another. -/
theorem seifertResidue_limit_diverges :
    Tendsto (fun w : ℂ => ‖2 * w * w *
      (seifertWeightFunction 0 ![2, 3, 5] ![-1, 1, 1] ![2 * w, w] 0 /
        ((1 - Complex.exp (-(2 * π * Complex.I) * (2 * w))) *
          (1 - Complex.exp (-(2 * π * Complex.I) * w))))‖) (𝓝[≠] 0) atTop := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hH : seifertH ![2, 3, 5] ![-1, 1, 1] = 1 := by decide
  set G : ℂ → ℂ := fun w => Complex.exp (-(π * Complex.I * (5 * w ^ 2)) / 60) with hG
  set D : ℂ → ℂ := fun w =>
    Complex.exp (π * Complex.I / 2 * w) - Complex.exp (-(π * Complex.I / 2 * w)) with hD
  have hf : ∀ w, seifertWeightFunction 0 ![2, 3, 5] ![-1, 1, 1] ![2 * w, w] 0 = G w / D w := by
    intro w
    have e : 2 * w - w = w := by ring
    norm_num [seifertWeightFunction, hH, h0, h1, Fin.prod_univ_succ, e, hG, hD]
    congr 2
    ring
  -- the simple poles of the denominator
  have hpole : ∀ a : ℂ, a ≠ 0 →
      Tendsto (fun w : ℂ => w / (1 - Complex.exp (a * w))) (𝓝[≠] 0) (𝓝 (-a)⁻¹) := by
    intro a ha
    have hd : HasDerivAt (fun w : ℂ => 1 - Complex.exp (a * w)) (-a) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul a).cexp).const_sub 1
    refine ((hd.tendsto_slope_zero).inv₀ (neg_ne_zero.2 ha)).congr' ?_
    filter_upwards with w
    simp [div_eq_mul_inv, mul_comm]
  have hA := hpole (-(4 * π * Complex.I)) (by simp [Real.pi_ne_zero])
  have hB := hpole (-(2 * π * Complex.I)) (by simp [Real.pi_ne_zero])
  have hGc : Tendsto G (𝓝[≠] 0) (𝓝 1) := by
    have h := (Continuous.tendsto (by rw [hG]; fun_prop : Continuous G) 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa [hG] using h
  have hDd : HasDerivAt D (π * Complex.I) 0 := by
    have h : ∀ b : ℂ, HasDerivAt (fun w : ℂ => Complex.exp (b * w)) b 0 := fun b => by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).cexp
    have := (h (π * Complex.I / 2)).fun_sub (h (-(π * Complex.I / 2)))
    simpa [hD] using this
  have hD0 : Tendsto (fun w : ℂ => ‖D w‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hDd.continuousAt.tendsto.norm).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      simpa [hD] using this
    · filter_upwards [hDd.eventually_ne (c := 0) (by simp [Real.pi_ne_zero])] with w hw
      exact norm_pos_iff.2 hw
  have hC := (((tendsto_const_nhds (x := (2 : ℂ))).mul (hA.mul hB)).mul hGc).norm
  refine (hC.pos_mul_atTop (norm_pos_iff.2 (by simp [Real.pi_ne_zero]))
    (tendsto_inv_nhdsGT_zero.comp hD0)).congr' ?_
  filter_upwards with w
  rw [hf, Function.comp_apply, ← norm_inv, ← norm_mul,
    show -(2 * π * Complex.I) * (2 * w) = -(4 * π * Complex.I) * w by ring]
  congr 1
  field_simp

open Classical in
/-- **The order of the variables is harmless** for the signed sum of the `f(β, x)`: taken in the
order `β_{σ 1}, β_{σ 2}, …`, the residue terms at all weights of the period on the walls are the
same. -/
theorem seifertResidueTerms_order {N n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (δ : ℂ) (σ : Equiv.Perm (Fin N)) :
    let F : (Fin N → ℂ) → ℂ := fun β => ∑ w : Fin n → Equiv.Perm (Fin N),
      (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertWeightFunction k p q β fun i =>
        ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ) - (q m : ℂ) * δ) / (p m : ℂ)
    let M : Finset (Fin N → ℂ) := (univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
      (fun i => ((m i : ℕ) : ℝ)) ∈ seifertWalls N (k + N)).image fun m i => ((m i : ℕ) : ℂ)
    seifertResidueTerms (fun β => F (β ∘ σ.symm)) (M.image fun a => a ∘ σ) =
      seifertResidueTerms F M := by
  intro F M
  obtain ⟨c, hc⟩ := FurtherTheory.SeifertSplitting.exists_fibreSum_eq (N := N) k p q hp δ
  have hF : (fun β => F (β ∘ σ.symm)) = F := funext fun β =>
    (hc _).trans (Eq.trans (congrArg _ (FurtherTheory.seifertSurgerySummand_comp_perm k p q σ.symm
      fun i => β i + δ)) (hc _).symm)
  have hwall : ∀ (τ : Equiv.Perm (Fin N)) (m : Fin N → ℝ), m ∈ seifertWalls N (k + N) →
      m ∘ τ ∈ seifertWalls N (k + N) := fun τ m ⟨w, t, a, ha, hw, h⟩ =>
    ⟨w.trans τ.symm, t, a, ha, hw, fun i => by simpa using h i⟩
  have hM : (M.image fun a => a ∘ σ) = M := by
    ext a
    simp only [M, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨m ∘ σ, hwall σ _ hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨_, ⟨m ∘ σ.symm, hwall σ.symm _ hm, rfl⟩, funext fun i => by simp⟩
  rw [hF, hM]

/-- **The identity of the page for `SU(2)`.** -/
theorem seifertResidueTerms_identity {n : ℕ} (k : ℕ) (hn : 2 ≤ n) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) :
    let l : ℕ := k + 2
    let s : ℂ := ((seifertH p q).sign : ℂ)
    let F : (Fin 1 → ℂ) → ℂ := fun β => ∑ w : Fin n → Equiv.Perm (Fin 2),
      (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
        seifertWeightFunction k p q ![β 0 / 2, -β 0 / 2] fun i =>
          ∑ m, (1 / 2 - ((w m i : ℕ) : ℂ)) / (p m : ℂ)
    ∑ m ∈ (range (2 * l * ∏ m, p m)).filter fun m => ¬ l ∣ m, F (fun _ => s * m) =
      (∑ t ∈ range (seifertH p q).natAbs,
        rotatedContourIntegral (Complex.exp (-(π * Complex.I * s) / 4)) fun β =>
          F β * Complex.exp (-(2 * π * Complex.I) * t * β 0)) -
        seifertResidueTerms F
          (((range (2 * l * ∏ m, p m)).filter fun m => l ∣ m).image fun (m : ℕ) _ => s * m) := by
  intro l s F
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 2 := ⟨n - 2, by omega⟩
  have hF : ∀ β : Fin 1 → ℂ, F β = FurtherTheory.fibreSum k p q 0 ![β 0 / 2, -β 0 / 2] := by
    intro β
    refine sum_congr rfl fun w _ => congrArg _ (congrArg _ (funext fun i => ?_))
    refine sum_congr rfl fun m _ => ?_
    norm_num
  have hF' : F = fun β => FurtherTheory.fibreSum k p q 0 ![β 0 / 2, -β 0 / 2] := funext hF
  clear_value F
  subst hF'
  rw [eq_sub_iff_add_eq]
  exact FurtherTheory.SeifertRankOne.sum_fibreSum_two_add_residueTerms rfl k p q hp hH

/-- **The identity of the page** for `H = ± 1` in every rank: the signed sum of the surgery sums is
the integral over the lines through `-1/2` less the residue terms, in one coordinate after another.
-/
theorem seifertSurgerySum_eq_integral_sub_residueTerms {N n : ℕ} (k : ℕ) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ m, p m ≠ 0)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) (hq : ∀ j, IsCoprime (q j) (p j : ℤ))
    (hH : seifertH p q = 1 ∨ seifertH p q = -1) :
    let l : ℕ := k + N
    let P : ℕ := ∏ m, p m
    let H : ℤ := seifertH p q
    let ω : ℂ := Complex.exp (-(π * Complex.I * (H : ℂ)) / 4)
    let x : (Fin n → Equiv.Perm (Fin N)) → Fin N → ℂ := fun w i => ∑ m, (((N : ℂ) - 1) / 2 -
      ((w m i : ℕ) : ℂ) - (q m : ℂ) * ((((N + 1 + (k + 1) * P) % 2 : ℕ) : ℂ) / 2)) / (p m : ℂ)
    let F : (Fin N → ℂ) → ℂ := fun β => ∑ w : Fin n → Equiv.Perm (Fin N),
      (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertWeightFunction k p q β (x w)
    let W : Finset ℤ := Ico (min 0 (H * ((l * P : ℕ) : ℤ))) (max 0 (H * ((l * P : ℕ) : ℤ)))
    ∑ w : Fin n → Equiv.Perm (Fin N),
        (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) * seifertSurgerySum k p q (x w) =
      (rotatedContourIntegral ω fun β : Fin N → ℂ => F fun i => β i - 1 / 2) -
        ∑ j : Fin N, ∑ m ∈ (Fintype.piFinset fun _ : Fin j => W).filter fun m =>
            ∀ i i', i ≠ i' → ¬ (l : ℤ) ∣ m i - m i',
          rotatedContourIntegral ω fun u : Fin (N - (j + 1)) → ℂ =>
            let β : Fin N → ℂ := fun i =>
              if h : i < j then (m ⟨i, h⟩ : ℂ)
              else if h : j < i then u ⟨i - (j + 1), by omega⟩ - 1 / 2 else 0
            seifertResidueTerms (fun z : Fin 1 → ℂ => F (Function.update β j (z 0)))
              ((W.filter fun z => ∃ i, (l : ℤ) ∣ z - m i).image (fun (z : ℤ) _ => (z : ℂ)) ∪
                (Ioi j ×ˢ Ioo 0 P).image fun y _ => β y.1 + (H : ℂ) * (l : ℂ) * (y.2 : ℂ)) := by
  intro l P H ω x F W
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 2 := ⟨n - 2, by omega⟩
  have hδ : (FurtherTheory.weightShift N k (∏ m, p m : ℕ) : ℂ) / 2 =
      (((N + 1 + (k + 1) * P) % 2 : ℕ) : ℂ) / 2 := by
    rw [show FurtherTheory.weightShift N k (P : ℤ) = ((N + 1 + (k + 1) * P) % 2 : ℕ) by
      rw [FurtherTheory.weightShift, ← Int.add_mul_emod_self_left _ 2 1]
      push_cast
      ring_nf, Int.cast_natCast]
  have h := FurtherTheory.SeifertSplitting.sum_seifertSurgerySum_eq_integral_sub_residueTerms rfl k
    p q (by omega) hp hH (FurtherTheory.even_weightShift_add_pairs hN k p q hp hcop hq hH)
  rw [hδ] at h
  exact h

/-- On the line of direction `1` the contour integral is the integral over `ℝ^N`. -/
theorem rotatedContourIntegral_real {N : ℕ} (F : (Fin N → ℂ) → ℂ) :
    rotatedContourIntegral 1 F = ∫ u : Fin N → ℝ, F fun i => (u i : ℂ) := by
  simp [rotatedContourIntegral]

/-- An integral over one variable. -/
theorem integral_fin_one (f : ℝ → ℂ) : ∫ u : Fin 1 → ℝ, f (u 0) = ∫ x, f x :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' f

/-- The orientation matters: reversing the line changes the sign of a Gaussian integral. -/
theorem rotatedContourIntegral_reversed :
    rotatedContourIntegral (N := 1) (-1) (fun z => Complex.exp (-(z 0) ^ 2)) =
      -((Real.sqrt π : ℝ) : ℂ) := by
  rw [rotatedContourIntegral, pow_one, neg_one_mul, neg_inj]
  refine (integral_fin_one fun x : ℝ => Complex.exp (-((-1 : ℂ) * (x : ℂ)) ^ 2)).trans ?_
  have e : ∀ x : ℝ, Complex.exp (-((-1 : ℂ) * (x : ℂ)) ^ 2) =
      ((Real.exp (-1 * x ^ 2) : ℝ) : ℂ) := fun x => by
    push_cast; ring_nf
  simp only [e, integral_complex_ofReal, integral_gaussian, div_one]

/-- The page's line from `(-1+i)∞` to `(1-i)∞`, parametrised by `t ↦ t (1 - i)`, is the direction
`exp (-iπ/4)`, and a quarter turn clockwise of it is the direction `exp (iπ/4)` reversed. -/
theorem rotatedContourIntegral_page_line (F : (Fin 1 → ℂ) → ℂ) :
    rotatedContourIntegral (Complex.exp (-(π * Complex.I) / 4)) F =
        (1 - Complex.I) * ∫ t : ℝ, F (fun _ => (t : ℂ) * (1 - Complex.I)) ∧
      Complex.exp (-(π * Complex.I) / 4) * -Complex.I = -Complex.exp (π * Complex.I / 4) := by
  set d : ℝ := Real.sqrt 2 / 2 with hd
  have hd0 : 0 < d := by positivity
  have he : ∀ s : ℝ, Complex.exp (((s * (π / 4) : ℝ) : ℂ) * Complex.I) =
      (Real.cos (s * (π / 4)) : ℂ) + (Real.sin (s * (π / 4)) : ℂ) * Complex.I := fun s => by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h1 : Complex.exp (-(π * Complex.I) / 4) = (d : ℂ) * (1 - Complex.I) := by
    rw [show -(π * Complex.I) / 4 = (((-1) * (π / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring, he,
      neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, hd]
    push_cast; ring
  have h2 : Complex.exp (π * Complex.I / 4) = (d : ℂ) * (1 + Complex.I) := by
    rw [show π * Complex.I / 4 = (((1) * (π / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring, he,
      one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four, hd]
    push_cast; ring
  refine ⟨?_, by rw [h1, h2]; linear_combination (d : ℂ) * Complex.I_sq⟩
  rw [rotatedContourIntegral, pow_one, h1]
  rw [show (fun u : Fin 1 → ℝ => F fun i => (d : ℂ) * (1 - Complex.I) * (u i : ℂ)) =
    fun u : Fin 1 → ℝ => (fun t : ℝ => F fun _ => ((d * t : ℝ) : ℂ) * (1 - Complex.I)) (u 0) from
    funext fun u => congrArg F (funext fun i => by rw [Subsingleton.elim i 0]; push_cast; ring),
    integral_fin_one (fun t : ℝ => F fun _ => ((d * t : ℝ) : ℂ) * (1 - Complex.I)),
    Measure.integral_comp_mul_left (fun t : ℝ => F fun _ => (t : ℂ) * (1 - Complex.I)) d,
    abs_of_pos (inv_pos.2 hd0), Complex.real_smul, Complex.ofReal_inv]
  field_simp [(Complex.ofReal_ne_zero.2 hd0.ne' : (d : ℂ) ≠ 0)]

/-- The page's identity of the sum and the integrals over `t` for `U(1)` at level `0` and `H = -2`:
it holds with the contour oriented by increasing real part. -/
theorem seifertSurgerySum_eq_integrals :
    seifertSurgerySum 0 ![1] ![-2] (0 : Fin 1 → ℂ) =
      ∑ t ∈ ({0, 1} : Finset ℕ), rotatedContourIntegral (N := 1) (Complex.exp (π * Complex.I / 4))
        fun β => seifertWeightFunction 0 ![1] ![-2] β 0 *
          Complex.exp (-(2 * π * Complex.I) * (t : ℂ) * β 0) := by
  have hH : seifertH ![1] ![-2] = -2 := by decide
  set ω := Complex.exp (π * Complex.I / 4) with hω
  have hω2 : ω ^ 2 = Complex.I := by
    rw [hω, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (π * Complex.I / 4) = (π : ℂ) / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hI : ∀ t : ℕ, rotatedContourIntegral (N := 1) ω (fun z =>
      seifertWeightFunction 0 ![1] ![-2] z 0 * Complex.exp (-(2 * π * Complex.I) * (t : ℂ) * z 0)) =
      ω * ((1 / 2 : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((π : ℂ) / 2 * Complex.I) * (t : ℂ) ^ 2)) := by
    intro t
    have e : ∀ u : Fin 1 → ℝ, seifertWeightFunction 0 ![1] ![-2] (fun i => ω * (u i : ℂ)) 0 *
        Complex.exp (-(2 * π * Complex.I) * (t : ℂ) * (ω * (u 0 : ℂ))) =
        Complex.exp (((-(2 * π) : ℝ) : ℂ) * (u 0 : ℂ) ^ 2 +
          -(2 * π * Complex.I) * (t : ℂ) * ω * (u 0 : ℂ) + 0) := by
      intro u
      rw [seifertWeightFunction, hH, Fin.sum_univ_one, Fin.sum_univ_one, Fin.prod_univ_one,
        Fin.prod_univ_one, show (Ioi (0 : Fin 1)) = ∅ from rfl, prod_empty, div_one, Pi.zero_apply,
        mul_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.exp_add]
      congr 1
      simp only [Matrix.cons_val_fin_one, Nat.cast_one, mul_one, zero_add, div_one]
      push_cast
      linear_combination (2 * (π : ℂ) * Complex.I * (u 0 : ℂ) ^ 2) * hω2 +
        2 * (π : ℂ) * (u 0 : ℂ) ^ 2 * Complex.I_sq
    rw [rotatedContourIntegral, pow_one]
    congr 1
    simp only [e]
    rw [integral_fin_one fun x : ℝ => Complex.exp (((-(2 * π) : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        -(2 * π * Complex.I) * (t : ℂ) * ω * (x : ℂ) + 0),
      integral_cexp_quadratic (by rw [Complex.ofReal_re]; linarith [Real.pi_pos])]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    congr 1
    · congr 1
      push_cast
      field_simp
    · congr 1
      push_cast
      field_simp
      linear_combination (4 * (π : ℂ) * (t : ℂ) ^ 2 * Complex.I ^ 2) * hω2 +
        4 * (π : ℂ) * Complex.I * (t : ℂ) ^ 2 * Complex.I_sq
  have hs : (1 / 2 : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show Real.sqrt 2 / 2 = Real.sqrt (1 / 2) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        field_simp
        norm_num,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
    norm_num
  have hone : seifertSurgerySum 0 ![1] ![-2] (0 : Fin 1 → ℂ) = 1 := by
    refine (seifertSurgerySum_one 0 ![1] ![-2] 0).trans ?_
    norm_num
  rw [hone]
  rw [sum_insert (by decide), sum_singleton, hI, hI, hs]
  norm_num [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hω, show (π : ℂ) * Complex.I / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (Complex.I ^ 2 / 4 - 1 / 4) * h2 + Complex.I_sq / 2

/-- The exponential of a quadratic and a linear form in two variables on the square of the contour
of the page for positive `H`, for any width. -/
theorem rotatedContourIntegral_gaussian_pair {t : ℝ} (ht : 0 < t) (a : ℝ) :
    rotatedContourIntegral (N := 2) (Complex.exp (-(π * Complex.I) / 4)) (fun x =>
        Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * t) +
          π * Complex.I * a * (x 0 - x 1))) =
      -2 * Complex.I * t * Complex.exp (π * Complex.I * (a : ℂ) ^ 2 * t) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  set ω := Complex.exp (-(π * Complex.I) / 4) with hω
  have h2 : ω ^ 2 = -Complex.I := by
    rw [hω, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (-(π * Complex.I) / 4) =
      -((π : ℂ) / 2 * Complex.I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  set b : ℂ := ((-π / (2 * t) : ℝ) : ℂ) with hb
  have hbre : b.re < 0 := by
    rw [hb, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity)
  set c : ℂ := π * Complex.I * a * ω with hc
  have e : ∀ u : Fin 2 → ℝ,
      Complex.exp (-(π * Complex.I * ((ω * (u 0 : ℂ)) ^ 2 + (ω * (u 1 : ℂ)) ^ 2)) / (2 * t) +
        π * Complex.I * a * (ω * (u 0 : ℂ) - ω * (u 1 : ℂ))) =
      ∏ i, Complex.exp (b * (u i : ℂ) ^ 2 + ![c, -c] i * (u i : ℂ) + 0) := by
    intro u
    rw [Fin.prod_univ_two, ← Complex.exp_add]
    congr 1
    simp only [hb, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_pow, h2]
    push_cast
    field_simp
    linear_combination (π : ℂ) * ((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) * Complex.I_sq
  rw [rotatedContourIntegral]
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) =>
    Complex.exp (b * (x : ℂ) ^ 2 + ![c, -c] i * (x : ℂ) + 0)), Fin.prod_univ_two,
    integral_cexp_quadratic hbre, integral_cexp_quadratic hbre, h2,
    mul_mul_mul_comm, ← sq, ← Complex.exp_add, ← Complex.cpow_nat_mul]
  norm_num
  rw [hb, hc]
  push_cast
  field_simp
  ring_nf
  simp only [h2, Complex.I_sq]
  ring_nf

/-- The exponential of a quadratic and a linear form in two variables on the square of the contour
of the page for positive `H`. -/
theorem rotatedContourIntegral_page_gaussian (P : ℕ) (hP : 0 < P) (a : ℝ) :
    rotatedContourIntegral (N := 2) (Complex.exp (-(π * Complex.I) / 4)) (fun x =>
        Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * P) +
          π * Complex.I * a * (x 0 - x 1))) =
      -2 * Complex.I * P * Complex.exp (π * Complex.I * (a : ℂ) ^ 2 * P) := by
  have h := rotatedContourIntegral_gaussian_pair (t := P) (Nat.cast_pos.2 hP) a
  rwa [Complex.ofReal_natCast] at h

/-- The direction of the line through the origin on which the Gaussian decays, by increasing real
part: `exp (-iπ/4)` for `H > 0` and `exp (iπ/4)` for `H < 0`. -/
noncomputable def decayLine {n : ℕ} (p : Fin n → ℕ) (q : Fin n → ℤ) : ℂ :=
  Complex.exp (-(π * Complex.I * ((seifertH p q).sign : ℂ)) / 4)

/-- Its square, which fixes the line. -/
theorem _root_.Supplements.decayLine_sq {n : ℕ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    (hH : seifertH p q ≠ 0) : decayLine p q ^ 2 = -Complex.I * ((seifertH p q).sign : ℂ) := by
  rw [decayLine, ← Complex.exp_nat_mul]
  rcases lt_or_gt_of_ne hH with h | h
  · rw [Int.sign_eq_neg_one_of_neg h,
      show ((2 : ℕ) : ℂ) * (-(π * Complex.I * ((-1 : ℤ) : ℂ)) / 4) = (π : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    simp
  · rw [Int.sign_eq_one_of_pos h,
      show ((2 : ℕ) : ℂ) * (-(π * Complex.I * ((1 : ℤ) : ℂ)) / 4) = -((π : ℂ) / 2 * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp

/-- The direction of the contour of the page: `exp (-iπ/4)` for `H > 0`, and turned clockwise by
`π/2` for `H < 0`. -/
noncomputable def _root_.Supplements.pageLine {n : ℕ} (p : Fin n → ℕ) (q : Fin n → ℤ) : ℂ :=
  if 0 < seifertH p q then Complex.exp (-(π * Complex.I) / 4)
  else -Complex.I * Complex.exp (-(π * Complex.I) / 4)

open Supplements (pageLine)

/-- It is the line on which the Gaussian decays, for `H < 0` run by decreasing real part. -/
theorem _root_.Supplements.pageLine_eq {n : ℕ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    (hH : seifertH p q ≠ 0) : pageLine p q = (seifertH p q).sign * decayLine p q := by
  rcases lt_or_gt_of_ne hH with h | h
  · rw [pageLine, if_neg (not_lt.2 h.le), decayLine, Int.sign_eq_neg_one_of_neg h,
      show -(π * Complex.I * ((-1 : ℤ) : ℂ)) / 4 = -(π * Complex.I) / 4 + π / 2 * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    push_cast
    ring
  · rw [pageLine, if_pos h, decayLine, Int.sign_eq_one_of_pos h]
    simp

/-- **The contour of the page** gives, for `H < 0`, `(-1)^N` times the value of the same line run by
increasing real part. -/
theorem seifertTrivialContribution_page {n : ℕ} (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hH : seifertH p q ≠ 0) : seifertTrivialContribution N k p q (pageLine p q) =
      (seifertH p q).sign ^ N * seifertTrivialContribution N k p q (decayLine p q) := by
  rw [Supplements.pageLine_eq hH]
  rcases lt_or_gt_of_ne hH with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.cast_neg, Int.cast_one, neg_one_mul,
      seifertTrivialContribution, FurtherTheory.rotatedContourIntegral_neg, mul_left_comm,
      seifertTrivialContribution]
  · rw [Int.sign_eq_one_of_pos h, Int.cast_one, one_mul, one_pow, one_mul]

/-- In even rank the two agree. -/
theorem _root_.Supplements.seifertTrivialContribution_of_even {N n : ℕ} (hN : Even N) (k : ℕ)
    {p : Fin n → ℕ} {q : Fin n → ℤ} (hH : seifertH p q ≠ 0) :
    seifertTrivialContribution N k p q (pageLine p q) =
      seifertTrivialContribution N k p q (decayLine p q) := by
  rw [seifertTrivialContribution_page N k p q hH]
  rcases lt_or_gt_of_ne hH with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.cast_neg, Int.cast_one, hN.neg_one_pow, one_mul]
  · rw [Int.sign_eq_one_of_pos h, Int.cast_one, one_pow, one_mul]

/-- The identity of the sum and the integrals over `t` for `U(1)` at level `0` and `H = -2`: with the
contour of the page it needs the sign of `H`. -/
theorem _root_.Supplements.seifertSurgerySum_eq_sign_integrals :
    seifertSurgerySum 0 ![1] ![-2] (0 : Fin 1 → ℂ) = (seifertH ![1] ![-2]).sign *
      ∑ t ∈ ({0, 1} : Finset ℕ), rotatedContourIntegral (N := 1) (pageLine ![1] ![-2])
        fun β => seifertWeightFunction 0 ![1] ![-2] β 0 *
          Complex.exp (-(2 * π * Complex.I) * (t : ℂ) * β 0) := by
  have hs : (seifertH ![1] ![-2]).sign = -1 := by decide
  have h : pageLine ![1] ![-2] = -Complex.exp (π * Complex.I / 4) := by
    rw [Supplements.pageLine_eq (by decide), decayLine, hs]
    simp
  rw [seifertSurgerySum_eq_integrals, h, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [FurtherTheory.rotatedContourIntegral_neg, hs]
  simp

/-- **The direction.**  Only the direction of the line counts. -/
theorem seifertTrivialContribution_smul {n : ℕ} (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (ω : ℂ)
    {c : ℝ} (hc : 0 < c) :
    seifertTrivialContribution N k p q (c * ω) = seifertTrivialContribution N k p q ω := by
  have h : ∀ F : (Fin N → ℂ) → ℂ,
      rotatedContourIntegral (c * ω) F = rotatedContourIntegral ω F := fun F => by
    have hc' : (c : ℂ) ^ N ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hc.ne')
    have e : ∫ u : Fin N → ℝ, F (fun i => c * ω * (u i : ℂ)) =
        ∫ u : Fin N → ℝ, F fun i => ω * ((c • u) i : ℂ) :=
      congrArg _ (funext fun u => congrArg F (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring))
    rw [rotatedContourIntegral, e, Measure.integral_comp_smul_of_nonneg volume
      (fun v : Fin N → ℝ => F fun i => ω * (v i : ℂ)) c (hR := hc.le), rotatedContourIntegral,
      Module.finrank_fin_fun, Complex.real_smul, mul_pow]
    push_cast
    field_simp
  rw [seifertTrivialContribution, h, seifertTrivialContribution]

/-- **The mirror image.**  A change of the orientation, with the conjugate line, is complex
conjugation. -/
theorem seifertTrivialContribution_mirror {n : ℕ} (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (ω : ℂ) : seifertTrivialContribution N k p (-q) ((starRingEnd ℂ) ω) =
      (starRingEnd ℂ) (seifertTrivialContribution N k p q ω) :=
  FurtherTheory.seifertTrivialContribution_neg k p q ω

/-- In `U(1)` the contribution is `1 / √(l |H|)`. -/
theorem seifertTrivialContribution_one {n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) :
    seifertTrivialContribution 1 k p q (decayLine p q) =
      ((1 / Real.sqrt ((k + 1 : ℕ) * |(seifertH p q : ℝ)|) : ℝ) : ℂ) := by
  set H := seifertH p q with hHdef
  set P : ℕ := ∏ m, p m with hP
  set ω : ℂ := Complex.exp (-(π * Complex.I * (H.sign : ℂ)) / 4) with hω
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (prod_ne_zero_iff.2 fun m _ => hp m))
  have hl0 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos k)
  have hH0 : (0 : ℝ) < |(H : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hH)
  have hs : (H.sign : ℝ) * H = |(H : ℝ)| := by
    rw [← Int.cast_abs, ← Int.sign_mul_self_eq_abs, Int.cast_mul]
  have hω2 : ω ^ 2 = -(H.sign : ℂ) * Complex.I := by
    rw [hω, ← Complex.exp_nat_mul]
    rcases lt_or_gt_of_ne hH with h | h
    · rw [Int.sign_eq_neg_one_of_neg h,
        show ((2 : ℕ) : ℂ) * (-(π * Complex.I * ((-1 : ℤ) : ℂ)) / 4) = (π : ℂ) / 2 * Complex.I by
          push_cast; ring, Complex.exp_pi_div_two_mul_I]
      push_cast; ring
    · rw [Int.sign_eq_one_of_pos h,
        show ((2 : ℕ) : ℂ) * (-(π * Complex.I * ((1 : ℤ) : ℂ)) / 4) = -((π : ℂ) / 2 * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      push_cast; ring
  have hint : rotatedContourIntegral (N := 1) ω (seifertSurgerySummand k p q) =
      ω * (Real.sqrt ((k + 1 : ℕ) * P / |(H : ℝ)|) : ℂ) := by
    have e : ∀ u : Fin 1 → ℝ, seifertSurgerySummand k p q (fun i => ω * (u i : ℂ)) =
        ((Real.exp (-(π * |(H : ℝ)| / ((k + 1 : ℕ) * P)) * u 0 ^ 2) : ℝ) : ℂ) := fun u => by
      rw [seifertSurgerySummand, Fin.prod_univ_one, show (Ioi (0 : Fin 1)) = ∅ from rfl, prod_empty,
        mul_one, Fin.sum_univ_one, mul_pow, hω2, ← hHdef, ← hP, Complex.ofReal_exp]
      congr 1
      have hs' : (H.sign : ℂ) * H = ((|(H : ℝ)| : ℝ) : ℂ) := by
        exact_mod_cast congrArg ((↑) : ℝ → ℂ) hs
      push_cast
      rw [← hs']
      linear_combination (π * (H : ℂ) * (H.sign : ℂ) * (u 0 : ℂ) ^ 2 / ((k + 1) * P)) * Complex.I_sq
    rw [rotatedContourIntegral, pow_one]
    simp only [e]
    rw [integral_fin_one fun x : ℝ =>
      ((Real.exp (-(π * |(H : ℝ)| / ((k + 1 : ℕ) * P)) * x ^ 2) : ℝ) : ℂ),
      integral_complex_ofReal, integral_gaussian]
    congr 3
    field_simp
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hpre : Complex.exp (π * Complex.I * (H.sign : ℂ) / 4) = ω⁻¹ := by
    rw [hω, ← Complex.exp_neg]; congr 1; ring
  rw [decayLine, FurtherTheory.seifertTrivialContribution_eq_summand k p q hp, ← hHdef, ← hω, hint,
    seifertSurgeryPrefactor, ← hHdef, ← hP]
  have h1 : (Real.sqrt ((k + 1 : ℕ) * P / |(H : ℝ)|) : ℝ) =
      (k + 1 : ℕ) * Real.sqrt P * (1 / Real.sqrt ((k + 1 : ℕ) * |(H : ℝ)|)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hl0.le, Real.sqrt_mul hl0.le]
    have := Real.mul_self_sqrt hl0.le
    have h2 : Real.sqrt (k + 1 : ℕ) ≠ 0 := (Real.sqrt_pos.2 hl0).ne'
    have h3 : Real.sqrt |(H : ℝ)| ≠ 0 := (Real.sqrt_pos.2 hH0).ne'
    field_simp
    rw [sq, this]
  rw [h1]
  have hsP : (Real.sqrt P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hP0).ne'
  have hl' : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  norm_num
  rw [hpre]
  field_simp

/-- The coordinates of that direction. -/
theorem decayLine_eq {n : ℕ} (p : Fin n → ℕ) (q : Fin n → ℤ) (hH : seifertH p q ≠ 0) :
    decayLine p q = (Real.sqrt 2 / 2 : ℝ) * (1 - (seifertH p q).sign * Complex.I) := by
  have hc : Complex.cos (π / 4) = (Real.sqrt 2 / 2 : ℝ) := by
    rw [← Real.cos_pi_div_four, Complex.ofReal_cos]; push_cast; rfl
  have hs : Complex.sin (π / 4) = (Real.sqrt 2 / 2 : ℝ) := by
    rw [← Real.sin_pi_div_four, Complex.ofReal_sin]; push_cast; rfl
  rw [decayLine, show -(π * Complex.I * ((seifertH p q).sign : ℂ)) / 4 =
    (-(seifertH p q).sign * (π / 4) : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  rcases lt_or_gt_of_ne hH with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    push_cast
    rw [neg_neg, one_mul, hc, hs]
    push_cast
    ring
  · rw [Int.sign_eq_one_of_pos h]
    push_cast
    rw [neg_one_mul, Complex.cos_neg, Complex.sin_neg, hc, hs]
    push_cast
    ring

/-- In `U(1)` the value is the same for every direction with positive real part in which the
Gaussian decays. -/
theorem seifertTrivialContribution_one_of_decay {n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) {ω : ℂ} (hre : 0 < ω.re)
    (hω : 0 < (Complex.I * (seifertH p q : ℂ) * ω ^ 2).re) :
    seifertTrivialContribution 1 k p q ω =
      ((1 / Real.sqrt ((k + 1 : ℕ) * |(seifertH p q : ℝ)|) : ℝ) : ℂ) := by
  rw [← seifertTrivialContribution_one k p q hp hH]
  have h₀ := decayLine_eq p q hH
  set H := seifertH p q with hHdef
  set P : ℕ := ∏ m, p m with hP
  set ω₀ := decayLine p q
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (prod_ne_zero_iff.2 fun m _ => hp m))
  have hH0 : (0 : ℝ) < |(H : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hH)
  set r : ℝ := π * |(H : ℝ)| / ((k + 1 : ℕ) * P) with hr
  have hr0 : 0 < r := by positivity
  have hs2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsquare : Complex.I * H * ω₀ ^ 2 = (|(H : ℝ)| : ℝ) := by
    have h1 : (H.sign : ℂ) * H = (|(H : ℝ)| : ℝ) := by
      rw [← Int.cast_abs, ← Int.sign_mul_self_eq_abs]; push_cast; ring
    have h2 : (H.sign : ℂ) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne hH with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
      · rw [Int.sign_eq_one_of_pos h]; norm_num
    rw [h₀, mul_pow, hs2, ← h1]
    linear_combination (-(H : ℂ) * H.sign + Complex.I * H / 2 * H.sign ^ 2) * Complex.I_sq -
      Complex.I * H / 2 * h2
  have hint : ∀ z : ℂ, 0 < z.re → 0 < (z ^ 2).re →
      rotatedContourIntegral (N := 1) (z * ω₀) (seifertSurgerySummand k p q) =
        ω₀ * (Real.sqrt (π / r) : ℝ) := fun z hz hz2 => by
    have e : ∀ u : Fin 1 → ℝ, seifertSurgerySummand k p q (fun i => z * ω₀ * (u i : ℂ)) =
        Complex.exp (-(r * z ^ 2) * (u 0 : ℂ) ^ 2) := fun u => by
      rw [seifertSurgerySummand, Fin.prod_univ_one, show (Ioi (0 : Fin 1)) = ∅ from rfl, prod_empty,
        mul_one, Fin.sum_univ_one, ← hHdef, ← hP]
      congr 1
      rw [hr]
      push_cast
      rw [← hsquare]
      ring
    have hb : 0 < ((r : ℂ) * z ^ 2).re := by
      rw [Complex.re_ofReal_mul]
      positivity
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hroot : 0 < ((Real.sqrt (π / r) : ℝ) / z : ℂ).re := by
      rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
      have := Complex.normSq_pos.2 hz0
      positivity
    have hsq := Complex.sq_cpow_two_inv hroot
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [rotatedContourIntegral, pow_one]
    simp only [e]
    rw [integral_fin_one fun x : ℝ => Complex.exp (-(r * z ^ 2) * (x : ℂ) ^ 2),
      integral_gaussian_complex hb, show (π / (r * z ^ 2) : ℂ) = ((π / r : ℝ) : ℂ) / z ^ 2 by
        push_cast; rw [div_div], one_div, hsq]
    field_simp
  obtain ⟨z, hz, hz2, rfl⟩ : ∃ z : ℂ, 0 < z.re ∧ 0 < (z ^ 2).re ∧ ω = z * ω₀ := by
    have hω0 : ω₀ ≠ 0 := Complex.exp_ne_zero _
    have hz2 : 0 < ((ω / ω₀) ^ 2).re := by
      rw [show Complex.I * (H : ℂ) * ω ^ 2 = ((|(H : ℝ)| : ℝ) : ℂ) * (ω / ω₀) ^ 2 by
        rw [← hsquare]; field_simp, Complex.re_ofReal_mul] at hω
      exact pos_of_mul_pos_right hω hH0.le
    refine ⟨ω / ω₀, ?_, hz2, (div_mul_cancel₀ _ hω0).symm⟩
    generalize hz : ω / ω₀ = z at hz2 ⊢
    rw [← div_mul_cancel₀ ω hω0, hz, h₀] at hre
    rw [mul_left_comm, Complex.re_ofReal_mul, Complex.mul_re] at hre
    have h1 := pos_of_mul_pos_right hre (by positivity)
    rw [sq, Complex.mul_re] at hz2
    rcases lt_or_gt_of_ne hH with h | h
    · rw [Int.sign_eq_neg_one_of_neg h] at h1
      norm_num at h1
      nlinarith
    · rw [Int.sign_eq_one_of_pos h] at h1
      norm_num at h1
      nlinarith
  have h1 := hint 1 (by simp) (by simp)
  rw [one_mul] at h1
  rw [FurtherTheory.seifertTrivialContribution_eq_summand k p q hp,
    FurtherTheory.seifertTrivialContribution_eq_summand k p q hp, h1, hint z hz hz2]

/-- In `U(1)` at level `0` the 3-sphere has the value `1`, as `X(1/1)` and as `X(1/(-1))`. -/
theorem seifertTrivialContribution_sphere :
    seifertTrivialContribution 1 0 ![1] ![1] (Complex.exp (-(π * Complex.I) / 4)) = 1 ∧
      seifertTrivialContribution 1 0 ![1] ![-1] (Complex.exp (π * Complex.I / 4)) = 1 := by
  have h : ∀ s : ℤ, seifertH ![1] ![s] = s := fun s => by simp [seifertH]
  have h1 := seifertTrivialContribution_one 0 ![1] ![1] (by simp) (by simp [h])
  have h2 := seifertTrivialContribution_one 0 ![1] ![-1] (by simp) (by simp [h])
  rw [decayLine, h] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **The contour of the page** is the one that the sign of `H` fixes: with no direction given, the
contribution in `U(1)` is `1 / √(l |H|)` for either sign. -/
theorem seifertTrivialContribution_contour {n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) :
    seifertTrivialContribution 1 k p q =
      ((1 / Real.sqrt ((k + 1 : ℕ) * |(seifertH p q : ℝ)|) : ℝ) : ℂ) :=
  seifertTrivialContribution_one k p q hp hH

/-- By the contour of the page, whose line runs backwards there, `X(1/(-1))` has the value `-1`. -/
theorem _root_.Supplements.seifertTrivialContribution_sphere_page :
    seifertTrivialContribution 1 0 ![1] ![-1] (pageLine ![1] ![-1]) = -1 := by
  rw [seifertTrivialContribution_page 1 0 ![1] ![-1] (by decide),
    seifertTrivialContribution_one 0 ![1] ![-1] (by simp) (by decide)]
  simp [seifertH]

/-- In `U(1)`, where there are no residue terms, the contribution of the 3-sphere is its partition
function at every level, in both presentations. -/
theorem seifertTrivialContribution_sphere_vacuum (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    seifertTrivialContribution 1 k ![1] ![s] (decayLine ![1] ![s]) =
      (unitaryVacuumEntry 1 k : ℂ) := by
  have hH : seifertH ![1] ![s] = s := by simp [seifertH]
  have hv : unitaryVacuumEntry 1 k = 1 / Real.sqrt (k + 1 : ℕ) := by
    rw [unitaryVacuumEntry, Fin.prod_univ_one, show (Ioi (0 : Fin 1)) = ∅ from rfl, prod_empty,
      mul_one, Nat.cast_one, neg_div, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow,
      one_div]
  rw [seifertTrivialContribution_one k _ _ (by simp) (by omega), hH, hv]
  rcases hs with rfl | rfl <;> simp

/-- **One term of the whole.**  In `U(1)`, where there are no residue terms, the constants times the
surgery sum, with its weights moved by `d / 2`, are the contribution times a sum of phases over the
`|H|` reducible connections `t`: it is the part of `t = 0`. -/
theorem seifertTrivialContribution_abelian {n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) (d : ℤ)
    (hd : Even (seifertH p q * (d + ((k + 1) * ∏ m, p m : ℕ)))) :
    let H : ℂ := (seifertH p q : ℂ)
    let P : ℂ := ((∏ m, p m : ℕ) : ℂ)
    let L : ℂ := (((k + 1) * ∏ m, p m : ℕ) : ℂ)
    seifertSurgeryPrefactor 1 k p q * (2 * π * Complex.I / ((k + 1 : ℕ) : ℂ)) *
        (Complex.exp (-(π * Complex.I * H * ((d : ℂ) / 2) ^ 2) / L) *
          seifertSurgerySum k p q (fun _ : Fin 1 => -(H * ((d : ℂ) / 2)) / P)) =
      seifertTrivialContribution 1 k p q (decayLine p q) * ∑ t ∈ range (seifertH p q).natAbs,
        Complex.exp (π * Complex.I * ((t : ℂ) ^ 2 * L / H + t * d)) := by
  intro H P L
  have hsum : ∀ x : ℂ, seifertSurgerySum k p q (fun _ : Fin 1 => x) =
      ∑ m ∈ range ((k + 1) * ∏ m, p m),
        seifertWeightFunction k p q (fun _ : Fin 1 => (m : ℂ)) (fun _ => x) := fun x => by
    rw [seifertSurgerySum_one]
    exact sum_congr rfl fun m _ => (seifertWeightFunction_one k p q m x).symm
  have htriv : seifertTrivialContribution 1 k p q (decayLine p q) =
      seifertSurgeryPrefactor 1 k p q * (2 * π * Complex.I / ((k + 1 : ℕ) : ℂ)) *
        rotatedContourIntegral (Complex.exp (-(π * Complex.I * ((seifertH p q).sign : ℂ)) / 4))
          fun β : Fin 1 → ℂ => seifertWeightFunction k p q β 0 := by
    rw [seifertTrivialContribution, pow_one, decayLine]
    refine congrArg _ (congrArg _ (funext fun β => ?_))
    have hone : ∀ σ : Equiv.Perm (Fin 1), Equiv.Perm.sign σ = 1 := by decide
    rw [Fintype.sum_unique, prod_eq_one fun m _ => by rw [hone]; simp, one_mul]
    congr 1
    funext i
    rw [Pi.zero_apply]
    exact sum_eq_zero fun m _ => by simp
  rw [hsum, FurtherTheory.SeifertRankOne.sum_seifertWeightFunction_one_eq_mul_sum_phases k p q hp
    hH hd, htriv, ← mul_assoc]
  rfl

/-- The integral term of `U(2)` at level `0` on the 3-sphere, with a fibre of order `1` or `2`, is
all of the invariant. -/
theorem seifertTrivialContribution_two :
    seifertTrivialContribution 2 0 ![1] ![1] (Complex.exp (-(π * Complex.I) / 4)) = 1 ∧
      seifertTrivialContribution 2 0 ![2] ![1] (Complex.exp (-(π * Complex.I) / 4)) = 1 := by
  have hI : ∀ (P : ℕ) (hP : 0 < P) (a b : ℝ), a = 1 / (2 * P) - 1 / 2 →
      b = 1 / (2 * P) + 1 / 2 →
      rotatedContourIntegral (N := 2) (Complex.exp (-(π * Complex.I) / 4))
          (seifertSurgerySummand 0 ![P] ![1]) =
        -2 * P * (Complex.exp (π * Complex.I * (a : ℂ) ^ 2 * P) -
          Complex.exp (π * Complex.I * (b : ℂ) ^ 2 * P)) := by
    intro P hP a b ha hb
    have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
    set G : ℝ → (Fin 2 → ℂ) → ℂ := fun a x =>
      Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * P) +
        π * Complex.I * a * (x 0 - x 1)) with hG
    have e : seifertSurgerySummand 0 ![P] ![1] = fun x : Fin 2 → ℂ =>
        -(Complex.I / 2) * (G a x + G (-a) x - G b x - G (-b) x) := by
      funext x
      have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
      have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
      have hH : seifertH ![P] ![1] = 1 := by simp [seifertH, Nat.div_self hP]
      have he : ∀ s : ℝ, G s x = Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * P)) *
          (Complex.cos (π * s * (x 0 - x 1)) + Complex.sin (π * s * (x 0 - x 1)) * Complex.I) :=
        fun s => by
          simp only [hG]
          rw [Complex.exp_add, ← Complex.exp_mul_I]
          ring_nf
      simp only [he, Complex.ofReal_neg, mul_neg, neg_mul, Complex.cos_neg, Complex.sin_neg]
      norm_num [seifertSurgerySummand, hH, Fin.sum_univ_two, Fin.prod_univ_two, h0, h1]
      rw [show (π : ℂ) * (a : ℂ) * (x 0 - x 1) =
          π * (x 0 - x 1) / (2 * P) - π * (x 0 - x 1) / 2 by rw [ha]; push_cast; field_simp,
        show (π : ℂ) * (b : ℂ) * (x 0 - x 1) =
          π * (x 0 - x 1) / (2 * P) + π * (x 0 - x 1) / 2 by rw [hb]; push_cast; field_simp,
        Complex.cos_sub, Complex.cos_add]
      ring_nf
    have hi : ∀ s : ℝ, Integrable fun u : Fin 2 → ℝ =>
        G s fun i => Complex.exp (-(π * Complex.I) / 4) * (u i : ℂ) := by
      intro s
      refine (not_not.1 fun h => ?_)
      have := rotatedContourIntegral_page_gaussian P hP s
      rw [rotatedContourIntegral, integral_undef h, mul_zero] at this
      simp [hP', Complex.exp_ne_zero] at this
    rw [e, rotatedContourIntegral]
    have s₁ := integral_sub (((hi a).add (hi (-a))).sub (hi b)) (hi (-b))
    have s₂ := integral_sub ((hi a).add (hi (-a))) (hi b)
    simp only [Pi.add_apply, Pi.sub_apply] at s₁ s₂
    rw [integral_const_mul, s₁, s₂, integral_add (hi a) (hi (-a))]
    have hv := fun s => rotatedContourIntegral_page_gaussian P hP s
    simp only [rotatedContourIntegral] at hv
    simp only [hG]
    rw [show ∀ z w : ℂ, z * (-(Complex.I / 2) * w) = -(Complex.I / 2) * (z * w) by intros; ring,
      show ∀ z w₁ w₂ w₃ w₄ : ℂ, z * (w₁ + w₂ - w₃ - w₄) = z * w₁ + z * w₂ - z * w₃ - z * w₄ by
        intros; ring, hv a, hv (-a), hv b, hv (-b)]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
  constructor
  · have hH : seifertH ![1] ![1] = 1 := by decide
    rw [FurtherTheory.seifertTrivialContribution_eq_summand _ _ _ (by simp),
      hI 1 one_pos 0 1 (by norm_num) (by norm_num), seifertSurgeryPrefactor_two]
    norm_num
    field_simp
    linear_combination (8 * Complex.I ^ 2 - 8) * Complex.I_sq
  · have hH : seifertH ![2] ![1] = 1 := by decide
    have hφ : seifertPhi ![2] ![1] = 5 / 2 := by decide +kernel
    rw [FurtherTheory.seifertTrivialContribution_eq_summand _ _ _ (by simp),
      seifertSurgeryPrefactor, hH, Int.sign_one, Int.cast_one, mul_one (π * Complex.I),
      hI 2 two_pos (-1 / 4) (3 / 4) (by norm_num) (by norm_num), hφ]
    norm_num
    rw [show π * Complex.I * (1 / 16) * 2 = π * Complex.I / 8 by ring,
      show π * Complex.I * (9 / 16) * 2 = π * Complex.I / 8 + π * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    have h : Complex.exp (-(2 * π * Complex.I / 2 * (5 / 8))) * Complex.exp (π * Complex.I / 8) =
        -Complex.I := by
      rw [← Complex.exp_add, show -(2 * (π : ℂ) * Complex.I / 2 * (5 / 8)) + π * Complex.I / 8 =
        -((π : ℂ) / 2 * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
        Complex.inv_I]
    generalize Complex.exp (-(2 * π * Complex.I / 2 * (5 / 8))) = X at h ⊢
    generalize Complex.exp (π * Complex.I / 8) = Y at h ⊢
    push_cast
    field_simp
    linear_combination (8 * Complex.I) * h - 8 * Complex.I_sq

/-- A product of two sines under the exponential of a quadratic form on the same contour. -/
theorem rotatedContourIntegral_sine_pair {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    rotatedContourIntegral (N := 2) (Complex.exp (-(π * Complex.I) / 4)) (fun x =>
        Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * t)) *
          (Complex.sin (π * a * (x 0 - x 1)) * Complex.sin (π * b * (x 0 - x 1)))) =
      -Complex.I * t * (Complex.exp (π * Complex.I * ((a - b : ℝ) : ℂ) ^ 2 * t) -
        Complex.exp (π * Complex.I * ((a + b : ℝ) : ℂ) ^ 2 * t)) := by
  set ω := Complex.exp (-(π * Complex.I) / 4)
  set G : ℝ → (Fin 2 → ℂ) → ℂ := fun a x =>
    Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * t) +
      π * Complex.I * a * (x 0 - x 1)) with hG
  have hv : ∀ a, ω ^ 2 * ∫ u : Fin 2 → ℝ, G a (fun i => ω * (u i : ℂ)) =
      -2 * Complex.I * t * Complex.exp (π * Complex.I * (a : ℂ) ^ 2 * t) := fun a =>
    rotatedContourIntegral_gaussian_pair ht a
  have hi : ∀ a : ℝ, Integrable fun u : Fin 2 → ℝ => G a fun i => ω * (u i : ℂ) := fun a => by
    refine not_not.1 fun h => ?_
    have h2 := hv a
    rw [integral_undef h, mul_zero] at h2
    exact mul_ne_zero (mul_ne_zero (by simp) (Complex.ofReal_ne_zero.2 ht.ne'))
      (Complex.exp_ne_zero _) h2.symm
  have e : (fun x : Fin 2 → ℂ => Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * t)) *
      (Complex.sin (π * a * (x 0 - x 1)) * Complex.sin (π * b * (x 0 - x 1)))) = fun x =>
      1 / 4 * ((G (a - b) x + G (-(a - b)) x) - (G (a + b) x + G (-(a + b)) x)) := by
    funext x
    have he : ∀ s : ℝ, G s x + G (-s) x =
        Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * t)) *
          (2 * Complex.cos (π * s * (x 0 - x 1))) := fun s => by
      simp only [hG]
      rw [Complex.exp_add, Complex.exp_add, ← mul_add, Complex.two_cos]
      push_cast
      ring_nf
    rw [he, he, show (π : ℂ) * ((a - b : ℝ) : ℂ) * (x 0 - x 1) =
        π * a * (x 0 - x 1) - π * b * (x 0 - x 1) by push_cast; ring,
      show (π : ℂ) * ((a + b : ℝ) : ℂ) * (x 0 - x 1) =
        π * a * (x 0 - x 1) + π * b * (x 0 - x 1) by push_cast; ring,
      Complex.cos_add, Complex.cos_sub]
    ring
  have hi2 := fun s => (hi s).add (hi (-s))
  have h := integral_sub (hi2 (a - b)) (hi2 (a + b))
  simp only [Pi.add_apply] at h
  rw [e, rotatedContourIntegral, integral_const_mul, h, integral_add (hi (a - b)) (hi (-(a - b))),
    integral_add (hi (a + b)) (hi (-(a + b)))]
  have h1 := hv (a - b)
  have h2 := hv (-(a - b))
  have h3 := hv (a + b)
  have h4 := hv (-(a + b))
  rw [Complex.ofReal_neg, neg_sq] at h2 h4
  linear_combination (h1 + h2 - h3 - h4) / 4


/-- **Lens spaces.**  With one fibre the manifold is the lens space `L(q, p)`.  In `U(2)` the value
is the term of the trivial connection in its known partition function, for both orientations. -/
theorem seifertTrivialContribution_lens (k : ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : p.Coprime q) :
    let L : ℝ := (k + 2 : ℕ) * q
    seifertTrivialContribution 2 k ![p] ![(q : ℤ)] (Complex.exp (-(π * Complex.I) / 4)) =
        (2 * Real.sin (π / L) / L : ℝ) *
          Complex.exp (6 * π * Complex.I * (dedekindSum p q : ℂ) / (k + 2 : ℕ)) ∧
      seifertTrivialContribution 2 k ![p] ![-(q : ℤ)] (Complex.exp (π * Complex.I / 4)) =
        (2 * Real.sin (π / L) / L : ℝ) *
          Complex.exp (-(6 * π * Complex.I * (dedekindSum p q : ℂ) / (k + 2 : ℕ))) := by
  intro L
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hH : seifertH ![p] ![(q : ℤ)] = q := by simp [seifertH, Nat.div_self hp]
  have hφ : seifertPhi ![p] ![(q : ℤ)] =
      (p : ℚ) / q + 1 / ((p : ℚ) * q) - 12 * dedekindSum p q := by
    have hr := dedekindSum_reciprocity hp hq h
    rw [seifertPhi, hH, Int.sign_eq_one_of_pos (by omega)]
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_one]
    linear_combination hr
  set l : ℕ := k + 2 with hl
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hlc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hsum : seifertSurgerySummand k ![p] ![(q : ℤ)] = fun x : Fin 2 → ℂ => -2 * Complex.I *
      (Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * ((l * p / (2 * q) : ℝ) : ℂ))) *
        (Complex.sin (π * ((1 / (l * p) : ℝ) : ℂ) * (x 0 - x 1)) *
          Complex.sin (π * ((1 / l : ℝ) : ℂ) * (x 0 - x 1)))) := by
    funext x
    rw [seifertSurgerySummand, hH, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1,
      prod_singleton, prod_empty, mul_one, Fin.prod_univ_one, Fin.prod_univ_one, ← hl,
      show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num, zpow_neg_one, div_inv_eq_mul]
    simp only [Matrix.cons_val_fin_one]
    rw [show (π : ℂ) * ((1 / (l * p) : ℝ) : ℂ) * (x 0 - x 1) = π * (x 0 - x 1) / (l * p) by
        push_cast; field_simp,
      show (π : ℂ) * ((1 / l : ℝ) : ℂ) * (x 0 - x 1) = π * (x 0 - x 1) / l by
        push_cast; field_simp,
      show -(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * ((l * p / (2 * q) : ℝ) : ℂ)) =
        -(π * Complex.I * ((q : ℤ) : ℂ) * (x 0 ^ 2 + x 1 ^ 2)) / (l * p) by
          push_cast; field_simp]
    ring
  have hpos : seifertTrivialContribution 2 k ![p] ![(q : ℤ)] (Complex.exp (-(π * Complex.I) / 4)) =
      (2 * Real.sin (π / L) / L : ℝ) *
        Complex.exp (6 * π * Complex.I * (dedekindSum p q : ℂ) / l) := by
    rw [FurtherTheory.seifertTrivialContribution_eq_summand k _ _ (by simpa using hp.ne'), hsum]
    have hpre : seifertSurgeryPrefactor 2 k ![p] ![(q : ℤ)] =
        -Complex.exp (-(π * Complex.I * (seifertPhi ![p] ![(q : ℤ)] : ℂ) / (2 * l))) /
          (8 * (π : ℂ) ^ 2 * p) := by
      have hs : ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ 2 = p := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      rw [seifertSurgeryPrefactor, hH, Int.sign_eq_one_of_pos (by omega), ← hl,
        show (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4 = π * Complex.I by
          push_cast; ring, Complex.exp_pi_mul_I]
      simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, hs, mul_pow, Complex.I_sq]
      rw [show 2 * (π : ℂ) * Complex.I / l *
        (-(((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) ^ 2 - 1)) * (seifertPhi ![p] ![(q : ℤ)] : ℂ) / 24) =
        -(π * Complex.I * (seifertPhi ![p] ![(q : ℤ)] : ℂ) / (2 * l)) by
          push_cast; field_simp; ring]
      norm_num
      field_simp
      norm_num
    have hi := rotatedContourIntegral_sine_pair (t := l * p / (2 * q)) (by positivity) (1 / (l * p))
      (1 / l)
    have hexp : Complex.exp (-(π * Complex.I * (seifertPhi ![p] ![(q : ℤ)] : ℂ) / (2 * l))) *
        (Complex.exp (π * Complex.I * ((1 / (l * p) - 1 / l : ℝ) : ℂ) ^ 2 *
            ((l * p / (2 * q) : ℝ) : ℂ)) -
          Complex.exp (π * Complex.I * ((1 / (l * p) + 1 / l : ℝ) : ℂ) ^ 2 *
            ((l * p / (2 * q) : ℝ) : ℂ))) =
        -2 * Complex.I * Complex.sin (π / (l * q)) *
          Complex.exp (6 * π * Complex.I * (dedekindSum p q : ℂ) / l) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, hφ,
        show -(π * Complex.I * (((p : ℚ) / q + 1 / ((p : ℚ) * q) - 12 * dedekindSum p q : ℚ) : ℂ) /
            (2 * l)) + π * Complex.I * ((1 / (l * p) - 1 / l : ℝ) : ℂ) ^ 2 *
            ((l * p / (2 * q) : ℝ) : ℂ) = -(π / (l * q)) * Complex.I +
          6 * π * Complex.I * (dedekindSum p q : ℂ) / l by push_cast; field_simp; ring,
        show -(π * Complex.I * (((p : ℚ) / q + 1 / ((p : ℚ) * q) - 12 * dedekindSum p q : ℚ) : ℂ) /
            (2 * l)) + π * Complex.I * ((1 / (l * p) + 1 / l : ℝ) : ℂ) ^ 2 *
            ((l * p / (2 * q) : ℝ) : ℂ) = π / (l * q) * Complex.I +
          6 * π * Complex.I * (dedekindSum p q : ℂ) / l by push_cast; field_simp; ring,
        Complex.exp_add, Complex.exp_add]
      linear_combination (Complex.I * Complex.exp (6 * π * Complex.I * (dedekindSum p q : ℂ) / l)) *
        Complex.two_sin (π / ((l : ℂ) * q)) -
        (Complex.exp (π / (l * q) * Complex.I) - Complex.exp (-(π / (l * q)) * Complex.I)) *
        Complex.exp (6 * π * Complex.I * (dedekindSum p q : ℂ) / l) * Complex.I_sq
    have hsL : ((2 * Real.sin (π / L) / L : ℝ) : ℂ) = 2 * Complex.sin (π / (l * q)) / (l * q) := by
      change ((2 * Real.sin (π / ((l : ℝ) * q)) / ((l : ℝ) * q) : ℝ) : ℂ) = _
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_natCast,
        Complex.ofReal_ofNat]
    rw [FurtherTheory.rotatedContourIntegral_const_mul, hi, hpre, ← hl, hsL]
    generalize Complex.exp (-(π * Complex.I * (seifertPhi ![p] ![(q : ℤ)] : ℂ) / (2 * l))) = A
      at hexp ⊢
    generalize Complex.exp (π * Complex.I * ((1 / (l * p) - 1 / l : ℝ) : ℂ) ^ 2 *
            ((l * p / (2 * q) : ℝ) : ℂ)) -
          Complex.exp (π * Complex.I * ((1 / (l * p) + 1 / l : ℝ) : ℂ) ^ 2 *
            ((l * p / (2 * q) : ℝ) : ℂ)) = D at hexp ⊢
    generalize Complex.exp (6 * π * Complex.I * (dedekindSum p q : ℂ) / l) = E at hexp ⊢
    generalize Complex.sin (π / (l * q)) = S at hexp ⊢
    norm_num [zpow_neg_one]
    field_simp
    linear_combination (4 * Complex.I ^ 5) * hexp -
      8 * S * E * (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq
  refine ⟨hpos, ?_⟩
  have hm := seifertTrivialContribution_mirror 2 k ![p] ![(q : ℤ)]
    (Complex.exp (-(π * Complex.I) / 4))
  rw [show -![(q : ℤ)] = ![-(q : ℤ)] by simp, hpos, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, ← Complex.exp_conj,
    show (starRingEnd ℂ) (-(π * Complex.I) / 4) = π * Complex.I / 4 by simp [map_ofNat]] at hm
  rw [hm]
  congr 2
  simp [neg_div, map_ofNat]

/-- The 3-sphere with fibres of orders `2` and `3`: in `U(2)` the integral term is its partition
function at every level. -/
theorem seifertTrivialContribution_fibred_sphere (k : ℕ) :
    seifertTrivialContribution 2 k ![2, 3] ![1, -1] (Complex.exp (-(π * Complex.I) / 4)) =
      (unitaryVacuumEntry 2 k : ℂ) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have hH : seifertH ![2, 3] ![1, -1] = 1 := by decide
  have hφ : seifertPhi ![2, 3] ![1, -1] = 13 / 6 := by decide +kernel
  have hP : ∏ m, (![2, 3] : Fin 2 → ℕ) m = 6 := by decide
  set l : ℕ := k + 2 with hl
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  set ω := Complex.exp (-(π * Complex.I) / 4) with hω
  set G : ℝ → (Fin 2 → ℂ) → ℂ := fun a x =>
    Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * ((3 * l : ℕ) : ℂ)) +
      π * Complex.I * a * (x 0 - x 1)) with hG
  have hv : ∀ a, rotatedContourIntegral (N := 2) ω (G a) = -2 * Complex.I * ((3 * l : ℕ) : ℂ) *
        Complex.exp (π * Complex.I * (a : ℂ) ^ 2 * ((3 * l : ℕ) : ℂ)) := fun a =>
    rotatedContourIntegral_page_gaussian (3 * l) (by omega) a
  have hi : ∀ a : ℝ, Integrable fun u : Fin 2 → ℝ => G a fun i => ω * (u i : ℂ) := by
    intro a
    refine not_not.1 fun h => ?_
    have h2 := hv a
    rw [rotatedContourIntegral, integral_undef h, mul_zero] at h2
    exact mul_ne_zero (mul_ne_zero (by simp) (Nat.cast_ne_zero.2 (by omega)))
      (Complex.exp_ne_zero _) h2.symm
  -- the two sines of the fibres as exponentials
  set a : ℝ := 5 / (6 * l) with ha
  set b : ℝ := 1 / (6 * l) with hb
  have hsum : seifertSurgerySummand k ![2, 3] ![1, -1] = fun x : Fin 2 → ℂ =>
      G a x + G (-a) x - (G b x + G (-b) x) := by
    funext x
    have he : ∀ s : ℝ, G s x + G (-s) x =
        Complex.exp (-(π * Complex.I * (x 0 ^ 2 + x 1 ^ 2)) / (2 * ((3 * l : ℕ) : ℂ))) *
          (2 * Complex.cos (π * s * (x 0 - x 1))) := fun s => by
      simp only [hG]
      rw [Complex.exp_add, Complex.exp_add, ← mul_add, Complex.two_cos]
      push_cast
      ring_nf
    rw [he, he, seifertSurgerySummand, hH, hP, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1,
      prod_singleton, prod_empty, mul_one, Fin.prod_univ_two, ← hl,
      show ((2 : ℕ) : ℤ) - 2 = 0 by norm_num, zpow_zero, div_one, ← mul_sub]
    set u : ℂ := x 0 - x 1 with hu
    have e1 : (π : ℂ) * a * u = π * u / (l * 2) + π * u / (l * 3) := by
      rw [ha]; push_cast; field_simp; ring
    have e2 : (π : ℂ) * b * u = π * u / (l * 2) - π * u / (l * 3) := by
      rw [hb]; push_cast; field_simp; ring
    rw [e1, e2, Complex.cos_add, Complex.cos_sub]
    congr 1
    · congr 1
      push_cast
      field_simp
      ring
    · norm_num
      linear_combination (4 * Complex.sin (π * u / (l * 2)) * Complex.sin (π * u / (l * 3))) *
        Complex.I_sq
  have hint : rotatedContourIntegral (N := 2) ω (seifertSurgerySummand k ![2, 3] ![1, -1]) =
      -12 * Complex.I * l * (Complex.exp (25 * (π * Complex.I) / (12 * l)) -
        Complex.exp (π * Complex.I / (12 * l))) := by
    have hi2 := fun s => (hi s).add (hi (-s))
    have e1 : (π : ℂ) * Complex.I * (a : ℂ) ^ 2 * ((3 * l : ℕ) : ℂ) =
        25 * (π * Complex.I) / (12 * l) := by
      rw [ha]; push_cast; field_simp; ring
    have e2 : (π : ℂ) * Complex.I * (b : ℂ) ^ 2 * ((3 * l : ℕ) : ℂ) = π * Complex.I / (12 * l) := by
      rw [hb]; push_cast; field_simp; ring
    rw [hsum, rotatedContourIntegral]
    have e := integral_sub (hi2 a) (hi2 b)
    simp only [Pi.add_apply] at e
    rw [e, integral_add (hi a) (hi (-a)), integral_add (hi b) (hi (-b))]
    simp only [rotatedContourIntegral] at hv
    rw [mul_sub, mul_add, mul_add, hv, hv, hv, hv]
    push_cast at e1 e2 ⊢
    simp only [neg_sq, e1, e2]
    ring
  have hpre : seifertSurgeryPrefactor 2 k ![2, 3] ![1, -1] =
      -Complex.exp (-(13 * (π * Complex.I) / (12 * l))) / (48 * (π : ℂ) ^ 2) := by
    have hs : ((Real.sqrt ((6 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 6 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
    rw [seifertSurgeryPrefactor, hH, hφ, hP, hs, ← hl,
      show (π : ℂ) * Complex.I * ((1 : ℤ).sign : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4 = π * Complex.I by
        norm_num,
      Complex.exp_pi_mul_I,
      show 2 * (π : ℂ) * Complex.I / (l : ℂ) *
        (-(((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) ^ 2 - 1)) * ((13 / 6 : ℚ) : ℂ) / 24) =
        -(13 * (π * Complex.I) / (12 * l)) by push_cast; field_simp; ring]
    norm_num [mul_pow]
    field_simp
    norm_num
  have hsin : Complex.exp (-(13 * (π * Complex.I) / (12 * l))) *
      (Complex.exp (25 * (π * Complex.I) / (12 * l)) - Complex.exp (π * Complex.I / (12 * l))) =
      2 * Complex.I * Complex.sin (π / l) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -(13 * ((π : ℂ) * Complex.I) / (12 * l)) + 25 * (π * Complex.I) / (12 * l) =
        π / l * Complex.I by field_simp; ring,
      show -(13 * ((π : ℂ) * Complex.I) / (12 * l)) + π * Complex.I / (12 * l) =
        -(π / l) * Complex.I by field_simp; ring]
    linear_combination -Complex.I * Complex.two_sin (π / (l : ℂ)) +
      (Complex.exp (π / l * Complex.I) - Complex.exp (-(π / l) * Complex.I)) * Complex.I_sq
  have hvac : (unitaryVacuumEntry 2 k : ℂ) = 2 * Complex.sin (π / l) / l := by
    rw [unitaryVacuumEntry, Fin.prod_univ_two, h0, h1, prod_singleton, prod_empty, ← hl,
      show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    push_cast
    norm_num
    ring
  rw [FurtherTheory.seifertTrivialContribution_eq_summand k _ _ (by decide), hint, hpre, hvac, ← hl]
  norm_num
  rw [div_pow, mul_pow, mul_pow, Complex.I_sq]
  generalize Complex.exp (-(13 * (π * Complex.I) / (12 * l))) = A at hsin ⊢
  generalize Complex.exp (25 * (π * Complex.I) / (12 * l)) = B at hsin ⊢
  generalize Complex.exp (π * Complex.I / (12 * l)) = D at hsin ⊢
  generalize Complex.sin (π / l) = S at hsin ⊢
  field_simp
  linear_combination -24 * Complex.I * hsin - 48 * S * Complex.I_sq

/-- With all orders `1` the integrand is that of the matrix model of the 3-sphere. -/
theorem seifertEigenvalueIntegrand_ones {N n : ℕ} (g : ℂ) (β : Fin N → ℝ)
    (hβ : Function.Injective β) :
    seifertEigenvalueIntegrand (fun _ : Fin n => 1) g 1 0 (fun i => (β i : ℂ)) =
      sinhGaussianIntegrand g β := by
  rw [seifertEigenvalueIntegrand, sinhGaussianIntegrand]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, mul_zero, sub_zero]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  have hne : (2 * Complex.sinh (((β i : ℂ) - β j) / 2)) ≠ 0 := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, Complex.ofReal_ne_zero]
    refine mul_ne_zero two_ne_zero fun h => (Finset.mem_Ioi.1 hj).ne (hβ ?_)
    have := Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm)
    linarith
  simp only [Nat.cast_one, mul_one, prod_const, card_univ, Fintype.card_fin]
  rw [← zpow_natCast _ n, ← zpow_natCast _ 2, ← zpow_sub₀ hne]
  norm_num

/-- A value of the integrand with an order `2`. -/
theorem seifertEigenvalueIntegrand_value (x : ℂ) :
    seifertEigenvalueIntegrand ![2] 1 5 0 (![x, 0] : Fin 2 → ℂ) =
      Complex.exp (-(x ^ 2) / 2) *
        ((2 * Complex.sinh (x / 4)) * (2 * Complex.sinh (x / 2))) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  norm_num [seifertEigenvalueIntegrand, Fin.prod_univ_two, h0, h1, zpow_neg_one]
  field_simp

/-- A term `t` shifts the Gaussian by the source `-l ⟨t, β⟩`. -/
theorem seifertEigenvalueIntegrand_source (x : ℂ) :
    seifertEigenvalueIntegrand ![2] 1 3 (fun _ : Fin 1 => 2) (fun _ => x) =
      Complex.exp (-(x ^ 2) / 2 - 6 * x) := by
  have h0 : (Ioi (0 : Fin 1)) = ∅ := rfl
  norm_num [seifertEigenvalueIntegrand, h0]
  ring_nf

/-- In the variables `β = 2πi x / l` the eigenvalue integrand of `t` is the summand of the surgery
sum times `exp (-2πi t · x)` and the constant of each positive root. -/
theorem seifertEigenvalueIntegrand_eq_summand {N n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : 0 < k + N) (t : Fin N → ℤ) (x : Fin N → ℂ) :
    seifertEigenvalueIntegrand p
        ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ)) (k + N) t
        (fun i => 2 * π * Complex.I / ((k + N : ℕ) : ℂ) * x i) =
      ((-1) ^ n / (2 * Complex.I) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) *
        Complex.exp (-(2 * π * Complex.I) * ∑ i, (t i : ℂ) * x i) *
        seifertSurgerySummand k p q x :=
  FurtherTheory.seifertEigenvalueIntegrand_eq_summand k p q hl t x

/-- **The final display.**  In eigenvalues the contribution is the prefactor times the integral of
the integrand at `t = 0` over the image of the line under `β ↦ 2πi β / l`. -/
theorem seifertTrivialContribution_display {N n : ℕ} (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : 0 < k + N) (hp : ∀ m, p m ≠ 0) (ω : ℂ) :
    seifertTrivialContribution N k p q ω = seifertSurgeryPrefactor N k p q *
      rotatedContourIntegral (N := N) (Complex.I * ω)
        (seifertEigenvalueIntegrand p
          ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ))
          (k + N) 0) :=
  FurtherTheory.seifertTrivialContribution_eq_eigenvalues k p q hl hp ω

section Expansion

open Filter
open scoped Topology

/-- **The perturbative series** of `U(2)` to second order: after the term `2π / (l H)²` of one loop
and the factor of `φ` comes `1 + 6 a₁ x̂ + 60 a₂ x̂²`, with `a₁` and `a₂` of the source and the
averages `N (N² - 1)` and `5 N² (N² - 1)` of the Gaussian ensemble. -/
theorem seifertTrivialContribution_expansion {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) :
    let x : ℕ → ℂ := fun k => 2 * π * Complex.I / ((k + 2 : ℕ) : ℂ)
    let y : ℕ → ℂ := fun k => (∏ m, p m : ℕ) * x k / seifertH p q
    let π₁ : ℂ := ∑ m, ((p m : ℂ) ^ 2)⁻¹
    let π₂ : ℂ := ∑ m, ((p m : ℂ) ^ 4)⁻¹
    let a₁ : ℂ := (π₁ + 2 - n) / 24
    let a₂ : ℂ := (16 + 5 * n ^ 2 - 18 * n - 10 * n * π₁ + 20 * π₁ + 5 * π₁ ^ 2 - 2 * π₂) / 5760
    Tendsto (fun k => (((k + 2 : ℕ) : ℂ) ^ 2 * (seifertH p q : ℂ) ^ 2 / (2 * π) *
        Complex.exp (seifertPhi p q * x k / 4) *
          seifertTrivialContribution 2 k p q (decayLine p q) -
            (1 + 6 * a₁ * y k + 60 * a₂ * y k ^ 2)) / y k ^ 2) atTop (𝓝 0) := by
  intro x y π₁ π₂ a₁ a₂
  have hx : ∀ k, x k = 2 * π * Complex.I / ((k + 2 : ℕ) : ℂ) := fun _ => rfl
  have hy : ∀ k, y k = (∏ m, p m : ℕ) * x k / seifertH p q := fun _ => rfl
  set H := seifertH p q with hHdef
  set P : ℕ := ∏ m, p m with hP
  set ω : ℂ := Complex.I * Complex.exp (-(π * Complex.I * (H.sign : ℂ)) / 4) with hω
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (prod_ne_zero_iff.2 fun m _ => hp m))
  have hH0 : (0 : ℝ) < |(H : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hH)
  have hsign : H.sign = 1 ∨ H.sign = -1 := by
    rcases lt_or_gt_of_ne hH with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  -- the direction of the line and its square
  have hω2 : ω ^ 2 = Complex.I * (H.sign : ℂ) := by
    rw [hω, mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
    rcases hsign with h | h <;> rw [h]
    · rw [show ((2 : ℕ) : ℂ) * (-(π * Complex.I * ((1 : ℤ) : ℂ)) / 4) = -(π / 2 * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      simp
    · rw [show ((2 : ℕ) : ℂ) * (-(π * Complex.I * ((-1 : ℤ) : ℂ)) / 4) = π / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
      simp
  have hre : ω.re ≠ 0 := fun h => by
    have h' := congrArg Complex.im hω2
    rw [sq, Complex.mul_im, h, zero_mul, mul_zero, add_zero] at h'
    rcases hsign with hs | hs <;> simp [hs] at h'
  -- the scale of level `k`
  set ε : ℕ → ℝ := fun k => Real.sqrt (2 * π * P / ((k + 2 : ℕ) * |(H : ℝ)|)) with hε
  have hk : ∀ k : ℕ, (0 : ℝ) < (k + 2 : ℕ) := fun k => Nat.cast_pos.2 (by omega)
  have hpos : ∀ k, 0 < 2 * π * P / ((k + 2 : ℕ) * |(H : ℝ)|) := fun k => by
    have := hk k
    positivity
  have hε0 : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => Real.sqrt_pos.2 (hpos k)⟩
    have h : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * |(H : ℝ)|) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).atTop_mul_const hH0
    have h' := (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := 2 * π * P)).div_atTop h)
    rwa [Real.sqrt_zero] at h'
  have hHC : (H : ℂ) ≠ 0 := Int.cast_ne_zero.2 hH
  have hsH : (H.sign : ℂ) * H = ((|(H : ℝ)| : ℝ) : ℂ) := by
    have : (H.sign : ℝ) * H = |(H : ℝ)| := by exact_mod_cast Int.sign_mul_self_eq_abs H
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) this
  have hs2 : (H.sign : ℂ) ^ 2 = 1 := by rcases hsign with h | h <;> simp [h]
  have hsq : ∀ k, (ω * ε k) ^ 2 = y k := fun k => by
    have hk' : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hk k).ne'
    have hH' : ((|(H : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hH0.ne'
    rw [mul_pow, hω2, ← Complex.ofReal_pow, Real.sq_sqrt (hpos k).le, hy, hx]
    push_cast at hk' ⊢
    field_simp
    linear_combination (P : ℂ) * hsH
  refine ((LoopExpansion.tendsto_eigenvalueIntegral hn p hp 0 hre).comp hε0).congr fun k => ?_
  have hk' : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hk k).ne'
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hl : seifertEigenvalueIntegrand p (y k) (k + 2) (0 : Fin 2 → ℤ) =
      seifertEigenvalueIntegrand p (y k) 0 0 := by
    funext β
    simp [seifertEigenvalueIntegrand]
  have h4 : (ω * ε k) ^ 4 = y k ^ 2 := by rw [← hsq]; ring
  have hT := seifertTrivialContribution_display (N := 2) k p q (by omega) hp (decayLine p q)
  rw [← hHdef, show Complex.I * decayLine p q = ω from rfl, ← hP, ← hx, ← hy, hl] at hT
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hpre : seifertSurgeryPrefactor 2 k p q =
      -Complex.exp (-(seifertPhi p q * x k / 4)) / (8 * π ^ 2 * P) := by
    have hs : ((Real.sqrt (P : ℝ) : ℝ) : ℂ) ^ 2 = P := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have he : Complex.exp (π * Complex.I * (H.sign : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4) = -1 := by
      rcases hsign with h | h <;> rw [h]
      · rw [show (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4 = π * Complex.I by
          push_cast; ring, Complex.exp_pi_mul_I]
      · rw [show (π : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4 = -(π * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    rw [seifertSurgeryPrefactor, ← hHdef, ← hP, hs, he, ← hx,
      show x k * (-(((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24) =
        -(seifertPhi p q * x k / 4) by push_cast; ring]
    norm_num [mul_pow]
    field_simp
    norm_num
  have hyk : y k ≠ 0 := by
    rw [hy, hx]
    simp [hPC, hπ, hHC]
    exact_mod_cast hk'
  have hy2 : y k ^ 2 = -(4 * π ^ 2 * P ^ 2) / (((k + 2 : ℕ) : ℂ) ^ 2 * H ^ 2) := by
    rw [hy, hx, div_pow, mul_pow, div_pow, mul_pow, Complex.I_sq]
    ring
  have hexp : Complex.exp (seifertPhi p q * x k / 4) * Complex.exp (-(seifertPhi p q * x k / 4)) =
      1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [Function.comp_def]
  rw [h4, hsq, hT, hpre]
  congr 2
  generalize rotatedContourIntegral ω (seifertEigenvalueIntegrand p (y k) 0 0) = J
  rw [← hP, hy2]
  field_simp
  linear_combination 16 * J * hexp

/-- **The first universal invariant.**  After the term of one loop the contribution of `U(2)` has
the term `12 I_θ x`, `x = 2πi / l`, with the `I_θ` of the source and the group factor `12` of the
theta graph. -/
theorem seifertTrivialContribution_theta {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) :
    Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℂ) ^ 2 * (seifertH p q : ℂ) ^ 2 / (2 * π) *
        seifertTrivialContribution 2 k p q (decayLine p q) - 1) /
          (2 * π * Complex.I / ((k + 2 : ℕ) : ℂ))) atTop
      (𝓝 (12 * (-(1 / 48) * ((seifertPhi p q : ℂ) - (∏ m, p m : ℕ) / (seifertH p q : ℂ) *
        (2 + (∑ m, ((p m : ℂ) ^ 2)⁻¹ - n)))))) := by
  set H := seifertH p q
  set P : ℕ := ∏ m, p m
  set φ : ℂ := (seifertPhi p q : ℂ)
  set x : ℕ → ℂ := fun k => 2 * π * Complex.I / ((k + 2 : ℕ) : ℂ) with hx
  have h := seifertTrivialContribution_expansion hn p q hp hH
  have hxk : ∀ k : ℕ, 2 * π * Complex.I / ((k + 2 : ℕ) : ℂ) = x k := fun _ => rfl
  simp only [hxk] at h
  have hHC : (H : ℂ) ≠ 0 := Int.cast_ne_zero.2 hH
  have hPC : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  have hx0 : ∀ k, x k ≠ 0 := fun k =>
    div_ne_zero (by simp [Real.pi_ne_zero]) (Nat.cast_ne_zero.2 (by omega))
  have hxt : Tendsto x atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hx0⟩
    simpa [hx, div_eq_mul_inv] using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp
      (tendsto_add_atTop_nat 2)).const_mul (2 * π * Complex.I)
  have hd : HasDerivAt (fun z => Complex.exp (-(φ * z / 4))) (-φ / 4) 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul φ).div_const 4).neg.cexp
    simpa [neg_div] using h
  have he : Tendsto (fun k => (Complex.exp (-(φ * x k / 4)) - 1) / x k) atTop (𝓝 (-φ / 4)) := by
    simpa [Function.comp_def, div_eq_inv_mul] using hd.tendsto_slope_zero.comp hxt
  have he1 : Tendsto (fun k => Complex.exp (-(φ * x k / 4))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using hd.continuousAt.tendsto.comp (hxt.mono_right nhdsWithin_le_nhds)
  have hx1 : Tendsto x atTop (𝓝 0) := hxt.mono_right nhdsWithin_le_nhds
  generalize 60 * ((16 + 5 * (n : ℂ) ^ 2 - 18 * n - 10 * n * ∑ m, ((p m : ℂ) ^ 2)⁻¹ +
    20 * ∑ m, ((p m : ℂ) ^ 2)⁻¹ + 5 * (∑ m, ((p m : ℂ) ^ 2)⁻¹) ^ 2 -
      2 * ∑ m, ((p m : ℂ) ^ 4)⁻¹) / 5760) = b at h
  have h' := (he1.mul (((((h.add_const b).mul hx1).const_mul ((P / H : ℂ) ^ 2))).add_const
    (6 * ((∑ m, ((p m : ℂ) ^ 2)⁻¹ + 2 - n) / 24) * (P / H)))).add he
  refine (h'.congr fun k => ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
  have hexp : Complex.exp (φ * x k / 4) * Complex.exp (-(φ * x k / 4)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hX := hx0 k
  have hk : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  change _ = (((k + 2 : ℕ) : ℂ) ^ 2 * (H : ℂ) ^ 2 / (2 * π) *
    seifertTrivialContribution 2 k p q (decayLine p q) - 1) / x k
  generalize seifertTrivialContribution 2 k p q (decayLine p q) = T
  generalize ((k + 2 : ℕ) : ℂ) ^ 2 * (H : ℂ) ^ 2 / (2 * π) = c
  generalize Complex.exp (φ * x k / 4) = e at hexp ⊢
  generalize Complex.exp (-(φ * x k / 4)) = e' at hexp ⊢
  generalize 6 * ((∑ m, ((p m : ℂ) ^ 2)⁻¹ + 2 - n) / 24) = a
  generalize x k = X at hX ⊢
  rw [show seifertH p q = H from rfl, show ∏ m, p m = P from rfl]
  field_simp
  linear_combination (H : ℂ) ^ 2 * c * T * hexp

/-- **The Casson invariant.**  `I_θ` is half of it: the values of `6 λ` are `-6` for the Poincaré
sphere and `6` for the Brieskorn sphere with fibres `2`, `3`, `7` and `H = -1`. -/
theorem seifertTrivialContribution_casson :
    Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℂ) ^ 2 / (2 * π) *
        seifertTrivialContribution 2 k ![2, 3, 5] ![-1, 1, 1] (decayLine ![2, 3, 5] ![-1, 1, 1]) -
            1) / (2 * π * Complex.I / ((k + 2 : ℕ) : ℂ))) atTop (𝓝 (-6)) ∧
      Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℂ) ^ 2 / (2 * π) *
        seifertTrivialContribution 2 k ![2, 3, 7] ![-1, 1, 1] (decayLine ![2, 3, 7] ![-1, 1, 1]) -
            1) / (2 * π * Complex.I / ((k + 2 : ℕ) : ℂ))) atTop (𝓝 6) := by
  have h5 := seifertTrivialContribution_theta (n := 3) (by norm_num) ![2, 3, 5] ![-1, 1, 1]
    (by decide) (by decide)
  have h7 := seifertTrivialContribution_theta (n := 3) (by norm_num) ![2, 3, 7] ![-1, 1, 1]
    (by decide) (by decide)
  have e5 : seifertH ![2, 3, 5] ![-1, 1, 1] = 1 := by decide
  have e7 : seifertH ![2, 3, 7] ![-1, 1, 1] = -1 := by decide
  have f5 : seifertPhi ![2, 3, 5] ![-1, 1, 1] = 181 / 30 := by decide +kernel
  have f7 : seifertPhi ![2, 3, 7] ![-1, 1, 1] = 83 / 42 := by decide +kernel
  have g5 : ∏ m, (![2, 3, 5] : Fin 3 → ℕ) m = 30 := by decide
  have g7 : ∏ m, (![2, 3, 7] : Fin 3 → ℕ) m = 42 := by decide
  rw [e5, f5, g5] at h5
  rw [e7, f7, g7] at h7
  constructor
  · convert h5 using 2
    · norm_num
    · norm_num [Fin.sum_univ_three, show (![2, 3, 5] : Fin 3 → ℕ) 2 = 5 from rfl]
  · convert h7 using 2
    · norm_num
    · norm_num [Fin.sum_univ_three, show (![2, 3, 7] : Fin 3 → ℕ) 2 = 7 from rfl]

end Expansion

end ChernSimons
