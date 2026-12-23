/-
The phase of the bracket of a row and its first derivative at one.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Bracket
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The phase of the bracket of a row

At a primitive eighth root of unity `ζ` the pair of a rational tangle `p/q` is `ζ ^ j (q, i p)`
for an explicit exponent `j`.  At `1 + ε` its value modulo eight depends only on `p`, `q` modulo
four and on `j` modulo eight.

## Main definitions

* `Canon.RowBracket.phase`, `Canon.RowBracket.rowPhase`, `Canon.RowBracket.rowFraction`
* `Canon.RowBracket.zeta`, `Canon.RowBracket.oneAdd`

## Main results

* `Canon.RowBracket.value_append_band_zeta`
* `Canon.RowBracket.natAbs_eq_of_related`: the determinant is an invariant.
-/

noncomputable section

namespace Canon

namespace RowBracket

open UnorientedVirtualTangleDiagram Complex
open TrivSqZeroExt (fst snd inl inr)

/-! ### Phases and fractions -/

/-- The exponent of `ζ` along a continued fraction. -/
def phase : Bool → List ℤ → ℤ
  | horizontal, [] => if horizontal then -2 else 0
  | true, a :: l => phase false l - a
  | false, a :: l => phase true l + a

/-- The exponent of `ζ` of a row. -/
def rowPhase (ls : List (List ℤ)) : ℤ := (ls.map (phase true)).sum

/-- The fraction of a sum of tangles. -/
def rowFraction (ls : List (List ℤ)) : ℤ × ℤ :=
  ls.foldr (fun l v => ((Diagram.fraction l).1 * v.2 + v.1 * (Diagram.fraction l).2,
    (Diagram.fraction l).2 * v.2)) (0, 1)

/-! ### The eighth root of unity -/

theorem exists_sq_eq_I : ∃ z : ℂˣ, (z : ℂ) ^ 2 = I := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq I (n := 2) (by norm_num)
  exact ⟨Units.mk0 z fun h => I_ne_zero (by rw [← hz, h]; simp), hz⟩

/-- A primitive eighth root of unity. -/
def zeta : ℂˣ := exists_sq_eq_I.choose

theorem zeta_sq : (zeta : ℂ) ^ 2 = I := exists_sq_eq_I.choose_spec

/-- The powers of the eighth root of unity as numbers. -/
def zetaPow (j : ℤ) : ℂ := (zeta ^ j : ℂˣ)

theorem zetaPow_zero : zetaPow 0 = 1 := by simp [zetaPow]

theorem zetaPow_add (i j : ℤ) : zetaPow (i + j) = zetaPow i * zetaPow j := by
  simp only [zetaPow, zpow_add, Units.val_mul]

theorem zetaPow_two : zetaPow 2 = I := by
  rw [zetaPow, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
    zeta_sq]

theorem zetaPow_ne_zero (j : ℤ) : zetaPow j ≠ 0 := Units.ne_zero _

theorem zetaPow_neg_two : zetaPow (-2) = -I := by
  refine mul_right_cancel₀ (zetaPow_ne_zero 2) ?_
  rw [← zetaPow_add, zetaPow_two, neg_mul, I_mul_I, neg_neg]
  exact zetaPow_zero

theorem zetaPow_four : zetaPow 4 = -1 := by
  rw [show (4 : ℤ) = 2 + 2 from rfl, zetaPow_add, zetaPow_two, I_mul_I]

theorem neg_zeta_pow_three : -(zeta ^ 3) = zeta⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  rw [Units.val_mul, Units.val_neg, Units.val_one, neg_mul, ← Units.val_mul, ← pow_succ,
    ← zpow_natCast]
  exact (congrArg Neg.neg zetaPow_four).trans (neg_neg 1)

theorem loop_zeta : loop zeta = 0 := by
  rw [loop, Units.val_inv_eq_inv_val, inv_pow, zeta_sq, inv_I]
  ring

theorem norm_zetaPow (j : ℤ) : ‖zetaPow j‖ = 1 := by
  have h : ‖(zeta : ℂ)‖ = 1 := by
    have h2 : ‖(zeta : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, zeta_sq, norm_I]
    exact (sq_eq_one_iff.1 h2).resolve_right fun h => by
      have := norm_nonneg (zeta : ℂ)
      linarith
  rw [zetaPow, Units.val_zpow_eq_zpow_val, norm_zpow, h, one_zpow]

/-- The pair of one crossing at `ζ`. -/
theorem crossingPair_zeta (b : Bool) :
    crossingPair zeta b = (zetaPow (if b then -1 else 1),
      zetaPow (if b then -1 else 1) * I * ((if b then 1 else -1 : ℤ) : ℂ)) := by
  have h1 : ((zeta : ℂˣ) : ℂ) = zetaPow 1 := by simp [zetaPow]
  have h2 : ((zeta⁻¹ : ℂˣ) : ℂ) = zetaPow (-1) := by simp [zetaPow]
  cases b <;> simp only [crossingPair, if_true, Bool.false_eq_true, if_false, h1, h2,
    Prod.mk.injEq, true_and, Int.cast_one, Int.cast_neg, mul_one, mul_neg]
  · rw [← zetaPow_two, ← zetaPow_add, show (-1 : ℤ) = 1 + 2 + -4 from rfl, zetaPow_add (1 + 2)]
    have h4 : zetaPow (-4) = -1 := by
      rw [show (-4 : ℤ) = -2 + -2 from rfl, zetaPow_add, zetaPow_neg_two, neg_mul_neg, I_mul_I]
    rw [h4]
    ring
  · rw [← zetaPow_two, ← zetaPow_add]
    rfl

/-- The pair of a band at `ζ`. -/
theorem bandPair_zeta (z : ℤ) :
    bandPair zeta z = (zetaPow (-z), zetaPow (-z) * I * (z : ℂ)) := by
  have key : ∀ (b : Bool) (k : ℕ),
      (fun v => combMul (loop zeta) v (crossingPair zeta b))^[k] (1, 0) =
        (zetaPow ((if b then -1 else 1) * k),
          zetaPow ((if b then -1 else 1) * k) * I * (((if b then 1 else -1) * k : ℤ) : ℂ)) := by
    intro b k
    induction k with
    | zero => simp [zetaPow_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, crossingPair_zeta, combMul, loop_zeta, Nat.cast_succ,
        mul_add (if b then (-1 : ℤ) else 1), mul_one, zetaPow_add]
      refine Prod.ext rfl ?_
      push_cast
      ring
  have hz : (if decide (0 < z) then (-1 : ℤ) else 1) * z.natAbs = -z ∧
      (if decide (0 < z) then (1 : ℤ) else -1) * z.natAbs = z := by
    by_cases h : 0 < z <;> simp only [h, decide_true, decide_false, if_true, if_false,
      Bool.false_eq_true] <;> omega
  rw [bandPair, key, hz.1, hz.2]

/-- The pair of a rational tangle at `ζ`. -/
theorem rationalPair_zeta (l : List ℤ) :
    rationalPair zeta l = (zetaPow (phase true l) * ((Diagram.fraction l).2 : ℂ),
      zetaPow (phase true l) * I * ((Diagram.fraction l).1 : ℂ)) := by
  suffices h : rationalPairAux zeta true l =
      (zetaPow (phase true l) * ((Diagram.fraction l).2 : ℂ),
        zetaPow (phase true l) * I * ((Diagram.fraction l).1 : ℂ)) ∧
      rationalPairAux zeta false l =
      (zetaPow (phase false l) * ((Diagram.fraction l).1 : ℂ),
        zetaPow (phase false l) * I * ((Diagram.fraction l).2 : ℂ)) from h.1
  induction l with
  | nil =>
    simp [rationalPairAux, Diagram.fraction, phase, zetaPow_zero, zetaPow_neg_two]
  | cons a l ih =>
    obtain ⟨ht, hf⟩ := ih
    constructor
    · simp only [rationalPairAux, hf, bandPair_zeta, combMul, loop_zeta, phase, sub_eq_add_neg,
        zetaPow_add, Diagram.fraction]
      refine Prod.ext ?_ ?_ <;> push_cast <;> ring
    · simp only [rationalPairAux, ht, bandPair_zeta, combMul, loop_zeta, phase, neg_neg,
        zetaPow_add, Diagram.fraction, Prod.swap_prod_mk]
      refine Prod.ext ?_ ?_ <;> push_cast
      · linear_combination zetaPow (phase true l) * zetaPow a *
          (-(a * (Diagram.fraction l).1 : ℂ)) * I_mul_I
      · ring

/-- The pair of a row at `ζ`. -/
theorem rowPair_zeta (ls : List (List ℤ)) :
    rowPair zeta ls = (zetaPow (rowPhase ls) * ((rowFraction ls).2 : ℂ),
      zetaPow (rowPhase ls) * I * ((rowFraction ls).1 : ℂ)) := by
  induction ls with
  | nil => simp [rowPair, rowPhase, rowFraction, zetaPow_zero]
  | cons l ls ih =>
    simp only [rowPair, List.foldr_cons, rowPhase, List.map_cons, List.sum_cons, rowFraction]
      at ih ⊢
    rw [ih, rationalPair_zeta, combMul, loop_zeta, zetaPow_add]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring

/-- The value of a row at `ζ`. -/
theorem value_zeta (ls : List (List ℤ)) :
    value zeta ls = zetaPow (rowPhase ls) * I * ((rowFraction ls).1 : ℂ) := by
  rw [value, rowPair_zeta, loop_zeta]
  ring

/-- The fraction of a row with a band. -/
theorem rowFraction_append_band (ls : List (List ℤ)) (z : ℤ) :
    rowFraction (ls ++ [[z]]) =
      ((rowFraction ls).1 + z * (rowFraction ls).2, (rowFraction ls).2) ∧
      rowPhase (ls ++ [[z]]) = rowPhase ls - z := by
  refine ⟨?_, by simp [rowPhase, phase]; ring⟩
  induction ls with
  | nil => simp [rowFraction, Diagram.fraction]
  | cons l ls ih =>
    simp only [rowFraction, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]
    exact Prod.ext (by ring) (by ring)

/-- The value of a row with a band at `ζ`. -/
theorem value_append_band_zeta (ls : List (List ℤ)) (z : ℤ) :
    value zeta (ls ++ [[z]]) = zetaPow (rowPhase ls - z) * I *
      (((rowFraction ls).1 + z * (rowFraction ls).2 : ℤ) : ℂ) := by
  rw [value_zeta, (rowFraction_append_band ls z).1, (rowFraction_append_band ls z).2]

/-- The absolute numerator of a row, its determinant, is the same for related rows. -/
theorem natAbs_eq_of_related {ls ls' : List (List ℤ)} (h : Related ls ls') :
    (rowFraction ls').1.natAbs = (rowFraction ls).1.natAbs := by
  obtain ⟨k, hk⟩ := h
  have := congrArg (fun z : ℂ => ‖z‖) (hk zeta)
  simp only [value_zeta, neg_zeta_pow_three, norm_mul, inv_zpow', norm_I, norm_zetaPow,
    show ((zeta ^ (-k) : ℂˣ) : ℂ) = zetaPow (-k) from rfl, one_mul, norm_intCast] at this
  exact Int.natAbs_eq_iff_mul_self_eq.2 (by
    have h2 : ((|(rowFraction ls').1| : ℤ) : ℝ) = (|(rowFraction ls).1| : ℤ) := by
      push_cast; exact this
    have h3 := congrArg (fun z : ℤ => z * z) (Int.cast_injective h2)
    simpa only [abs_mul_abs_self] using h3)

/-! ### One and a nilpotent -/

/-- The unit `1 + ε`. -/
def oneAdd (S : Type) [CommRing S] : (DualNumber S)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by linear_combination -(DualNumber.eps_mul_eps (R := S))
  inv_val := by linear_combination -(DualNumber.eps_mul_eps (R := S))

variable {S : Type} [CommRing S]

theorem coe_oneAdd : (oneAdd S : DualNumber S) = 1 + DualNumber.eps := rfl

theorem coe_oneAdd_inv : (((oneAdd S)⁻¹ : (DualNumber S)ˣ) : DualNumber S) = 1 - DualNumber.eps :=
  rfl

theorem loop_oneAdd : loop (oneAdd S) = -2 := by
  rw [loop, coe_oneAdd, coe_oneAdd_inv]
  linear_combination -2 * (DualNumber.eps_mul_eps (R := S))

/-- The powers of `-A³` at `1 + ε`. -/
theorem exists_neg_oneAdd_pow_three_zpow (m : ℤ) :
    ∃ u : ℤ, u ≠ 0 ∧ (((-(oneAdd S ^ 3)) ^ m : (DualNumber S)ˣ) : DualNumber S) =
      (u : DualNumber S) * (1 + ((3 * m : ℤ) : DualNumber S) * DualNumber.eps) := by
  induction m using Int.induction_on with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i hi =>
    obtain ⟨u, hu, hi⟩ := hi
    refine ⟨-u, neg_ne_zero.2 hu, ?_⟩
    rw [zpow_add_one, Units.val_mul, hi, Units.val_neg, Units.val_pow_eq_pow_val, coe_oneAdd]
    push_cast
    linear_combination (-(u : DualNumber S)) * (3 + DualNumber.eps + 3 * (i : DualNumber S) *
      (3 + 3 * DualNumber.eps + DualNumber.eps ^ 2)) * (DualNumber.eps_mul_eps (R := S))
  | pred i hi =>
    obtain ⟨u, hu, hi⟩ := hi
    refine ⟨-u, neg_ne_zero.2 hu, ?_⟩
    rw [zpow_sub_one, Units.val_mul, hi, inv_neg, ← inv_pow, Units.val_neg,
      Units.val_pow_eq_pow_val, coe_oneAdd_inv]
    push_cast
    linear_combination (-(u : DualNumber S)) * (3 - DualNumber.eps + 3 * (i : DualNumber S) *
      (3 - 3 * DualNumber.eps + DualNumber.eps ^ 2)) * (DualNumber.eps_mul_eps (R := S))

end RowBracket

end Canon
