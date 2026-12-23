import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Scalars between even and odd lines

Rational numbers between integers of the same parity, zero otherwise, with the sign of an integer
and the sign of the number of pairs among so many lines.

## Main definitions

* `DefectTQFT.SuperLines.cells`: the scalars between two integers.
* `DefectTQFT.SuperLines.sign`, `DefectTQFT.SuperLines.turn`: the two signs.
-/

noncomputable section

namespace DefectTQFT.SuperLines

/-- The scalars from `x` to `y`: all of them for the same parity, zero otherwise. -/
def cells (x y : ℤ) : Submodule ℚ ℚ where
  carrier := {φ | ¬ Even (x - y) → φ = 0}
  add_mem' ha hb h := by simp [ha h, hb h]
  zero_mem' _ := rfl
  smul_mem' c φ hφ h := by simp [hφ h]

theorem mem_cells {x y : ℤ} (h : Even (x - y)) (φ : ℚ) : φ ∈ cells x y :=
  fun hn => absurd h hn

/-- The scalar `φ` between two integers of the same parity. -/
def cell {x y : ℤ} (h : Even (x - y)) (φ : ℚ) : cells x y :=
  ⟨φ, mem_cells h φ⟩

/-- Scalars compose to scalars: parities are transitive. -/
theorem mul_mem_cells {x y z : ℤ} (φ : cells x y) (ψ : cells y z) :
    φ.1 * ψ.1 ∈ cells x z := fun h => by
  by_cases h₁ : Even (x - y)
  · have h₂ : ¬ Even (y - z) := fun h₂ => h (by simpa using h₁.add h₂)
    simp [ψ.2 h₂]
  · simp [φ.2 h₁]

theorem mul_mem_cells_add {x x' y y' : ℤ} (φ : cells x x') (ψ : cells y y') :
    φ.1 * ψ.1 ∈ cells (x + y) (x' + y') := fun h => by
  by_cases h₁ : Even (x - x')
  · have h₂ : ¬ Even (y - y') := fun h₂ => h (by
      have := h₁.add h₂
      rwa [show x - x' + (y - y') = x + y - (x' + y') by ring] at this)
    simp [ψ.2 h₂]
  · simp [φ.2 h₁]

/-- Equal scalars over equal boundaries are equal. -/
theorem cell_heq {x y x' y' : ℤ} {φ : cells x y} {ψ : cells x' y'} (h₁ : x = x') (h₂ : y = y')
    (e : φ.1 = ψ.1) : HEq φ ψ := by
  subst h₁ h₂
  exact heq_of_eq (Subtype.ext e)

/-- The sign of an integer. -/
def sign (x : ℤ) : ℚ :=
  ((x.negOnePow : ℤ) : ℚ)

theorem sign_add (x y : ℤ) : sign (x + y) = sign x * sign y := by
  simp [sign, Int.negOnePow_add]

theorem sign_zero : sign 0 = 1 := by
  simp [sign]

theorem sign_neg (x : ℤ) : sign (-x) = sign x := by
  simp [sign, Int.negOnePow_neg]

theorem sign_mul_self (x : ℤ) : sign x * sign x = 1 := by
  rw [← sign_add, sign, Int.negOnePow_even _ ⟨x, rfl⟩]
  simp

/-- The sign of exchanging two 2-morphisms. -/
def exchangeSign (x y : ℤ) : ℚ :=
  sign (x * y)

theorem sign_congr {x y : ℤ} (h : Even (x - y)) : sign x = sign y := by
  rw [show x = y + (x - y) by ring, sign_add]
  simp [sign, Int.negOnePow_even _ h]

/-- The sign of the triangulator: that of the number of exchanges in reversing `f` lines. -/
def turn (f : ℤ) : ℚ :=
  sign (f * (f - 1) / 2)

theorem turn_add (f g : ℤ) : turn (f + g) = turn f * turn g * sign (f * g) := by
  obtain ⟨a, ha⟩ := Int.even_mul_pred_self f
  obtain ⟨b, hb⟩ := Int.even_mul_pred_self g
  have hc : (f + g) * (f + g - 1) / 2 = a + b + f * g := by
    rw [show (f + g) * (f + g - 1) = (a + b + f * g) * 2 by linear_combination ha + hb]
    omega
  have ha' : f * (f - 1) / 2 = a := by rw [ha]; omega
  have hb' : g * (g - 1) / 2 = b := by rw [hb]; omega
  rw [turn, turn, turn, hc, ha', hb', sign_add, sign_add]

end DefectTQFT.SuperLines

end
