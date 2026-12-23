/-
Smooth functions have finite Sobolev energy of every order.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Product
import Canon.Lemmas.Analysis.SobolevCircle.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The Sobolev energy of smooth functions

A smooth function on the circle has finite energy of every order.

## Main results

* `SobolevCircle.energy_ne_top_of_contDiff`: smooth functions have finite energy.
-/

open MeasureTheory AddCircle
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace SobolevCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- A smooth function on the circle has finite energy of every natural order. -/
theorem energy_natCast_ne_top (k : ℕ) : ∀ f : C(AddCircle T, ℂ),
    (ContDiff ℝ ∞ fun y : ℝ => f y) → energy (k : ℝ) f ≠ ⊤ := by
  induction k with
  | zero =>
    intro f _
    rw [Nat.cast_zero]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (energy_zero_le f)
  | succ k ih =>
    intro f hf
    set g := fun y : ℝ => f (y : AddCircle T) with hg
    have hper : Function.Periodic (deriv g) T := fun y => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · y) (funext fun z => by simp [g])
    have hd : ContDiff ℝ ∞ (deriv g) := hf.deriv' (n := ∞)
    let f' : C(AddCircle T, ℂ) := ⟨hper.lift, Continuous.quotient_liftOn' hd.continuous _⟩
    rw [energy_eq_add_energy_deriv _ f f'
      fun y => (hf.differentiable (by simp) y).hasDerivAt, Nat.cast_succ, add_sub_cancel_right]
    exact ENNReal.add_ne_top.2
      ⟨ih f hf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih f' hd)⟩

/-- **A smooth function on the circle has finite energy of every order.** -/
theorem energy_ne_top_of_contDiff (s : ℝ) (f : C(AddCircle T, ℂ))
    (hf : ContDiff ℝ ∞ fun y : ℝ => f y) : energy s f ≠ ⊤ :=
  ne_top_of_le_ne_top (energy_natCast_ne_top ⌈s⌉₊ f hf) (energy_mono (Nat.le_ceil s) _)

end SobolevCircle
