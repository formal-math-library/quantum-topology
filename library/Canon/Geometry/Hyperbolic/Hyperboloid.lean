import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

noncomputable section

namespace Hyperboloid

def lorentzForm (n : ℕ) : QuadraticForm ℝ (Fin (n + 1) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun i : Fin (n + 1) => if i = 0 then (-1 : ℝ) else 1

def sheet (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | lorentzForm n x = -1 ∧ 0 < x 0}

end Hyperboloid
