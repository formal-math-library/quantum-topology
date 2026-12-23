/-
Functions of a real variable that are piecewise continuously differentiable on an interval.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Piecewise continuously differentiable functions

A function `f` of a real variable is piecewise `C¹` on an interval `[a, b]` when the interval can
be cut into finitely many closed intervals on each of which `f` is continuously differentiable,
one-sided derivatives being taken at the ends.  Such a function is continuous on `[a, b]`.

## Main definitions

* `IsPiecewiseContDiffOn f a b`: `f` is piecewise `C¹` on `[a, b]`.
-/

/-- The function `f` is piecewise `C¹` on the interval `[a, b]`: there are finitely many points
`a = τ 0 ≤ τ 1 ≤ ⋯ ≤ τ m = b` such that on each interval `[τ i, τ (i + 1)]` the function is
continuously differentiable, the derivatives at the two ends being one-sided.  In particular `f` is
continuous on `[a, b]`.

See more: standard textbooks
Convention: the interval is closed and `f` is continuous at the points of division, as it is `C¹` on both closed pieces that meet there; points of division may be repeated; for `b < a` no function is piecewise `C¹`. -/
def IsPiecewiseContDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F)
    (a b : ℝ) : Prop :=
  ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), Monotone τ ∧ τ 0 = a ∧ τ (Fin.last m) = b ∧
    ∀ i : Fin m, ContDiffOn ℝ 1 f (Set.Icc (τ i.castSucc) (τ i.succ))
