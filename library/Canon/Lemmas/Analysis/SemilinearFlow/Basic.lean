/-
Semilinear flows in a Hilbert space, with an action of the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ClearWeights

/-!
# Semilinear flows

Let `D` be a diagonal operator on a Hilbert space whose eigenvalues leave every bounded set in both
directions, and let `N` be a smooth map.  The equation `y' + D y + N y = 0` has no solutions for
most initial values, but its solutions on the whole line are like those of the gradient flow of a
Morse function.  The circle may act on the space by isometries which keep the equation, so that
rest points come in circles.

## Main definitions

* `SemilinearFlow.IsCircleAction b lam J`: actions of the circle with the generator `J`.
* `SemilinearFlow.IsHyperbolicAt b lam J N x`: rest points which are non-degenerate modulo the
  circle.
* `SemilinearFlow.IsFlowLine b lam N x x' y`: solutions on the line with limits.
* `SemilinearFlow.IsLinearSolution b lam J N y f v`: solutions of the linearised equation, made
  non-degenerate along the circles.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)
  (lam : ι → ℝ) (J : H →L[ℝ] H) (N : H → H)

/-- The rotation by the angle `θ`. -/
def rotate (θ : ℝ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H + Real.sin θ • J + (1 - Real.cos θ) • J ∘L J

/-- The operator `J` generates an action of the circle by isometries, which commutes with the
diagonal operator. -/
structure IsCircleAction : Prop where
  inner_left (x y : H) : ⟪J x, y⟫ = -⟪x, J y⟫
  apply_apply_apply (x : H) : J (J (J x)) = -J x
  isDiagonal {x p : H} : IsDiagonal b lam x p → IsDiagonal b lam (J x) (J p)

/-- The derivative of `N` at `x`, with a term which is one on the circle through `x`. -/
def linearTerm (x : H) : H →L[ℝ] H :=
  fderiv ℝ N x + (innerSL ℝ (J x)).smulRight (J x)

/-- The point `x` is a rest point, *hyperbolic modulo the circle*. -/
def IsHyperbolicAt (x : H) : Prop :=
  IsDiagonal b lam x (-N x) ∧ J x ≠ 0 ∧ ∀ ω, ¬ IsEigenvalueAt b lam (linearTerm J N x) 0 ω

/-- The path `y` is a flow line from `x` to `x'`. -/
structure IsFlowLine (x x' : H) (y : ℝ → H) : Prop where
  continuous : Continuous y
  isSolution : IsSolution b lam (fun t => -N (y t)) y
  tendsto_atBot : Tendsto y atBot (𝓝 x)
  tendsto_atTop : Tendsto y atTop (𝓝 x')

/-- The path `v` solves the linearised equation along `y` with the right side `f`, where the
directions of the circles are made stable. -/
def IsLinearSolution (y f v : ℝ → H) : Prop :=
  IsSolution b lam (fun t => f t - linearTerm J N (y t) (v t)) v

end SemilinearFlow
