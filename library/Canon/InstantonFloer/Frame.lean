/-
Connections on the trivial `SU(2)` bundle over open subsets of the 3-sphere of unit quaternions,
written in the left-invariant frame: curvature, gauge transformations and holonomy.
-/
import Canon.InstantonFloer.UnitQuaternion
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Connections over the 3-sphere in the left-invariant frame

A connection on the trivial `SU(2)` bundle over (an open subset of) the 3-sphere of unit
quaternions is `d + A` for a 1-form `A` with values in the Lie algebra of `SU(2)`, the imaginary
quaternions with the commutator bracket.  Forms are given by their components in the
left-invariant frame `e₁, e₂, e₃` of `Canon.InstantonFloer.UnitQuaternion`: a 1-form by
`b a = b(e_a)`, a 2-form by `β a = β(e_{a+1}, e_{a+2})` with indices modulo 3, and a 3-form by
its coefficient on `(e₁, e₂, e₃)`.

## Main definitions

* `SingularInstanton.curvatureForm`: the curvature `dA + ½ [A ∧ A]`.
* `SingularInstanton.gaugeTransform`: the action `A^g = g⁻¹ A g + g⁻¹ dg` of a gauge transformation.
* `SingularInstanton.holonomyAround`: the holonomy of a connection around a closed curve.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

/-- The curvature `F_A = dA + ½ [A ∧ A]` of the connection `d + A` on the trivial `SU(2)` bundle
over the 3-sphere of unit quaternions.  The connection form is given by its components
`A a = A(e_a)` in the left-invariant frame, with values in the quaternions, and the value is the
component `F_A(e_{a+1}, e_{a+2})` of the curvature (indices modulo 3), namely
`e_{a+1}(A_{a+2}) - e_{a+2}(A_{a+1}) - 2 A_a + [A_{a+1}, A_{a+2}]`.  The components may be any
functions on the quaternions; a derivative that does not exist is `0`, as in Mathlib. -/
def curvatureForm (A : Form) (a : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  frameDeriv (a + 1) (A (a + 2)) x - frameDeriv (a + 2) (A (a + 1)) x - (2 : ℝ) • A a x +
    ⁅A (a + 1) x, A (a + 2) x⁆

/-- The action of a gauge transformation `g`, a function with values in the unit quaternions, on
a connection form: `A^g = g⁻¹ A g + g⁻¹ dg`, in components `g⁻¹ A_a g + g⁻¹ e_a(g)`.  The
formula is taken for any function `g`: the inverse of `0` is `0` and a derivative that does not
exist is `0`, as in Mathlib. -/
def gaugeTransform (g : ℍ[ℝ] → ℍ[ℝ]) (A : Form) (a : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  (g x)⁻¹ * A a x * g x + (g x)⁻¹ * frameDeriv a g x

/-- The value of the connection form `A` on the velocity of the curve `c` on the sphere at time
`τ`: the velocity is `c(τ) w` for the imaginary quaternion `w = c(τ)* c'(τ)`, with components
`w = w₁ i + w₂ j + w₃ k` in the left-invariant frame, and the value is `∑ₐ wₐ A_a(c(τ))`. -/
def alongCurve (A : Form) (c : ℝ → ℍ[ℝ]) (τ : ℝ) : ℍ[ℝ] :=
  (star (c τ) * deriv c τ).imI • A 0 (c τ) + (star (c τ) * deriv c τ).imJ • A 1 (c τ) +
    (star (c τ) * deriv c τ).imK • A 2 (c τ)

/-- The function `u` is a parallel transport of the connection `d + A` along the curve `c` over
the interval `[0, T]`: it starts at `1` and solves `u' = -A(c') u` there, with one-sided
derivatives at the two ends. -/
def IsTransport (A : Form) (c : ℝ → ℍ[ℝ]) (T : ℝ) (u : ℝ → ℍ[ℝ]) : Prop :=
  u 0 = 1 ∧ ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u (-(alongCurve A c τ) * u τ) (Set.Icc 0 T) τ

/-- The parallel transport of the connection `d + A` along the curve `c` from the time `0` to the
time `T`: the value at `T` of the solution `u` of `u' = -A(c') u` on `[0, T]` with `u(0) = 1`.  It
is `1` unless the solutions exist and have one and the same value at `T`. -/
def transport (A : Form) (c : ℝ → ℍ[ℝ]) (T : ℝ) : ℍ[ℝ] :=
  open Classical in
  if h : ∃! w, ∃ u, IsTransport A c T u ∧ u T = w then h.choose else 1

/-- The holonomy of the connection `d + A` around the closed curve `c : [0, 2π] → S³`, starting
at `c 0`: the parallel transport along `c` from `0` to `2π`, that is, the value at `2π` of the
solution `u` of `u' = -A(c') u` with `u(0) = 1`.  It is `1` unless the solutions on `[0, 2π]`
exist and have one and the same value at `2π`, which can fail only for a discontinuous `A(c')`.
With this convention the holonomy `h` of `A` becomes `g(c 0)⁻¹ h g(c 0)` for `A^g`. -/
def holonomyAround (A : Form) (c : ℝ → ℍ[ℝ]) : ℍ[ℝ] :=
  transport A c (2 * Real.pi)

end SingularInstanton
