/-
Functions and forms on the 3-sphere of unit quaternions, in the left-invariant frame.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The left-invariant frame on the 3-sphere of unit quaternions

The 3-sphere is the group of unit quaternions, oriented as the boundary of the unit ball of the
quaternions.  Its tangent bundle is trivialised by the positively oriented frame of the
left-invariant vector fields `e₁, e₂, e₃`, the velocities of the flows `x ↦ x exp(s i)`,
`x ↦ x exp(s j)`, `x ↦ x exp(s k)`; they satisfy `[e₁, e₂] = 2 e₃` and its cyclic permutations.

A function on (an open subset of) the sphere is a function on the quaternions, of which only the
values on the sphere are used.  A 1-form with values in the quaternions is given by its three
components `b a = b(e_a)`, a 2-form by the components `β a = β(e_{a+1}, e_{a+2})` with indices
modulo 3, and a 3-form by its coefficient on `(e₁, e₂, e₃)`.

## Main definitions

* `SingularInstanton.imUnit`: the imaginary units `i`, `j`, `k`.
* `SingularInstanton.Form`, `SingularInstanton.Pair`, `SingularInstanton.PairPath`,
  `SingularInstanton.Gram`: the types of forms, of pairs of a function and a form, of paths of
  such pairs, and of Gram matrices of metrics in the frame.
* `SingularInstanton.frameDeriv`: the derivative of a function along `e_a`.
* `SingularInstanton.SmoothOn`: smoothness of a function on an open subset of the sphere.
-/

open scoped Quaternion ContDiff

noncomputable section

namespace SingularInstanton

/-- The imaginary units `i`, `j`, `k` of the quaternions, numbered `0`, `1`, `2`. -/
def imUnit (a : Fin 3) : ℍ[ℝ] := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] a

/-- A 1-form on the unit quaternions with values in the quaternions, given by its components
`b a = b(e_a)` in the left-invariant frame; also a 2-form, given by its components
`β a = β(e_{a+1}, e_{a+2})`, and a connection form. -/
abbrev Form : Type := Fin 3 → ℍ[ℝ] → ℍ[ℝ]

/-- A pair `(γ, b)` of a function and a 1-form on the unit quaternions, with values in the
quaternions. -/
abbrev Pair : Type := (ℍ[ℝ] → ℍ[ℝ]) × Form

/-- A path of pairs of a function and a 1-form, that is, a section over the cylinder `ℝ × S³` in
temporal gauge: the value at the time `t` is the pair `(γ(t), b(t))` of the 1-form
`γ dt + b`. -/
abbrev PairPath : Type := ℝ → Pair

/-- A field of `3 × 3` real matrices on the unit quaternions: the Gram matrix
`G_{ab} = g(e_a, e_b)` of a Riemannian metric `g` in the left-invariant frame. -/
abbrev Gram : Type := ℍ[ℝ] → Matrix (Fin 3) (Fin 3) ℝ

/-- The derivative at `x` of a function `f` on the unit quaternions along the left-invariant
vector field `e_a`: the derivative at `s = 0` of `f (x (cos s + sin s u))` for the imaginary unit
`u = imUnit a`. -/
def frameDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 3) (f : ℍ[ℝ] → F)
    (x : ℍ[ℝ]) : F :=
  deriv (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) 0

/-- A function on the unit quaternions is smooth on the open subset `V` of the sphere: its
extension to the cone over `V` that is constant along rays is smooth. -/
def SmoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℍ[ℝ] → F)
    (V : Set ℍ[ℝ]) : Prop :=
  ContDiffOn ℝ ∞ (fun x => f (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V}

end SingularInstanton
