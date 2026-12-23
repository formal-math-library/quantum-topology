/-
Contact forms in coordinates near closed orbits.
-/
import Canon.Manifold3.ReebOrbit
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Contact forms near closed orbits

Near a closed Reeb orbit of period `T` there are coordinates `(t, z)` in `ℝ × ℂ`, of period `T` in
`t`, in which the contact form is `(1 - H) dt + (x dy - y dx) / 2` for a function `H` that vanishes
on the orbit together with its derivative.  The Reeb field has there the direction of
`∂/∂t + i ∇H`, where `∇H` is the gradient in `z`.  If `H` is quadratic in `z` this is the Reeb field
itself, and it is linear in `z`.

## Main definitions

* `EmbeddedContact.Flat.IsContactTube α T ρ Ψ H`: such coordinates.
* `EmbeddedContact.Flat.quadraticPart H`: the quadratic part of `H` in `z`.
* `EmbeddedContact.Flat.flattened δ H`: the function that is quadratic for `‖z‖ ≤ δ` and `H` for
  `‖z‖ ≥ 2 δ`.
* `EmbeddedContact.Flat.IsNormalForm T B`: the normal forms of linear fields.
-/

open Complex Manifold3
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `Ψ` gives coordinates of radius `ρ` near a closed curve of period `T`, in which the
one-form `α` is `(1 - H) dt + (x dy - y dx) / 2`. -/
structure IsContactTube (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (T ρ : ℝ)
    (Ψ : ℝ × ℂ → M) (H : ℝ × ℂ → ℝ) : Prop where
  radius_pos : 0 < ρ
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ {p | ‖p.2‖ < ρ}
  eq_iff (p q : ℝ × ℂ) : ‖p.2‖ < ρ → ‖q.2‖ < ρ →
    (Ψ p = Ψ q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k * T)
  contDiff : ContDiff ℝ ∞ H
  periodic (t : ℝ) (z : ℂ) : H (t + T, z) = H (t, z)
  form_apply (p : ℝ × ℂ) (v : ℝ × ℂ) : ‖p.2‖ < ρ →
    α (Ψ p) (fun _ => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v) = (1 - H p) * v.1 + ⟪I * p.2, v.2⟫ / 2
  apply_zero (t : ℝ) : H (t, 0) = 0
  fderiv_zero (t : ℝ) : fderiv ℝ H (t, 0) = 0

/-- The quadratic part of a function in the second variable, at zero. -/
def quadraticPart (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ :=
  iteratedFDeriv ℝ 2 (fun w => H (p.1, w)) 0 (fun _ => p.2) / 2

/-- The function that is the quadratic part of `H` for `‖z‖ ≤ δ` and `H` for `‖z‖ ≥ 2 δ`. -/
def flattened (δ : ℝ) (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ :=
  quadraticPart H p +
    Real.smoothTransition ((‖p.2‖ ^ 2 / δ ^ 2 - 1) / 3) * (H p - quadraticPart H p)

/-- The linear fields `z ↦ i B(t) z` of period `T` in normal form: a rotation of constant speed, or
the field `λ z̄` seen from a frame that turns by `k` half turns. -/
def IsNormalForm (T : ℝ) (B : ℝ → ℂ →L[ℝ] ℂ) : Prop :=
  (∃ ν : ℝ, ∀ t z, B t z = ν * z) ∨
    ∃ (k : ℤ) (l : ℝ), 0 < l ∧ ∀ t z, I * B t z = I * (Real.pi * k / T : ℝ) * z +
      l * exp (2 * Real.pi * k * t / T * I) * (starRingEnd ℂ) z

end EmbeddedContact.Flat
