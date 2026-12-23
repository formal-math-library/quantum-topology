/-
Gradings of Lagrangian submanifolds of Kähler submanifolds, and degrees of intersection points.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Graded Lagrangian submanifolds

A complex volume form `η`, at each point a complex alternating form of top degree, gives every Lagrangian plane a squared phase
in the circle, `η(v₁, …, v_d)² / |η(v₁, …, v_d)|²` for a real basis `v`.  A grading lifts the
squared phases of a Lagrangian submanifold to real numbers, and two graded Lagrangian planes that
meet transversally have an integer degree.

## Main definitions

* `EmbeddedKahler.HasSquaredPhase η Λ z`, `EmbeddedKahler.IsGrading η L θ`.
* `EmbeddedKahler.HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k`.
-/

open Set
open scoped InnerProductSpace

noncomputable section

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The plane `Λ` has the squared phase `z` for the complex alternating form `η` of top degree
at one point: `η` does not vanish on some real basis of `Λ`, and the square of its value there
divided by the square of the modulus is `z`.  Then the same holds of every real basis, the
orthonormal ones among them (`FurtherTheory.SymplecticKhovanov.phase_eq_of_basis`).  For a
Lagrangian plane it is the same to ask this of every orthonormal basis
(`EmbeddedKahler.hasSquaredPhase_iff_orthonormal`).

See more: seidel-smith-link-invariant-symplectic p.46
Convention: any real basis is allowed in place of an orthonormal one; the square is the same, as a change of real basis multiplies the value by a real number. -/
def HasSquaredPhase (η : E [⋀^Fin d]→ₗ[ℂ] ℂ) (Λ : Submodule ℝ E) (z : Circle) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ Λ, η (fun i => (b i : E)) ≠ 0 ∧
    (z : ℂ) = η (fun i => (b i : E)) ^ 2 / (‖η (fun i => (b i : E))‖ : ℂ) ^ 2

/-- The function `θ` is a grading of the submanifold `L` for the volume forms `η`: it is
continuous on `L` and `exp(2πi θ y)` is the squared phase of the tangent space at each `y`. In other
words `θ` is a continuous lift of the squared phase `α : L → S¹` of the source
(`EmbeddedKahler.exists_phase_isGrading_iff`); if `L` is connected and its first cohomology
vanishes, there is one, unique up to an integer (`EmbeddedKahler.exists_isGrading_iff_add_int`).

See more: seidel-smith-link-invariant-symplectic p.46
Convention: values of `θ` off `L` are not used. -/
def IsGrading (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L : Set E) (θ : E → ℝ) : Prop :=
  ContinuousOn θ L ∧
    ∀ y ∈ L, HasSquaredPhase (η y) (tangent L y) (Circle.exp (2 * Real.pi * θ y))

/-- The transverse Lagrangian planes `Λ₀`, `Λ₁` in the tangent space of `Y` at `y`, with the lifts
`a₀`, `a₁` of their squared phases, have degree `k`: for an orthonormal complex basis `e` of the
tangent space with `Λ₀` the real span of `e` and `Λ₁` that of `exp(iπ α_j) e_j`, `0 < α_j < 1`,
one has `k = a₁ - a₀ + d - ∑ α_j`. Two transverse Lagrangian planes with lifts of their squared
phases have exactly one degree: `FurtherTheory.SymplecticKhovanov.existsUnique_hasMaslovDegree`.

The differences of these degrees are the indices of the holomorphic strips between the points
(`SeidelSmith.hasIndices_of_isRegularPath`), and a small push of a Lagrangian by a Morse function
meets it in points whose degree is the Morse index
(`EmbeddedKahler.IsCompactExactLagrangian.eventually_push`).

See more: seidel-smith-link-invariant-symplectic p.46
Convention: this is the Maslov index normalised so that a small Hamiltonian perturbation of a graded `L` meets it in degrees `0` to `dim L` and so that lowering the second grading by one lowers the degree by one; the source cites it without a formula. -/
def HasMaslovDegree (Y : Set E) (y : E) (Λ₀ : Submodule ℝ E) (a₀ : ℝ) (Λ₁ : Submodule ℝ E)
    (a₁ : ℝ) (k : ℤ) : Prop :=
  ∃ (d : ℕ) (e : Fin d → E) (α : Fin d → ℝ), Orthonormal ℂ e ∧
    (Submodule.span ℂ (range e)).restrictScalars ℝ = tangent Y y ∧
    (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ Λ₀ = Submodule.span ℝ (range e) ∧
    Λ₁ = Submodule.span ℝ
      (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) ∧
    (k : ℝ) = a₁ - a₀ + d - ∑ j, α j

end EmbeddedKahler
