/-
The Kapustin–Witten equations and their gauge-fixed linearisation in coordinates.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Kapustin–Witten equations in coordinates

In oriented coordinates `x⁰, …, x³` of a four-manifold, with Gram matrix `g` of the metric, a
connection and a one-form with values in the adjoint bundle have components `A μ`, `φ μ` in an
algebra `𝔸` (of matrices), whose commutator is the bracket.  The equations are
`F − φ ∧ φ + ⋆ d_A φ = 0`, `d_A ⋆ φ = 0`.  Both they and their linearisation with gauge fixing
depend only on the first jets of the fields at a point, and are written on these.

## Main definitions

* `KapustinWitten.jetEquations`: the left sides of the two equations as functions of the jets.
* `KapustinWitten.jetLinearization`: their linearisation at the values `(A, φ)`, augmented by the
  formal adjoint of `u ↦ (d_A u, [φ, u])`.

The equations of fields on a four-manifold are `KapustinWitten.equations`, their linearisation is
`KapustinWitten.linearization`; both use these formulas with the data of a chart.
-/

open Matrix

noncomputable section

namespace KapustinWitten

/-- Points of the coordinate space `ℝ⁴`, the last coordinate being normal in a boundary chart. -/
abbrev Coord : Type := Fin 4 → ℝ

/-- First jets of a one-form with values in `𝔸` at a point: the components `p ν` and their
partial derivatives `q μ ν = ∂_μ p_ν`. -/
abbrev OneJet (𝔸 : Type*) : Type _ := (Fin 4 → 𝔸) × (Fin 4 → Fin 4 → 𝔸)

/-- The values of the augmented linearisation: a two-form, and two scalars, that of the four-form
`d_A ⋆ φ` against the volume form and that of the gauge condition. -/
abbrev Target (𝔸 : Type*) : Type _ := (Fin 4 → Fin 4 → 𝔸) × 𝔸 × 𝔸

/-- The totally antisymmetric symbol with value `1` at `(0, 1, 2, 3)`. -/
def leviCivita (s : Fin 4 → Fin 4) : ℝ :=
  ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix s id).det

variable {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸]

/-- The Hodge star on two-forms of the metric with Gram matrix `g`:
`(⋆ω)_{αβ} = ½ √(det g) ∑ ε_{αβγδ} g^{γκ} g^{δλ} ω_{κλ}`. -/
def starTwo (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) (α β : Fin 4) : 𝔸 :=
  (Real.sqrt g.det / 2) • ∑ γ, ∑ δ, ∑ κ, ∑ l,
    (leviCivita ![α, β, γ, δ] * g⁻¹ γ κ * g⁻¹ δ l) • ω κ l

/-- The coefficient `(det g)^(-1/2) ∂_μ ((det g)^(1/2) g^{μν})` of the divergence, for a field
`g` of Gram matrices, at `x`; derivatives are taken within `s`. -/
def divCoeff (g : Coord → Matrix (Fin 4) (Fin 4) ℝ) (s : Set Coord) (x : Coord) (ν : Fin 4) : ℝ :=
  (Real.sqrt (g x).det)⁻¹ *
    ∑ μ, fderivWithin ℝ (fun z => Real.sqrt (g z).det * (g z)⁻¹ μ ν) s x (Pi.single μ 1)

/-- The covariant divergence `∇_A^μ p_μ` of a one-form from its jet, for the inverse metric
`h` and the coefficients `c` of `KapustinWitten.divCoeff`. -/
def divergence (h : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A : Fin 4 → 𝔸) (j : OneJet 𝔸) :
    𝔸 :=
  ∑ ν, c ν • j.1 ν + ∑ μ, ∑ ν, h μ ν • (j.2 μ ν + (A μ * j.1 ν - j.1 ν * A μ))

/-- The formula for the left sides of the equations at parameter `t = 1`: for the Gram matrix `g`
at the point, the coefficients `c` of `KapustinWitten.divCoeff` there and the jets of `A` and `φ`,
the components of `F_A − φ ∧ φ + ⋆ d_A φ` and the divergence `D_μ φ^μ`. -/
def jetEquations (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : OneJet 𝔸) :
    (Fin 4 → Fin 4 → 𝔸) × 𝔸 :=
  (fun μ ν => A.2 μ ν - A.2 ν μ + (A.1 μ * A.1 ν - A.1 ν * A.1 μ) -
      (φ.1 μ * φ.1 ν - φ.1 ν * φ.1 μ) +
      starTwo g (fun κ l => φ.2 κ l - φ.2 l κ + (A.1 κ * φ.1 l - φ.1 l * A.1 κ) -
        (A.1 l * φ.1 κ - φ.1 κ * A.1 l)) μ ν,
    divergence g⁻¹ c A.1 φ)

/-- The formula for the derivative of `KapustinWitten.jetEquations` at the values `A`, `φ` on the
jets of `(a, ϕ)`, followed by `−∇_A^μ a_μ − [φ^μ, ϕ_μ]`. -/
def jetLinearization (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (j : OneJet 𝔸 × OneJet 𝔸) : Target 𝔸 :=
  (fun μ ν => j.1.2 μ ν - j.1.2 ν μ + (A μ * j.1.1 ν - j.1.1 ν * A μ) -
      (A ν * j.1.1 μ - j.1.1 μ * A ν) -
      ((φ μ * j.2.1 ν - j.2.1 ν * φ μ) - (φ ν * j.2.1 μ - j.2.1 μ * φ ν)) +
      starTwo g (fun κ l => j.2.2 κ l - j.2.2 l κ + (A κ * j.2.1 l - j.2.1 l * A κ) -
        (A l * j.2.1 κ - j.2.1 κ * A l) + ((j.1.1 κ * φ l - φ l * j.1.1 κ) -
        (j.1.1 l * φ κ - φ κ * j.1.1 l))) μ ν,
    divergence g⁻¹ c A j.2 + ∑ μ, ∑ ν, g⁻¹ μ ν • (j.1.1 μ * φ ν - φ ν * j.1.1 μ),
    -(divergence g⁻¹ c A j.1 + ∑ μ, ∑ ν, g⁻¹ μ ν • (φ μ * j.2.1 ν - j.2.1 ν * φ μ)))

end KapustinWitten

end
