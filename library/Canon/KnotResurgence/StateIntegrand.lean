/-
The factors of the state integral of a Neumann–Zagier datum.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.StateIntegral.ComplexDilogarithm

/-!
# The integrand of the state integral of a triangulation

The integrand of the state integral of Dimofte and Garoufalidis, as a function of the logarithmic
shapes `Z` of the tetrahedra, is the exponential of a quadratic form times a quantum dilogarithm for
each tetrahedron.  It is integrated along lines given by the angles of a strict angle structure.

## Main definitions

* `NeumannZagierDatum.tetrahedronDilog`: the quantum dilogarithm of a tetrahedron.
* `NeumannZagierDatum.gaussianFactor`: the exponential factor.
* `NeumannZagierDatum.strictAngles`: the angles of the strict angle structures.
-/

noncomputable section

open Complex

open scoped Matrix Real

namespace NeumannZagierDatum

/-- The quantum dilogarithm `ψ_ħ(Z)` of a tetrahedron with the logarithmic shape `Z`: for
`ħ = 2 π i b²` and `Z = π i + ħ / 2 - 2 π b x` it is Faddeev's `Φ_b(x)`. -/
def tetrahedronDilog (b Z : ℂ) : ℂ :=
  faddeevPhiC b (I * (b + b⁻¹) / 2 - Z / (2 * π * b))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The exponential factor of the integrand as a function of the logarithmic shapes, with the
integer parameters `l` and `m`. -/
def gaussianFactor (b : ℂ) (l m : ι → ℤ) (Z : ι → ℂ) : ℂ :=
  let ħ : ℂ := 2 * π * I * b ^ 2
  exp (((Z ⬝ᵥ D.quadraticMatrix *ᵥ Z) / 2 - (π * I + ħ / 2) *
    (Z ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ))) / ħ +
      ∑ j, (m j / b ^ 2 - l j) * Z j)

/-- The angles `θ` of the strict angle structures, at the edges with the shape parameter `z`. -/
def strictAngles : Set (ι → ℝ) :=
  {θ | ∃ θ'' : ι → ℝ, (∀ j, 0 < θ j ∧ 0 < θ'' j ∧ θ j + θ'' j < π) ∧
    D.A.map (Int.cast : ℤ → ℝ) *ᵥ θ + D.B.map (Int.cast : ℤ → ℝ) *ᵥ θ'' = fun i => π * D.ν i}

end NeumannZagierDatum

end
