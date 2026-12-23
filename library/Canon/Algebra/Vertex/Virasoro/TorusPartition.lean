/-
The torus partition function of a two-dimensional conformal field theory.
-/
import Canon.Algebra.Vertex.Virasoro.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The torus partition function

The state space `H` of a two-dimensional conformal field theory carries two commuting actions of
the Virasoro algebra, that is, it is a module over `VirasoroAlgebra × VirasoroAlgebra`; the
central elements act as the left and right central charges `c` and `c̄`.  The zero modes `L₀` and
`L̄₀` give the Hamiltonian `H_op = L₀ + L̄₀ - (c + c̄)/24` and the rotation generator
`P = L₀ - L̄₀ - (c - c̄)/24`.  Sewing the two ends of an annulus of length `t`, rotated by the
angle `θ`, gives the torus of modular parameter `τ` with `2πiτ = -t + iθ`, and the amplitude of
that torus is the trace of `e^{iθP} e^{-tH_op}` over `H`.

## Main definitions

* `VirasoroAlgebra.HasCentralCharges H c c̄`: the two central elements act on `H` as `c`, `c̄`.
* `VirasoroAlgebra.hamiltonian H c c̄`, `VirasoroAlgebra.rotationGenerator H c c̄`: the operators
  `H_op` and `P`.
* `VirasoroAlgebra.torusPartitionFunction`: the function `τ ↦ Z(τ)` on the upper half-plane.
-/

noncomputable section

namespace VirasoroAlgebra

open scoped UpperHalfPlane

variable (H : Type*) [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]

/-- The module `H` over two commuting copies of the Virasoro algebra has left central charge `c`
and right central charge `c̄`: the central element of the first (holomorphic) copy acts on `H` as
the scalar `c`, and the central element of the second (antiholomorphic) copy as the scalar `c̄`. -/
def HasCentralCharges (c cbar : ℂ) : Prop :=
  (∀ v : H, ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = c • v) ∧
    ∀ v : H, ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = cbar • v

/-- The Hamiltonian `H_op = L₀ + L̄₀ - (c + c̄)/24` on the state space `H`, where `L₀` and `L̄₀`
are the zero modes of the holomorphic and of the antiholomorphic copy of the Virasoro algebra. -/
def hamiltonian (c cbar : ℂ) : Module.End ℂ H :=
  LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L 0, 0) +
    LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (0, L 0) - ((c + cbar) / 24) • 1

/-- The rotation generator `P = L₀ - L̄₀ - (c - c̄)/24` on the state space `H`. -/
def rotationGenerator (c cbar : ℂ) : Module.End ℂ H :=
  LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L 0, 0) -
    LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (0, L 0) - ((c - cbar) / 24) • 1

/-- The torus partition function `Z(τ)` of a two-dimensional conformal field theory with state
space `H`, a module over two commuting copies of the Virasoro algebra with left and right central
charges `c` and `c̄`.  With the Hamiltonian `H_op = L₀ + L̄₀ - (c + c̄)/24` and the rotation
generator `P = L₀ - L̄₀ - (c - c̄)/24`, it is the trace over `H` of `e^{iθP} e^{-tH_op}`, the
amplitude of the annulus of length `t` composed with the rotation by the angle `θ` and sewn along
its two ends, where `q = e^{2πiτ} = e^{-t+iθ}`, so `t = 2π Im τ > 0` and `θ = 2π Re τ`.  The trace
is taken over the joint spectrum of the commuting operators `H_op` and `P`: the pair `(E, p)`
contributes `e^{iθp} e^{-tE}` times the dimension of the joint generalised eigenspace, on which
`e^{iθP} e^{-tH_op}` has exactly this trace.  In terms of `q` this is
`Tr_H (q^{L₀ - c/24} q̄^{L̄₀ - c̄/24})`.

See more: standard textbooks
Convention: a joint generalised eigenspace of infinite dimension counts as `0`, and the value is `0` when the family is not summable; both occur only when the trace does not converge, outside the source's setting. -/
def torusPartitionFunction {c cbar : ℂ} (_hc : HasCentralCharges H c cbar) (τ : ℍ) : ℂ :=
  ∑' p : ℂ × ℂ,
    (Module.finrank ℂ ↥((hamiltonian H c cbar).maxGenEigenspace p.1 ⊓
      (rotationGenerator H c cbar).maxGenEigenspace p.2) : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * τ.re) * p.2 - 2 * Real.pi * τ.im * p.1)

end VirasoroAlgebra
