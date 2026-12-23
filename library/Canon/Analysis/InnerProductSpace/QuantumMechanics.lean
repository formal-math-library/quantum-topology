import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

open scoped InnerProductSpace LinearAlgebra.Projectivization TensorProduct

noncomputable section

namespace QuantumMechanics

open Complex

/-- Axiom (2): the solution operator `exp (-(i t / ħ) H)` of the Schrödinger equation
`i ħ ∂ψ/∂t = H ψ` for a bounded Hamiltonian `H` and `0 < ħ`, so that
`ψ_t = schrodingerEvolution ħ hħ H t ψ_0`.

Rowell–Wang (§3.2.1, axiom (2), p. 18) describe the time evolution of a state by the
Schrödinger equation with a Hermitian Hamiltonian `H`, and give this exponential as its solution.

The hypothesis `0 < ħ`: the printed solution divides by `ħ`, and the page prints no range for
`ħ`. That `ħ` is asked positive, and not only non-zero, is a convention of this library; the
sources do not settle it. Without a hypothesis the body at `ħ = 0` would be the identity for
every `H` and `t` (Lean's `t / 0 = 0`), which does not solve the printed equation.

Wider than the page in two respects. The page works in finite dimension; here `E` is any
complex Hilbert space and `H` any bounded operator on it.
The page's `H` is Hermitian; here `H` is not asked to be self-adjoint: for a self-adjoint `H` the
value is unitary, for another `H` it is the solution operator of the same equation and need not
be unitary. A statement that needs a unitary evolution carries `IsSelfAdjoint H` itself.
See more: rowell-wang-math-tqc, §3.2.1, unnumbered (von Neumann's axioms).
Catalogue: qt-def-von-neumann-axioms-of-quantum-mechanics. -/
def schrodingerEvolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (ħ : ℝ) (_hħ : 0 < ħ) (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-((t : ℂ) / ħ) * I) • H)

section Measurement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Projective measurement (axiom (3)): measuring the Hermitian operator `M` in the normalised
state `ψ` gives the outcome `μ` with probability `‖P_μ ψ‖²`, where `P_μ` is the orthogonal
projection onto the `μ`-eigenspace of `M`; for a complete `M` with eigenbasis `eᵢ` this is
`|⟨eᵢ, ψ⟩|²` at `μ = λᵢ`.

Rowell–Wang (§3.2.1, axiom (3), pp. 18–19) state the measurement axiom, giving the outcome
probabilities of a measurement of a complete Hermitian operator.

Domain: `M` Hermitian (`M.IsSymmetric`) and `‖ψ‖ = 1`. The type asks neither: the body is the
squared norm of the orthogonal projection of any vector onto an eigenspace of any linear
operator. Outside the domain the value is not a probability. For a non-zero `ψ` it is `‖ψ‖²`
times the value at the unit vector `ψ / ‖ψ‖` (so it depends on the vector, not only on the state
`[ψ]` of axiom (1); on unit vectors it does not change under a unit phase). For an `M` that is not
Hermitian the eigenspaces of different eigenvalues need not be orthogonal, and the values over
the eigenvalues need not add up to `‖ψ‖²`. A statement that calls the value a probability carries
`M.IsSymmetric` and `‖ψ‖ = 1` itself. The page prints the probability for a complete `M` only;
for a Hermitian `M` with a degenerate eigenvalue the body is the squared norm of the projection
onto the whole eigenspace, which the page does not print.
See more: rowell-wang-math-tqc, §3.2.1, unnumbered (within axiom (3)).
Catalogue: qt-def-projective-measurement. -/
def measurementProbability (M : E →ₗ[ℂ] E) (ψ : E) (μ : ℝ) : ℝ :=
  ‖(Module.End.eigenspace M (μ : ℂ)).starProjection ψ‖ ^ 2

/-- A complete (non-degenerate) measurement: a Hermitian operator whose eigenvalues are pairwise
distinct, i.e. every eigenspace has dimension at most one.
See more: rowell-wang-math-tqc, §3.2.1, unnumbered (within axiom (3)).
Catalogue: qt-def-complete-non-degenerate-measurement. -/
def IsCompleteMeasurement (M : E →ₗ[ℂ] E) : Prop :=
  M.IsSymmetric ∧ ∀ μ : ℂ, Module.finrank ℂ (Module.End.eigenspace M μ) ≤ 1

end Measurement

section Entanglement

variable {K : Type*} [Field K] {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)]
  [∀ i, Module K (L i)]

/-- A product (unentangled) state of the composite system `⨂ i, L i`: a state represented by a
pure tensor `⨂ᵢ ψᵢ`.
See more: rowell-wang-math-tqc, p. 19, unnumbered (follows Definition 3.2).
Catalogue: qt-def-product-unentangled-state. -/
def IsProductState (s : ℙ K (⨂[K] i, L i)) : Prop :=
  ∃ (ψ : ∀ i, L i) (h : PiTensorProduct.tprod K ψ ≠ 0), s = Projectivization.mk K _ h

/-- A state of the composite system `⨂ i, L i` is entangled (with respect to this tensor
product decomposition) if it is not of the form `⨂ᵢ ψᵢ`.
See more: rowell-wang-math-tqc, Definition 3.2.
Catalogue: qt-def-entangled-state. -/
def IsEntangled (s : ℙ K (⨂[K] i, L i)) : Prop :=
  ¬ IsProductState s

end Entanglement

/-- The quantum (degeneracy) temperature `T_Q = h ν / k` in kelvin of a particle of frequency
`ν` in hertz, with the exact SI values `h = 6.62607015 × 10⁻³⁴ J s`, `k = 1.380649 × 10⁻²³ J/K`.
See more: rowell-wang-math-tqc, §4.1, unnumbered, prose.
Catalogue: qt-def-quantum-degeneracy-temperature. -/
def quantumTemperature (ν : ℝ) : ℝ :=
  6.62607015e-34 * ν / 1.380649e-23

end QuantumMechanics

namespace ContinuousLinearMap

/-- A Hilbert–Schmidt operator: `∑ᵢ ‖T eᵢ‖² < ∞` for a Hilbert basis `(eᵢ)` of the source
(the sum does not depend on the basis). The source is a Hilbert space: a Hilbert basis exists
only on a complete space, so without `CompleteSpace E` the predicate would hold of no operator.
See more: kitaev-anyons, §C.2 (proof sketch of Theorem C.1), prose.
Catalogue: qt-def-quasi-bounded-operator. -/
def IsHilbertSchmidt {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →L[𝕜] F) : Prop :=
  ∃ (w : Set E) (b : HilbertBasis w 𝕜 E), Summable fun i => ‖T (b i)‖ ^ 2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A trace-class operator: `∑ᵢ ⟨eᵢ, |T| eᵢ⟩ < ∞` for a Hilbert basis `(eᵢ)`, where
`|T| = (T* T)^{1/2}`.
See more: kitaev-anyons, §C.2 (proof sketch of Theorem C.1), prose.
Catalogue: qt-def-quasi-trace-class-operator. -/
def IsTraceClass (T : H →L[ℂ] H) : Prop :=
  ∃ (w : Set H) (b : HilbertBasis w ℂ H), Summable fun i => ⟪b i, CFC.abs T (b i)⟫_ℂ

variable (K : Submodule ℂ H) [K.HasOrthogonalProjection]

/-- Quasi-bounded relative to `H = H₋ ⊕ H₊` (`H₊ = K`, `H₋ = Kᗮ`): the off-diagonal blocks
`B₊₋ = P₊ B P₋` and `B₋₊ = P₋ B P₊` are Hilbert–Schmidt (the diagonal blocks of a bounded `B`
are bounded, and every quasi-bounded operator is bounded).
See more: kitaev-anyons, §C.2 (proof sketch of Theorem C.1), prose.
Catalogue: qt-def-quasi-bounded-operator. -/
def IsQuasiBounded (B : H →L[ℂ] H) : Prop :=
  IsHilbertSchmidt (K.starProjection ∘L B ∘L Kᗮ.starProjection) ∧
    IsHilbertSchmidt (Kᗮ.starProjection ∘L B ∘L K.starProjection)

/-- Quasi-trace-class relative to `H = H₋ ⊕ H₊`: the diagonal blocks `A₊₊`, `A₋₋` are trace
class and the off-diagonal blocks `A₊₋`, `A₋₊` are Hilbert–Schmidt.
See more: kitaev-anyons, §C.2 (proof sketch of Theorem C.1), prose.
Catalogue: qt-def-quasi-trace-class-operator. -/
def IsQuasiTraceClass (A : H →L[ℂ] H) : Prop :=
  IsTraceClass (K.starProjection ∘L A ∘L K.starProjection) ∧
    IsTraceClass (Kᗮ.starProjection ∘L A ∘L Kᗮ.starProjection) ∧ IsQuasiBounded K A

/-- The quasi-trace `Tr A = Tr A₊₊ + Tr A₋₋`, each trace summed over a fixed Hilbert basis of `H`
(basis-independent when `A` is quasi-trace-class).
See more: kitaev-anyons, §C.2 (proof sketch of Theorem C.1), prose.
Catalogue: qt-def-quasi-trace-class-operator. -/
def quasiTrace (A : H →L[ℂ] H) : ℂ :=
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  (∑' i, ⟪b i, (K.starProjection ∘L A ∘L K.starProjection) (b i)⟫_ℂ) +
    ∑' i, ⟪b i, (Kᗮ.starProjection ∘L A ∘L Kᗮ.starProjection) (b i)⟫_ℂ

end ContinuousLinearMap
