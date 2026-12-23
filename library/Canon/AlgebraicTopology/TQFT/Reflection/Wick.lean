import Canon.AlgebraicTopology.TQFT.Reflection.Basic
import Mathlib.Analysis.InnerProductSpace.LinearPMap

open Complex
open scoped ComplexOrder InnerProductSpace ComplexConjugate

noncomputable section

/-- A quantum mechanical system on a separable complex Hilbert space `H`: Planck's constant
`ℏ > 0`, a self-adjoint (possibly unbounded) Hamiltonian, and the strongly continuous unitary
group `U_t = e^{-itH/ℏ}` of time translations, i.e. whose generator `lim (U_t x - x)/t` exists
exactly on the domain of `H`, where it is `-(i/ℏ) H x`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.1, unnumbered (opening paragraph).
See more: freed-cobordism-hypothesis, equation (3.1), p. 8.
Catalogue: qt-def-quantum-mechanical-system-hamiltonian-formalism. -/
structure QuantumMechanicalSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] where
  /-- Planck's constant `ℏ`. -/
  planck : ℝ
  planck_pos : 0 < planck
  /-- The Hamiltonian, a densely defined operator. -/
  hamiltonian : H →ₗ.[ℂ] H
  isSelfAdjoint_hamiltonian : IsSelfAdjoint hamiltonian
  /-- The time evolution `t ↦ U_t = e^{-itH/ℏ}`. -/
  evolution : ℝ → unitary (H →L[ℂ] H)
  evolution_zero : evolution 0 = 1
  evolution_add : ∀ s t, evolution (s + t) = evolution s * evolution t
  continuous_evolution : ∀ x, Continuous fun t => (evolution t : H →L[ℂ] H) x
  hasDerivAt_evolution_iff : ∀ x v, HasDerivAt (fun t => (evolution t : H →L[ℂ] H) x) v 0 ↔
    ∃ hx : x ∈ hamiltonian.domain, v = -(I / planck) • hamiltonian ⟨x, hx⟩

namespace QuantumMechanicalSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- Positivity of energy: the Hamiltonian is nonnegative, `0 ≤ Re ⟪x, H x⟫` on its domain.
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.1, unnumbered (opening paragraph).
See more: freed-cobordism-hypothesis, equation (3.1), p. 8.
Catalogue: qt-def-quantum-mechanical-system-hamiltonian-formalism. -/
def HasPositiveEnergy (Q : QuantumMechanicalSystem H) : Prop :=
  ∀ x : Q.hamiltonian.domain, 0 ≤ re ⟪(x : H), Q.hamiltonian x⟫_ℂ

/-- Wick rotation data: the holomorphic semigroup `z ↦ e^{-izH/ℏ}` on the closed lower half-plane
`Im z ≤ 0`, contractive, holomorphic in norm on `Im z < 0`, strongly continuous up to the real
axis, with boundary value the real-time evolution. (It is unique when it exists, and exists
exactly under positivity of energy.) Values off the closed lower half-plane carry no meaning.
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.1, unnumbered (sentence after
eq. 3.2).
See more: freed-cobordism-hypothesis, p. 9, prose, unnumbered.
Catalogue: qt-def-wick-rotation. -/
structure WickRotation (Q : QuantumMechanicalSystem H) where
  /-- The holomorphic semigroup `z ↦ e^{-izH/ℏ}`, `Im z ≤ 0`. -/
  toFun : ℂ → H →L[ℂ] H
  toFun_ofReal : ∀ t : ℝ, toFun t = Q.evolution t
  toFun_add : ∀ z w : ℂ, z.im ≤ 0 → w.im ≤ 0 → toFun (z + w) = toFun z * toFun w
  norm_toFun_le : ∀ z : ℂ, z.im ≤ 0 → ‖toFun z‖ ≤ 1
  differentiableOn : DifferentiableOn ℂ toFun {z | z.im < 0}
  continuousOn : ∀ x, ContinuousOn (fun z => toFun z x) {z | z.im ≤ 0}

/-- The Wick-rotated (imaginary-time) evolution `τ ↦ e^{-τH/ℏ}`, the value at `z = -iτ`
(meaningful for `τ ≥ 0`).
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.1, unnumbered (sentence after
eq. 3.2).
See more: freed-cobordism-hypothesis, p. 9, prose, unnumbered.
Catalogue: qt-def-wick-rotation. -/
def WickRotation.imaginaryTimeEvolution {Q : QuantumMechanicalSystem H} (W : Q.WickRotation)
    (τ : ℝ) : H →L[ℂ] H :=
  W.toFun (-(τ * I))

end QuantumMechanicalSystem

/-- Euclidean correlation functions on `Eⁿ`: a type of local operators, for every unit normal `ν`
the action `Θ_ν` on operators of the reflection in the hyperplane `ν^⊥` (an involution; it depends
on `ν`, e.g. through tensor indices of the operators), and the correlation `⟨O₁(x₁) ⋯ O_k(x_k)⟩`
of every finite family of insertions.
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.2, unnumbered (eq. 3.8-3.10).
Catalogue: qt-def-reflection-positivity-2. -/
structure EuclideanCorrelations (n : ℕ) where
  /-- The local operators. -/
  Op : Type
  /-- The reflection `Θ_ν` of operators in the hyperplane with unit normal `ν`. -/
  reflectOp : EuclideanSpace ℝ (Fin n) → Op → Op
  reflectOp_involutive : ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → Function.Involutive (reflectOp ν)
  /-- The correlation functions. -/
  corr : (k : ℕ) → (Fin k → Op × EuclideanSpace ℝ (Fin n)) → ℂ

namespace EuclideanCorrelations

variable {n : ℕ}

/-- The reflected insertion `σ(O(x)) = (Θ_ν O)(σx)`, `σx = x - 2(⟪ν, x⟫ - c)ν` the reflection across
the hyperplane `Π = {⟪ν, x⟫ = c}` (`ν` a unit normal, the arrow of time).
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.2, unnumbered (eq. 3.8-3.10).
Catalogue: qt-def-reflection-positivity-2. -/
def reflect (T : EuclideanCorrelations n) (ν : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (p : T.Op × EuclideanSpace ℝ (Fin n)) : T.Op × EuclideanSpace ℝ (Fin n) :=
  (T.reflectOp ν p.1, p.2 - (2 * (⟪ν, p.2⟫_ℝ - c)) • ν)

/-- Osterwalder–Schrader reflection positivity with respect to the fixed hyperplane
`Π = {⟪ν, x⟫ = c}`, `ν` a unit normal (`‖ν‖ = 1` is part of the condition): for insertions in the
open half-space `E₊ = {c < ⟪ν, x⟫}`, reflection `⟨σ(O)⟩ = conj ⟨O⟩`, and positivity
`∑ⱼₗ conj aⱼ aₗ ⟨σ(Oⱼ) Oₗ⟩ ≥ 0` (real and nonnegative) for finite combinations.
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.2, unnumbered (eq. 3.8-3.10).
Catalogue: qt-def-reflection-positivity-2. -/
def IsReflectionPositive (T : EuclideanCorrelations n) (ν : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Prop :=
  ‖ν‖ = 1 ∧
    (∀ (k : ℕ) (F : Fin k → T.Op × EuclideanSpace ℝ (Fin n)), (∀ i, c < ⟪ν, (F i).2⟫_ℝ) →
      T.corr k (T.reflect ν c ∘ F) = conj (T.corr k F)) ∧
    ∀ (m : ℕ) (k : Fin m → ℕ) (F : ∀ j, Fin (k j) → T.Op × EuclideanSpace ℝ (Fin n))
      (a : Fin m → ℂ), (∀ j i, c < ⟪ν, (F j i).2⟫_ℝ) →
      0 ≤ ∑ j, ∑ l, conj (a j) * a l * T.corr (k j + k l) (Fin.append (T.reflect ν c ∘ F j) (F l))

end EuclideanCorrelations
