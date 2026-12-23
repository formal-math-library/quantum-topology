/-
Primary spectra and operator product coefficients of primary fields.
-/
import Canon.Algebra.Vertex.Virasoro.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Operator product coefficients of primary fields

The state space `H` of a two-dimensional conformal field theory is a module over two copies of
the Virasoro algebra.  Its primary states are highest weight vectors for both copies; all other
states are obtained by lowering modes and are called descendants.  A primary field `φ` of weights
`(h, h̄)` applied to the state of a primary field `φ_β` is a series in `z`, `z̄`, and the operator
product of the two fields is this series: the coefficient of the primary state `|γ⟩` in it is the
coefficient of `φ_γ` in the product `φ(z, z̄) φ_β(w, w̄)`, the translation invariant form of which
has `z - w` in place of `z`.

## Main definitions

* `VirasoroAlgebra.descendantSpace H`: the span of the images of the lowering modes.
* `VirasoroAlgebra.IsPrimarySpectrum h hbar v`: the states `v α`, of weights `(h α, hbar α)`, are
  primary, generate `H` and span a complement of the descendants.
* `VirasoroAlgebra.coupling`: the coefficient of a primary state in a field applied to another
  primary state, at the exponents that the weights fix.
* `VirasoroAlgebra.IsExchangeSymmetric hv φ`: exchanging two of the fields changes their couplings
  only by the sign that locality prescribes.
* `VirasoroAlgebra.IsPrimaryFieldTheory h hbar v φ one`: a primary spectrum with a primary field
  for each label, the fields creating their states from the vacuum `v one` and local with one
  another in the primary components of their products.
* `VirasoroAlgebra.opeCoeff`: the operator product coefficients.
-/

noncomputable section

namespace VirasoroAlgebra

variable (H : Type*) [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]

/-- The span of the descendants in a module over two copies of the Virasoro algebra: of all
`L_{-n} v` and `L̄_{-n} v` with `n > 0`. -/
def descendantSpace : Submodule ℂ H :=
  Submodule.span ℂ {x | ∃ n : ℤ, 0 < n ∧ ∃ v : H,
    x = ⁅((L (-n), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∨
      x = ⁅((0, L (-n)) : VirasoroAlgebra × VirasoroAlgebra), v⁆}

variable {Λ : Type*} {H}

/-- The states `v α`, with real weights `h α` and `hbar α`, form the spectrum of primary states of
a two-dimensional conformal field theory on `H`: the two central elements act on `H` by numbers
`c` and `c̄`; each `v α` has the eigenvalues `(h α, hbar α)` under `(L_0, L̄_0)` and is killed by
the positive modes of both copies; the `v α` are linearly independent, span a complement of the
descendants, and generate `H` as a module over the two copies of the Virasoro algebra. -/
def IsPrimarySpectrum (h hbar : Λ → ℝ) (v : Λ → H) : Prop :=
  (∃ c cbar : ℂ, ∀ x : H,
      ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), x⁆ = c • x ∧
        ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), x⁆ = cbar • x) ∧
    (∀ α, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v α⁆ = (h α : ℂ) • v α ∧
      ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v α⁆ = (hbar α : ℂ) • v α) ∧
    (∀ α (n : ℤ), 0 < n → ⁅((L n, 0) : VirasoroAlgebra × VirasoroAlgebra), v α⁆ = 0 ∧
      ⁅((0, L n) : VirasoroAlgebra × VirasoroAlgebra), v α⁆ = 0) ∧
    LinearIndependent ℂ v ∧
    IsCompl (Submodule.span ℂ (Set.range v)) (descendantSpace H) ∧
    LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra) (Set.range v) = ⊤

variable {h hbar : Λ → ℝ} {v : Λ → H}

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- Primary states are linearly independent. -/
theorem IsPrimarySpectrum.linearIndependent (hv : IsPrimarySpectrum h hbar v) :
    LinearIndependent ℂ v :=
  hv.2.2.2.1

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- Primary states span a complement of the descendants. -/
theorem IsPrimarySpectrum.isCompl (hv : IsPrimarySpectrum h hbar v) :
    IsCompl (Submodule.span ℂ (Set.range v)) (descendantSpace H) :=
  hv.2.2.2.2.1

/-- The coordinates of a state on the primary states, modulo descendants. -/
def primaryCoord (hv : IsPrimarySpectrum h hbar v) : H →ₗ[ℂ] (Λ →₀ ℂ) :=
  hv.linearIndependent.repr ∘ₗ
    (Submodule.span ℂ (Set.range v)).projectionOnto (descendantSpace H) hv.isCompl

/-- For a field `φ(z, z̄) = ∑ φ a b z^a z̄^b` of weights `(k, kbar)` and two primary states, the
coefficient of `z^{h_γ - k - h_β} z̄^{h̄_γ - k̄ - h̄_β} |γ⟩` in `φ(z, z̄)|β⟩`, descendants
discarded. -/
def coupling (hv : IsPrimarySpectrum h hbar v) (φ : ℝ → ℝ → Module.End ℂ H) (k kbar : ℝ)
    (β γ : Λ) : ℂ :=
  primaryCoord hv (φ (h γ - k - h β) (hbar γ - kbar - hbar β) (v β)) γ

/-- The coefficient of `z^a z̄^b` in `exp(z L_{-1} + z̄ L̄_{-1}) v`: `L_{-1}^m L̄_{-1}^n v / (m! n!)`
for natural numbers `a = m`, `b = n`, and zero for other exponents. -/
def translationCoeff (v : H) (a b : ℝ) : H :=
  if a = ⌊a⌋₊ ∧ b = ⌊b⌋₊ then
    ((⌊a⌋₊.factorial * ⌊b⌋₊.factorial : ℕ) : ℂ)⁻¹ •
      ((LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L (-1), 0)) ^ ⌊a⌋₊)
        (((LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (0, L (-1))) ^ ⌊b⌋₊) v)
  else 0

/-- The exchange symmetry that locality gives to the couplings of a family of fields with the
weights of a primary spectrum. Each spin `h α - hbar α` is an integer or a half-integer, `σ α / 2`.
The component along `|γ⟩` of `φ_α(z, z̄) φ_β(w, w̄)|0⟩`, translated to `w = 0`, is
`C_{αβ}^γ (z-w)^{h_γ-h_α-h_β} (z̄-w̄)^{h̄_γ-h̄_α-h̄_β}`; for the two orders of mutually local fields,
which differ by `-1` when both spins are half-integers, these agree as single-valued functions
exactly when, for `C_{αβ}^γ ≠ 0`, the difference `s` of the two exponents is an integer and
`C_{αβ}^γ = (-1)^{s + σ_α σ_β} C_{βα}^γ`. -/
def IsExchangeSymmetric (hv : IsPrimarySpectrum h hbar v)
    (φ : Λ → ℝ → ℝ → Module.End ℂ H) : Prop :=
  ∃ σ : Λ → ℤ, (∀ α, 2 * (h α - hbar α) = σ α) ∧
    ∀ α β γ, coupling hv (φ α) (h α) (hbar α) β γ ≠ 0 →
      ∃ s : ℤ, h γ - h α - h β - (hbar γ - hbar α - hbar β) = s ∧
        coupling hv (φ α) (h α) (hbar α) β γ =
          (-1 : ℂ) ^ (s + σ α * σ β) * coupling hv (φ β) (h β) (hbar β) α γ

/-- The families `h`, `hbar`, `v`, `φ` are the weights, states and fields of the primary fields
`φ_α` of a two-dimensional conformal field theory in operator form, with the vacuum label `one`:
the states form a primary spectrum; every `φ α = φ_α(z, z̄)` is a primary field of weights
`(h α, hbar α)`; the field of the vacuum is the identity; every field creates its state from
the vacuum and translates it, `φ_α(z, z̄)|0⟩ = exp(z L_{-1} + z̄ L̄_{-1})|α⟩`; and the primary
components of the product of two fields on the vacuum have the exchange symmetry of local
fields. Associativity of the products is not required. -/
def IsPrimaryFieldTheory (h hbar : Λ → ℝ) (v : Λ → H) (φ : Λ → ℝ → ℝ → Module.End ℂ H)
    (one : Λ) : Prop :=
  IsPrimarySpectrum h hbar v ∧ (∀ α, IsPrimaryField (φ α) (h α) (hbar α)) ∧
    (∀ a b : ℝ, φ one a b = if a = 0 ∧ b = 0 then 1 else 0) ∧
    (∀ α (a b : ℝ), φ α a b (v one) = translationCoeff (v α) a b) ∧
    ∀ hv : IsPrimarySpectrum h hbar v, IsExchangeSymmetric hv φ

/-- The operator product coefficient `C_{αβ}^γ` of three primary fields of a two-dimensional
conformal field theory: in the short distance expansion
`φ_α(z, z̄) φ_β(w, w̄) ∼ ∑_γ C_{αβ}^γ (z-w)^{h_γ-h_α-h_β} (z̄-w̄)^{h̄_γ-h̄_α-h̄_β} φ_γ(w, w̄)
+ descendants` it is the number that multiplies `φ_γ(w, w̄)`.

See more: standard textbooks
Convention: operator form, read at `w = 0` on the vacuum, `φ_β(w, w̄)|0⟩` becoming `|β⟩`: `C_{αβ}^γ` is the coefficient of `z^{h_γ-h_α-h_β} z̄^{h̄_γ-h̄_α-h̄_β}|γ⟩` in `φ_α(z, z̄)|β⟩` modulo descendants; spins are integers or half-integers, two half-integral ones anticommuting; two central charges may differ. -/
def opeCoeff {φ : Λ → ℝ → ℝ → Module.End ℂ H} {one : Λ}
    (hT : IsPrimaryFieldTheory h hbar v φ one) (α β γ : Λ) : ℂ :=
  coupling hT.1 (φ α) (h α) (hbar α) β γ

end VirasoroAlgebra
