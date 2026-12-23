/-
The modular S-matrix of a rational chiral algebra.
-/
import Canon.Algebra.Vertex.Rational
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.LinearAlgebra.Trace

/-!
# The modular S-matrix

The irreducible highest-weight representations of a rational chiral algebra have one-point
functions on the torus, the graded traces of the zero modes.  The substitution `τ ↦ -1/τ` mixes
them through one matrix, up to the weight of the inserted state for Zhu's grading.

## Main definitions

* `CFT.IsModularSMatrix`: the matrix `S` is the modular S-matrix of a chiral algebra, for a list
  of its irreducible highest-weight representations.
-/

open VertexOperator
open scoped UpperHalfPlane MatrixGroups

noncomputable section

universe u w

namespace CFT

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The mode `L_n` of the field of the state `ω`, the coefficient of `z^{-n-2}`. -/
def virasoroMode {M : Type w} [AddCommGroup M] [Module ℂ M] (Y : V →ₗ[ℂ] VertexOperator ℂ M)
    (ω : V) (n : ℤ) : Module.End ℂ M :=
  (Y ω)[[n + 1]]

/-- The operator `T` is the mode `L₋₁` of the field of `ω`. -/
def IsTranslationMode {M : Type w} [AddCommGroup M] [Module ℂ M]
    (Y : V →ₗ[ℂ] VertexOperator ℂ M) (ω : V) (T : Module.End ℂ M) : Prop :=
  virasoroMode Y ω (-1) = T

/-- The state `ω` is a conformal vector of central charge `c` of the vertex algebra `A`: its
modes obey the Virasoro relations, `L₋₁` is the translation, `L₀` is diagonalisable with
natural numbers as eigenvalues and finite-dimensional eigenspaces, and the vacuum is not zero. -/
def IsConformalState (A : VertexAlgebra ℂ V) (ω : V) (c : ℂ) : Prop :=
  (∀ m n : ℤ, virasoroMode A.Y ω m * virasoroMode A.Y ω n -
      virasoroMode A.Y ω n * virasoroMode A.Y ω m =
    ((m - n : ℤ) : ℂ) • virasoroMode A.Y ω (m + n) +
      (if m + n = 0 then c / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) • (1 : Module.End ℂ V)) ∧
    IsTranslationMode A.Y ω A.translation ∧
    ⨆ k : ℕ, Module.End.eigenspace (virasoroMode A.Y ω 0) (k : ℂ) = ⊤ ∧
    (∀ k : ℕ, FiniteDimensional ℂ (Module.End.eigenspace (virasoroMode A.Y ω 0) (k : ℂ))) ∧
    A.vacuum ≠ 0

/-- The fields `Y` make `M` an irreducible highest-weight representation of the vertex algebra
`A` with conformal vector `ω`: the vacuum acts as the identity, the Borcherds identity holds,
`M` is non-zero without proper invariant subspace, and `L₀` is diagonalisable with
finite-dimensional eigenspaces and eigenvalues `h + n` for one `h` and natural numbers `n`. -/
def IsHighestWeightRep (A : VertexAlgebra ℂ V) (ω : V) {M : Type w} [AddCommGroup M]
    [Module ℂ M] (Y : V →ₗ[ℂ] VertexOperator ℂ M) : Prop :=
  (∀ n : ℤ, (Y A.vacuum)[[n]] = if n = -1 then 1 else 0) ∧ BorcherdsIdentity A.Y Y ∧
    Nontrivial M ∧
    (∀ N : Submodule ℂ M, (∀ (a : V) (n : ℤ), ∀ x ∈ N, ((Y a)[[n]]) x ∈ N) → N = ⊥ ∨ N = ⊤) ∧
    (∀ h : ℂ, FiniteDimensional ℂ (Module.End.eigenspace (virasoroMode Y ω 0) h)) ∧
    ∃ h : ℂ, ⨆ n : ℕ, Module.End.eigenspace (virasoroMode Y ω 0) (h + n) = ⊤

/-- The state `∑_{d ∈ s} f d` is written through its parts `f d` of conformal weight `d`. -/
def IsWeightDecomposition (A : VertexAlgebra ℂ V) (ω : V) (s : Finset ℕ) (f : ℕ → V) : Prop :=
  ∀ d ∈ s, virasoroMode A.Y ω 0 (f d) = (d : ℂ) • f d

/-- The zero mode of the state `∑_{d ∈ s} f d`: the sum of the modes `(f d)_(d-1)`. -/
def zeroMode {M : Type w} [AddCommGroup M] [Module ℂ M] (Y : V →ₗ[ℂ] VertexOperator ℂ M)
    (s : Finset ℕ) (f : ℕ → V) : Module.End ℂ M :=
  ∑ d ∈ s, (Y (f d))[[(d : ℤ) - 1]]

open Classical in
/-- The trace of `g` on the eigenspace of `T` at `h`, when `g` preserves it, and `0` otherwise;
zero modes always preserve the eigenspaces of `L₀` of a representation. -/
def eigenTrace {M : Type w} [AddCommGroup M] [Module ℂ M] (T g : Module.End ℂ M) (h : ℂ) : ℂ :=
  if hg : ∀ x ∈ Module.End.eigenspace T h, g x ∈ Module.End.eigenspace T h then
    LinearMap.trace ℂ _ (g.restrict hg)
  else 0

/-- The summand of `Tr g q^{T - c/24}`, `q = exp (2πiτ)`, at the eigenvalue `h` of `T`. -/
def onePointTerm {M : Type w} [AddCommGroup M] [Module ℂ M] (c : ℂ) (T g : Module.End ℂ M)
    (τ : ℍ) (h : ℂ) : ℂ :=
  eigenTrace T g h * Complex.exp (2 * Real.pi * Complex.I * τ * (h - c / 24))

/-- The one-point function `Tr o(v) q^{L₀ - c/24}` of the state `v = ∑_{d ∈ s} f d`. -/
def onePointFunction {M : Type w} [AddCommGroup M] [Module ℂ M] (c : ℂ) (ω : V)
    (Y : V →ₗ[ℂ] VertexOperator ℂ M) (s : Finset ℕ) (f : ℕ → V) (τ : ℍ) : ℂ :=
  ∑' h : ℂ, onePointTerm c (virasoroMode Y ω 0) (zeroMode Y s f) τ h

/-- Zhu's operator `L[0] = L₀ + ∑_{n ≥ 1} (-1)^{n+1} L_n / (n (n + 1))` of the field of `ω`,
whose eigenvalue on a state is the weight for the torus grading. -/
def zhuWeightOperator {M : Type w} [AddCommGroup M] [Module ℂ M]
    (Y : V →ₗ[ℂ] VertexOperator ℂ M) (ω : V) (v : M) : M :=
  virasoroMode Y ω 0 v +
    ∑ᶠ n : ℕ, ((-1 : ℂ) ^ n / ((n + 1) * (n + 2))) • virasoroMode Y ω ((n : ℤ) + 1) v

/-- The functions `χ` transform by `S` in weight `k` under `τ ↦ -1/τ`:
`χ_i(-1/τ) = τ^k ∑_j S_ij χ_j(τ)`. -/
def IsSTransform {ι : Type*} [Fintype ι] (k : ℕ) (χ : ι → ℍ → ℂ) (S : Matrix ι ι ℂ) : Prop :=
  ∀ (i : ι) (τ : ℍ), χ i (ModularGroup.S • τ) = (τ : ℂ) ^ k * ∑ j, S i j * χ j τ

/-- The matrix `S` is the modular S-matrix of the chiral algebra given by the vertex algebra `A`
with conformal vector `ω` of central charge `c`, for the representations `(M i, Y i)`.  These
are irreducible highest-weight representations, finitely many, and every one is isomorphic to
exactly one of them.  Their one-point functions `χ_i(v, τ) = Tr o(v) q^{L₀ - c/24}`, with `o(v)`
the zero mode of `v`, converge, are linearly independent as functions of `(v, τ)`, and for every
`v` of weight `k` for Zhu's grading satisfy `χ_i(v, -1/τ) = τ^k ∑_j S_ij χ_j(v, τ)`.

See more: egno-tensor-categories p.241
See more: egno-tensor-categories p.249
Convention: a chiral algebra is a vertex algebra with non-zero vacuum and conformal vector, `L₀` with natural eigenvalues and finite-dimensional eigenspaces, simplicity not asked; states are given by `L₀`-homogeneous parts; representations live in one universe; the standing assumptions are part of it. -/
def IsModularSMatrix (A : VertexAlgebra ℂ V) (ω : V) (c : ℂ) {ι : Type*} [Fintype ι]
    (M : ι → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (Y : ∀ i, V →ₗ[ℂ] VertexOperator ℂ (M i)) (S : Matrix ι ι ℂ) : Prop :=
  IsConformalState A ω c ∧
    (∀ i, IsHighestWeightRep A ω (Y i)) ∧
    (∀ (N : Type w) [AddCommGroup N] [Module ℂ N] (YN : V →ₗ[ℂ] VertexOperator ℂ N),
      IsHighestWeightRep A ω YN → ∃! i, ∃ e : N ≃ₗ[ℂ] M i,
        ∀ (a : V) (n : ℤ) (x : N), e (((YN a)[[n]]) x) = ((Y i a)[[n]]) (e x)) ∧
    (∀ i s f (τ : ℍ), IsWeightDecomposition A ω s f →
      Summable (onePointTerm c (virasoroMode (Y i) ω 0) (zeroMode (Y i) s f) τ)) ∧
    (∀ a : ι → ℂ, (∀ s f (τ : ℍ), IsWeightDecomposition A ω s f →
      ∑ i, a i * onePointFunction c ω (Y i) s f τ = 0) → a = 0) ∧
    ∀ (s : Finset ℕ) (f : ℕ → V) (k : ℕ), IsWeightDecomposition A ω s f →
      zhuWeightOperator A.Y ω (∑ d ∈ s, f d) = (k : ℂ) • ∑ d ∈ s, f d →
      IsSTransform k (fun i => onePointFunction c ω (Y i) s f) S

end CFT

end
