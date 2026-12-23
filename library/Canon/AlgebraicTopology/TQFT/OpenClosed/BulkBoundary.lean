import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.Topology.Covering.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open TensorProduct
open scoped Manifold

noncomputable section

universe u v w

namespace OpenClosedTFT

variable {L : Type w}

section Algebraic

variable {M N : Type v} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {H : L → L → Type v} [∀ a b, AddCommGroup (H a b)] [∀ a b, Module ℂ (H a b)]
  {ι κ : Type*}

/-- The bulk-boundary coefficients `e^α_i(a)`: `e(a)|φ_i⟩ = Σ_α e^α_i(a) |ψ_α^a⟩`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.3, unnumbered and
eq. (12).
Catalogue: qt-con-bulk-boundary-map. -/
def bulkBoundaryCoeff (e : M →ₗ[ℂ] N) (φ : Module.Basis ι ℂ M) (ψ : Module.Basis κ ℂ N) (i : ι)
    (α : κ) : ℂ :=
  ψ.repr (e (φ i)) α

/-- The bulk-boundary expansion `E(ab) = g(aab) ∘ e(a) ∘ g⁻¹` from bulk operators (the range of the
injective bulk state-operator map `g`) to operators on `H_ab`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.3, eq. (13)-(14).
Catalogue: qt-con-bulk-boundary-expansion. -/
def bulkBoundaryExpansion (C : M →ₗ[ℂ] M →ₗ[ℂ] M) (hC : Function.Injective (stateOperator C))
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (e : ∀ a, M →ₗ[ℂ] H a a) (a b : L) :
    LinearMap.range (stateOperator C) →ₗ[ℂ] Module.End ℂ (H a b) :=
  boundaryStateOperator B a a b ∘ₗ e a ∘ₗ (LinearEquiv.ofInjective _ hC).symm.toLinearMap

/-- The bulk metric coefficients `η_ij = η(φ_i, φ_j)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.4, eq. (22)-(25).
Catalogue: qt-def-metric-coefficients-and-dual-functionals. -/
def bulkMetricCoeff (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (φ : Module.Basis ι ℂ M) (i j : ι) : ℂ :=
  η (φ i) (φ j)

/-- The bulk bra `⟨φ_i| = η(φ_i, ·) ∈ H*`, so `⟨φ_i|φ_j⟩ = η_ij`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.4, eq. (22)-(25).
Catalogue: qt-def-metric-coefficients-and-dual-functionals. -/
def bulkBra (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (φ : Module.Basis ι ℂ M) (i : ι) : Module.Dual ℂ M :=
  η (φ i)

/-- The boundary metric coefficients `ρ_αβ(ab) = ρ(ab)(ψ_α^ab, ψ_β^ba)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.4, eq. (22)-(25).
Catalogue: qt-def-metric-coefficients-and-dual-functionals. -/
def boundaryMetricCoeff (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b : L)
    (ψab : Module.Basis κ ℂ (H a b)) (ψba : Module.Basis κ ℂ (H b a)) (α β : κ) : ℂ :=
  ρ a b (ψab α) (ψba β)

/-- The boundary bra `⟨ψ_α^ab| ∈ H_ab*`, defined by `⟨ψ_α^ab|ψ_β^ab⟩ = ρ_αβ(ab)`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.4, eq. (22)-(25).
Catalogue: qt-def-metric-coefficients-and-dual-functionals. -/
def boundaryBra (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b : L) (ψab : Module.Basis κ ℂ (H a b))
    (ψba : Module.Basis κ ℂ (H b a)) (α : κ) : Module.Dual ℂ (H a b) :=
  ψab.constr ℂ (boundaryMetricCoeff ρ a b ψab ψba α)

/-- The map `F(ab) = Σ_αβ |ψ_α^ba⟩ ρ^αβ(ab) ⟨ψ_β^ab| : H_ab → H_ba`, `ρ^αβ(ab)` the inverse matrix
of `ρ_αβ(ab)` (Mathlib's `⁻¹`, which is `0` for a singular matrix, so `F(ab) = 0` if `ρ(ab)` is
degenerate).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.4-3.5, eq. (27).
Catalogue: qt-con-the-map-f-ab-between-h-ab-and-h-ba. -/
def boundaryDualityMap [Fintype κ] [DecidableEq κ] (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ)
    (a b : L) (ψab : Module.Basis κ ℂ (H a b)) (ψba : Module.Basis κ ℂ (H b a)) :
    H a b →ₗ[ℂ] H b a :=
  ∑ α, ∑ β, (Matrix.of (boundaryMetricCoeff ρ a b ψab ψba))⁻¹ α β •
    (boundaryBra ρ a b ψab ψba β).smulRight (ψba α)

/-- The diagonal boundary metric `ρ(a) := ρ(aa)` on `H_a = H_aa`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §3.5, footnote 12.
Catalogue: qt-not-notation-rho-a-for-the-diagonal-boundary-metric. -/
def diagBoundaryMetric (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a : L) :
    H a a →ₗ[ℂ] H a a →ₗ[ℂ] ℂ :=
  ρ a a

/-- The Cardy constraint (64): for `ψ₁ ∈ H_a`, `ψ₂ ∈ H_b`,
`tr_{H_ab}((-1)^F Φ_ab(ψ₁, ψ₂)) = η(f(a)ψ₁, f(b)ψ₂)` with
`Φ_ab(ψ₁, ψ₂)ψ = B(abb)(B(aab)(ψ₁, ψ), ψ₂)` and `(-1)^F = γ a b` (the trace is Mathlib's, `0` on an
infinite-dimensional `H_ab`).
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, eq. (62), (64),
p. 22-23.
Catalogue: qt-def-cardy-constraint. -/
def SatisfiesCardyConstraint (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (γ : ∀ a b, Module.End ℂ (H a b)) (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (f : ∀ a, H a a →ₗ[ℂ] M) : Prop :=
  ∀ a b (ψ₁ : H a a) (ψ₂ : H b b),
    LinearMap.trace ℂ (H a b) (γ a b ∘ₗ (B a b b).flip ψ₂ ∘ₗ B a a b ψ₁) = η (f a ψ₁) (f b ψ₂)

/-- The topological boundary state `|ψ⟩^a_B := f(a)|ψ⟩ ∈ H` of `ψ ∈ H_a`; `ψ = |0_a⟩` gives `|a⟩_B`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, 'Boundary states',
p. 25, prose.
Catalogue: qt-def-boundary-state-2. -/
def boundaryState (f : ∀ a, H a a →ₗ[ℂ] M) (a : L) (ψ : H a a) : M :=
  f a ψ

end Algebraic

end OpenClosedTFT
