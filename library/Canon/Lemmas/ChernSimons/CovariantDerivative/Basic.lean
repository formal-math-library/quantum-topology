/-
Covariant derivatives of sections of a Hermitian line bundle over the connections.
-/
import Canon.ChernSimons.Classical.ConnectionSpace

/-!
# Covariant derivatives on a line bundle over the connections

The usual form of a connection on a Hermitian line bundle is a covariant derivative of its sections.
On the infinite-dimensional space of connections of a surface bundle it derives the smooth sections
along smooth families of connections.

## Main definitions

* `ChernSimons.SurfaceBundle.UnitaryDerivative`: unitary covariant derivatives.
* `ChernSimons.SurfaceBundle.UnitaryDerivative.IsParallel`: parallel sections along a path.
* `ChernSimons.SurfaceBundle.UnitaryDerivative.IsTransport`: parallel transport.
-/

open scoped ContDiff Manifold

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (P : SurfaceBundle I G) (L : P.Connection → Type) [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  (unit : ∀ A, Set (L A))
  (smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop)

/-- A *unitary covariant derivative* on a Hermitian line bundle over the connections: it takes a
smooth section along a smooth family of connections, with parameters in a vector space `V`, to its
derivative, a smooth one-form on `V` with values in the lines.  It satisfies the Leibniz rule and is
natural in the parameters, and the derivative of a unit section is an imaginary multiple of it. -/
structure UnitaryDerivative where
  /-- The derivative of a section at a parameter, a linear function of the direction. -/
  deriv (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection) (σ : ∀ v, L (γ v)) (v : V) : V →ₗ[ℝ] L (γ v)
  /-- The derivative is smooth. -/
  smooth_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {σ : ∀ v, L (γ v)} (hσ : smooth V γ σ)
    (u : V) : smooth V γ fun v => deriv V γ σ v u
  /-- The derivative of a sum. -/
  deriv_add {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {σ τ : ∀ v, L (γ v)} (hσ : smooth V γ σ)
    (hτ : smooth V γ τ) (v u : V) :
    deriv V γ (fun v => σ v + τ v) v u = deriv V γ σ v u + deriv V γ τ v u
  /-- The Leibniz rule. -/
  deriv_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {f : V → ℂ} (hf : ContDiff ℝ ∞ f)
    {σ : ∀ v, L (γ v)} (hσ : smooth V γ σ) (v u : V) :
    deriv V γ (fun v => f v • σ v) v u = fderiv ℝ f v u • σ v + f v • deriv V γ σ v u
  /-- The derivative along a family that is pulled back along a map of parameters. -/
  deriv_comp {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {γ : V → P.Connection}
    (hγ : P.IsSmoothFamily γ) {σ : ∀ v, L (γ v)} (hσ : smooth V γ σ) {r : W → V}
    (hr : ContDiff ℝ ∞ r) (w x : W) :
    deriv W (fun w => γ (r w)) (fun w => σ (r w)) w x = deriv V γ σ (r w) (fderiv ℝ r w x)
  /-- The derivative of a unit section. -/
  deriv_unit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {σ : ∀ v, L (γ v)} (hσ : smooth V γ σ)
    (hu : ∀ v, σ v ∈ unit (γ v)) (v u : V) :
    ∃ c : ℝ, deriv V γ σ v u = ((c : ℂ) * Complex.I) • σ v

variable {P L unit smooth}

/-- A section along a path of connections is parallel. -/
def UnitaryDerivative.IsParallel (D : UnitaryDerivative P L unit smooth) (γ : ℝ → P.Connection)
    (σ : ∀ t, L (γ t)) : Prop :=
  smooth ℝ γ σ ∧ ∀ t, D.deriv ℝ γ σ t 1 = 0

/-- The parallel transport along a path takes the values of parallel sections to each other. -/
def UnitaryDerivative.IsTransport (D : UnitaryDerivative P L unit smooth) (γ : ℝ → P.Connection)
    (a b : ℝ) (T : L (γ a) →ₗ[ℂ] L (γ b)) : Prop :=
  ∀ σ, D.IsParallel γ σ → T (σ a) = σ b

end ChernSimons.SurfaceBundle

end
