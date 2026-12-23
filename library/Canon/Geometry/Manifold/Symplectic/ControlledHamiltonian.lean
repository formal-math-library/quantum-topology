import Canon.Geometry.Manifold.Symplectic.StandardLagrangian
import Canon.Geometry.Manifold.Analytic.DefiningFunction

open Set Bundle
open scoped Manifold ContDiff
noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))

/-- A function `H : T*X → ℝ` is controlled (for the metric `g`) if there is a compact set
`K ⊆ T*X` such that `H(x, ξ) = |ξ|` for every `(x, ξ) ∉ K`, where `|ξ|` is the length of the
covector `ξ` for `g`.
See more: nadler-zaslow-constructible-fukaya, §5.1.2, unnumbered.
Catalogue: rt-def-controlled-function-t-x. -/
def IsControlledFunction (F : CotangentBundle I M → ℝ) : Prop :=
  ∃ K : Set (CotangentBundle I M), IsCompact K ∧
    ∀ p ∉ K, F p = CotangentSpace.covectorNorm (g p.proj) p.2

/-- A controlled Hamiltonian function on `T*X`, `X` Riemannian: a smooth function
`H : T*X → ℝ` with a compact set `K ⊆ T*X` outside of which `H(x, ξ) = |ξ|`, for `g` a
Riemannian metric (symmetric and positive definite at each point).
See more: nadler-zaslow-constructible-fukaya, §5.4.2, unnumbered.
Catalogue: rt-def-controlled-hamiltonian-function. -/
structure ControlledHamiltonian where
  /-- The Hamiltonian function `H : T*X → ℝ`. -/
  toFun : CotangentBundle I M → ℝ
  /-- `H` is smooth on the manifold `T*X`. -/
  contMDiff : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞ toFun
  /-- `H` is controlled: `H(x, ξ) = |ξ|` off a compact subset of `T*X`. -/
  isControlledFunction : IsControlledFunction g toFun
  /-- The metric is symmetric: `g x v w = g x w v`. -/
  metric_symm : ∀ x (v w : TangentSpace I x), g x v w = g x w v
  /-- The metric is positive definite: `g x v v > 0` for `v ≠ 0`. -/
  metric_pos : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < g x v v

namespace ControlledHamiltonian

variable {g}

/-- A controlled Hamiltonian is a function `T*X → ℝ`.
See more: nadler-zaslow-constructible-fukaya, §5.4.2, unnumbered.
Catalogue: rt-def-controlled-hamiltonian-function. -/
instance : CoeFun (ControlledHamiltonian g) fun _ => CotangentBundle I M → ℝ :=
  ⟨ControlledHamiltonian.toFun⟩

end ControlledHamiltonian

end Manifold
