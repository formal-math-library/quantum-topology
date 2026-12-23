import Canon.Geometry.Manifold.VectorBundle.Connection
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Canon.Geometry.Manifold.VectorBundle.Tangent

open Bundle VectorField
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A connection `∇` on the dual tangent bundle `τ*` of a smooth manifold `M` is *symmetric*
(*torsion free*) if the composite `C^∞(τ*) → C^∞(τ* ⊗ τ*) → C^∞(Λ² τ*)` of `∇` and the
antisymmetrisation is the exterior derivative `d`. Evaluated on smooth vector fields `X, Y`, this
says that for every smooth 1-form `θ` and every `x`,
`(∇θ)(X, Y) - (∇θ)(Y, X) = X θ(Y) - Y θ(X) - θ([X, Y])`, with `(∇θ)(X, Y) = (∇_X θ)(Y)`. In a
chart with `∇(dxᵏ) = Σ Γᵏᵢⱼ dxⁱ ⊗ dxʲ`, it says that the Christoffel symbols `Γᵏᵢⱼ` are symmetric
in `i, j`. A zero-dimensional or empty `M` makes every connection symmetric.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 3.27 (Ch. 3, §3.6); Cohen, Bundles,
Homotopy, and Manifolds, Definition 3.26.
Catalogue: ht-def-torsion-free-connection. -/
def IsSymmetric
    (cov : CovariantDerivative I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    Prop :=
  ∀ (θ : Π x : M, TangentSpace I x →L[ℝ] Trivial M ℝ x) (X Y : Π x : M, TangentSpace I x),
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) →
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      (cov θ x (X x) (Y x) : ℝ) - (cov θ x (Y x) (X x) : ℝ) =
        mvfderiv I (fun y ↦ (θ y (Y y) : ℝ)) x (X x)
          - mvfderiv I (fun y ↦ (θ y (X y) : ℝ)) x (Y x) - (θ x (mlieBracket I X Y x) : ℝ)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The *Riemannian connection* (*Levi-Civita connection*) of a Riemannian manifold `(M, g)` is the
connection `∇` on the dual tangent bundle `τ*` that is symmetric and compatible with the metric.
Lemma 8 says there is exactly one. `IsLeviCivita cov` says that `cov` is it: `cov.IsSymmetric`,
and for all smooth vector fields `X, Y, Z` and every `x`,
`X g(Y, Z) = (∇_X Y♭)(Z) + (∇_X Z♭)(Y)`, with `Y♭ = g(Y, ·)`. This is
`d⟨θ, θ'⟩ = ⟨∇θ, θ'⟩ + ⟨θ, ∇θ'⟩` for the dual metric on the 1-forms `θ = Y♭`, `θ' = Z♭`. On
`ℝⁿ` with the standard metric it is the flat connection `d`, with vanishing Christoffel symbols.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Cohen, Bundles, Manifolds, and Homotopy, Theorem 3.34 (Ch. 3, §3.6); Cohen, Bundles,
Homotopy, and Manifolds; Bär, Differential Geometry.
Catalogue: ht-def-levi-civita-connection. -/
def IsLeviCivita
    (cov : CovariantDerivative I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    Prop :=
  cov.IsSymmetric ∧
    ∀ (X Y Z : Π x : M, TangentSpace I x),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        mvfderiv I (fun y ↦ ⟪Y y, Z y⟫_ℝ) x (X x) =
          (cov (fun y ↦ innerSL ℝ (Y y)) x (X x) (Z x) : ℝ)
            + (cov (fun y ↦ innerSL ℝ (Z y)) x (X x) (Y x) : ℝ)

end CovariantDerivative
