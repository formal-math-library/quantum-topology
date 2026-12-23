import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.Contraction

/-!
# The tangent Lie bialgebra of a Poisson–Lie group

Let `G` be a Lie group with Lie algebra `𝔤`, the tangent space of `G` at the identity, and let
`C^∞(G)` carry a Poisson bracket for which the multiplication `G × G → G` is a Poisson map. In
the trivialisation of the tangent bundle of `G` by right translations the bracket is given by a
function `η : G → 𝔤 ⊗ 𝔤` with smooth coefficients, and the derivative of `η` at the identity is
a linear map `f : 𝔤 → 𝔤 ⊗ 𝔤`. The tangent Lie bialgebra of the Poisson–Lie group `G` is `𝔤`
with its Lie bracket and with `f` as cocommutator.

## Main definitions

* `LieGroup.IsTangentLieBialgebra`: the Lie bialgebra structure `B` on `𝔤` is the tangent Lie
  bialgebra of the Lie group `G` with the Poisson bracket `P` on `C^∞(G)`.
-/

open scoped Manifold ContDiff TensorProduct LieGroup

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : Type*}
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]

/-- The Lie bialgebra structure `B` on the Lie algebra `𝔤` of the Lie group `G` is the tangent
Lie bialgebra of the Poisson–Lie group `(G, P)`, where `P` is a Poisson bracket on `C^∞(G)`.
This asks two things. First, `(G, P)` is a Poisson–Lie group: the bracket is compatible with the
multiplication, `{φ, ψ}(xy) = {φ ∘ L_x, ψ ∘ L_x}(y) + {φ ∘ R_y, ψ ∘ R_y}(x)` with `L_x` and `R_y`
the left and the right translation. Second, there is a function `η : G → 𝔤 ⊗ 𝔤`, with smooth
coefficient functions `x ↦ ⟨α ⊗ β, η(x)⟩` for `α, β ∈ 𝔤*`, which gives the bracket in the
right-invariant trivialisation: `{φ, ψ}(x) = ⟨α ⊗ β, η(x)⟩` for the functionals `α = dφ_x ∘ ρ_x`
and `β = dψ_x ∘ ρ_x` on `𝔤`, where `ρ_x : 𝔤 → T_x G` is the derivative at the identity of the
right translation by `x`, so that `ρ_x(v)` is the value at `x` of the right-invariant vector field
of `v`; and the cocommutator of `B` is the derivative of `η` at the identity: `⟨α ⊗ β, δ(X)⟩` is
the derivative at the identity of `x ↦ ⟨α ⊗ β, η(x)⟩` in the direction `X`.

See more: standard textbooks
Convention: the basis `∂_μ` of the right-invariant vector fields is not chosen: `η(x)` is paired with the differentials of `φ` and `ψ` at `x`, carried to `𝔤*` by the right translation, and its coefficient functions `η^{μν}` are its pairings with `α ⊗ β` for `α`, `β` in `𝔤*`; the Poisson–Lie group is the Lie group `G` (modelled on a finite-dimensional real normed space) together with the Poisson algebra structure `P` on `C^∞(G)`, and for a bracket that is not compatible with the multiplication no Lie bialgebra is tangent; the tangent Lie bialgebra is given as a property of a Lie bialgebra structure `B` on `𝔤`, which has the Lie bracket of `𝔤` and the cocommutator `f = d_e η`; that `η` and `B` exist is not part of the definition. -/
def IsTangentLieBialgebra [FiniteDimensional ℝ E] (P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯)
    (B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) : Prop :=
  (∀ (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x y : G), P.bracket φ ψ (x * y) =
      P.bracket (φ.comp (𝑳 𝓘(ℝ, E) x)) (ψ.comp (𝑳 𝓘(ℝ, E) x)) y +
        P.bracket (φ.comp (𝑹 𝓘(ℝ, E) y)) (ψ.comp (𝑹 𝓘(ℝ, E) y)) x) ∧
  ∃ η : G → GroupLieAlgebra 𝓘(ℝ, E) G ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G,
    (∀ α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x => TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x)) ∧
    (∀ (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x : G) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      (∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      (∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      P.bracket φ ψ x = TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x)) ∧
    ∀ (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (X : GroupLieAlgebra 𝓘(ℝ, E) G),
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (B.cobracket X) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x)) 1 X

end LieGroup
