/-
Classes on a glued manifold that are given by closed forms on the two pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.FieldTheory.BVBFV.BoundaryGluing

/-!
# Forms on the pieces of a gluing

Let `M` be glued from `M₁` and `M₂` along `Σ`.  Closed forms on the pieces that agree on `Σ` give a
class on `M`, although the form on `M` that they define need not be continuous there.

## Main definitions

* `Supplements.IsGluedA G a θ x`: the class `x` of `H(M, ∂₁M)` is given by `a` and `θ`.
* `Supplements.IsGluedB G θ b y`: the class `y` of `H(M, ∂₂M)` is given by `θ` and `b`.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- The class `x` of `H(M, ∂₁M)` is **glued** from the closed form `a` on `M₁` and the closed form
`θ` on `M₂`: the two agree on the seam, `θ` is zero on the rest of `∂₁M₂`, and the integral of the
product of `x` with a closed form on `M` is the sum of the integrals over the pieces. -/
def IsGluedA (a : P₁.closedA p) (θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (x : P.cohomologyA p) : Prop :=
  Manifold.IsSmoothForm (𝓡∂ (n + 1)) θ ∧ Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0 ∧
    (∀ z ∈ P₂.aPart, z ∉ Set.range G.seam₂ →
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl θ z = 0) ∧
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) θ =
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) a.1.1 ∧
    ∀ (q : ℕ) (β : P.closedB q), classPairing P p q (P.classB q β) x =
      P₁.wedgeIntegral
          (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) a.1.1 +
        P₂.wedgeIntegral
          (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) θ

/-- The class `y` of `H(M, ∂₂M)` is **glued** from the closed form `θ` on `M₁` and the closed form
`b` on `M₂`: the two agree on the seam, `θ` is zero on the rest of `∂₂M₁`, and the integral of the
product of `y` with a closed form on `M` is the sum of the integrals over the pieces. -/
def IsGluedB (θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (b : P₂.closedB q)
    (y : P.cohomologyB q) : Prop :=
  Manifold.IsSmoothForm (𝓡∂ (n + 1)) θ ∧ Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0 ∧
    (∀ z ∈ P₁.bPart, z ∉ Set.range G.seam₁ →
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl θ z = 0) ∧
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) θ =
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) b.1.1 ∧
    ∀ (p : ℕ) (α : P.closedA p), classPairing P p q y (P.classA p α) =
      P₁.wedgeIntegral θ
          (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) +
        P₂.wedgeIntegral b.1.1
          (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1)

end Supplements
