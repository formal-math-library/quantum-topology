/-
The Poisson bracket of two functions for a field of 2-forms over any normed field.
-/
import Canon.Geometry.Manifold.Symplectic.OverField

/-!
# Poisson brackets over a field

For a symplectic form over `𝕜`, for instance a holomorphic one, the Poisson bracket of two functions
at a point is the derivative of the first along the Hamiltonian vector of the second.
`SymplecticForm.poissonBracket` is the bundled version over `ℝ`.

## Main definitions

* `Manifold.IsPoissonBracketAt I σ f h x b`: the Poisson bracket of `f` and `h` at `x` is `b`.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The **Poisson bracket** of the functions `f` and `h` on a manifold with the symplectic form `σ`
has the value `b` at `x`: `σ` is symplectic, `f` and `h` are differentiable at `x`, and there is a
tangent vector `X` at `x`, the value of the Hamiltonian vector field of `h`, with
`σ (X, Y) = dh (Y)` for every `Y`, and `df (X) = b`.  As `σ` is nondegenerate there is at most one
such `X`, so at most one such `b`.

See more: goldman-invariant-functions p.16
Convention: `σ (X_h, ·) = dh` and `{f, h} = df (X_h) = σ (X_f, X_h)`, the sign of `SymplecticForm.poissonBracket`. The functions of the source are smooth; the value at a point needs only their derivatives there, so differentiability at the point is all that is asked. -/
def IsPoissonBracketAt [IsManifold I ∞ M] (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜)
    (f h : M → 𝕜) (x : M) (b : 𝕜) : Prop :=
  IsSymplecticOver I σ ∧ MDifferentiableAt I 𝓘(𝕜, 𝕜) f x ∧ MDifferentiableAt I 𝓘(𝕜, 𝕜) h x ∧
    ∃ X : TangentSpace I x,
      (∀ Y, σ x ![X, Y] = mfderiv I 𝓘(𝕜, 𝕜) h x Y) ∧ mfderiv I 𝓘(𝕜, 𝕜) f x X = b

end Manifold
