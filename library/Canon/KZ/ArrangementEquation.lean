import Canon.RingTheory.GradedCompletion
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Knizhnik–Zamolodchikov equation of an arrangement of hyperplanes

Let `L₁, …, L_p` be affine-linear functions on `ℂⁿ`, none of them constant, so that the zero set
`Hⱼ` of `Lⱼ` is an affine hyperplane, and let `X` be the complement in `ℂⁿ` of the union of
these hyperplanes. Let `Â` be the completion of a graded algebra `A` over `ℂ` and `c₁, …, c_p`
elements of `Â` homogeneous of degree `1`. The Knizhnik–Zamolodchikov equation of these data is
the equation `dI = ω · I` for a function `I` on `X` with values in `Â`, where `ω` is the `1`-form
`∑ⱼ cⱼ dLⱼ / Lⱼ` with values in `Â`: the connection-type equation whose scalar forms are the
logarithmic differentials `d log Lⱼ` of the functions cutting out the hyperplanes.

A solution on all of `X` is in general multivalued, so the solutions are taken on the open
subsets of `X`.

## Main definition

* `KZ.IsArrangementSolutionOn 𝒜 L c U I`: the function `I` is a solution on the open set `U` of
  the Knizhnik–Zamolodchikov equation of the functions `L` and the elements `c`.
-/

namespace KZ

/-- The function `I` with values in the completion `Â` of the graded algebra `A` over `ℂ`, with
graded pieces `𝒜`, is a solution on the open set `U` of the **Knizhnik–Zamolodchikov equation**
`dI = ω · I`, `ω = ∑ⱼ cⱼ dLⱼ / Lⱼ`, of the affine-linear functions `L₁, …, L_p` on `ℂⁿ` and the
elements `c₁, …, c_p` of `Â`. This asks that no `Lⱼ` is constant, so that its zero set `Hⱼ` is an
affine hyperplane; that each `cⱼ` is homogeneous of degree `1`; that `U` is an open subset of the
complement `X` of `H₁ ∪ ⋯ ∪ H_p` in `ℂⁿ`; and that at each point `z` of `U` the differential of
`I` is `∑ⱼ (dLⱼ / Lⱼ(z)) cⱼ I(z)`, with `cⱼ` the left factor of the product of `Â`: for every
degree `d` and every linear functional `φ` on `A` the complex function `φ(I_d)`, where `I_d` is
the term of degree `d` of `I`, has at `z` the differential `∑ⱼ (φ((cⱼ I(z))_d) / Lⱼ(z)) dLⱼ`,
the differential `dLⱼ` being the linear part of `Lⱼ`.

See more: cdm-vassiliev-book p.278
See more: cdm-vassiliev-book p.279
Convention: `I` is a function on all of `ℂⁿ`, of which only the values on `U` matter; the source's equation on `X` is the case `U = X`, the smaller open sets carry its local solutions; `n` and `p` may be zero; `I` is differentiated degree by degree, after each linear functional on `A`. -/
def IsArrangementSolutionOn {n p : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (L : Fin p → (Fin n → ℂ) →ᵃ[ℂ] ℂ) (c : Fin p → GradedCompletion 𝒜)
    (U : Set (Fin n → ℂ)) (I : (Fin n → ℂ) → GradedCompletion 𝒜) : Prop :=
  (∀ j, (L j).linear ≠ 0) ∧ (∀ j, ∀ d ≠ 1, GradedCompletion.component 𝒜 d (c j) = 0) ∧
    IsOpen U ∧ (∀ z ∈ U, ∀ j, L j z ≠ 0) ∧
    ∀ z ∈ U, ∀ (d : ℕ) (φ : Module.Dual ℂ A),
      HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d (I y)))
        (∑ j, (φ (GradedCompletion.component 𝒜 d (c j * I z)) / L j z) •
          LinearMap.toContinuousLinearMap (L j).linear) z

end KZ
