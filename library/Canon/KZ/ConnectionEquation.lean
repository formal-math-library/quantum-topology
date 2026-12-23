/-
Differential equations of connection type with values in a completed graded algebra.
-/
import Canon.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Differential equations of connection type

On a smooth manifold `X`, closed complex-valued forms `ω₁, …, ω_p` of degree one and elements
`c₁, …, c_p` of degree one of a graded algebra give the form `ω = ∑ ω_j c_j` with values in the
completed algebra, and the equation `dI = ω · I` for a function `I` on `X` with values in the
completed algebra.  The Knizhnik–Zamolodchikov equation is of this kind.

## Main definitions

* `GradedCompletion.IsClosedOneForm`: a complex-valued form of degree one that is closed.
* `GradedCompletion.IsConnectionSolution`: a solution of the equation `dI = ω · I`.
-/

namespace GradedCompletion

open scoped Manifold ContDiff

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]

/-- A complex-valued differential form of degree one on the manifold `X`, given by its values on
the tangent spaces, is closed: every point has an open neighbourhood on which the form is the
differential of a smooth complex-valued function. -/
def IsClosedOneForm (η : (x : X) → TangentSpace I x →L[ℝ] ℂ) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : X → ℂ, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U ∧
    ∀ y ∈ U, mfderiv I 𝓘(ℝ, ℂ) f y = η y

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [SetLike.GradedMonoid 𝒜]

/-- The function `F` on the smooth manifold `X`, with values in the completed graded algebra
`GradedCompletion 𝒜`, is a solution of the differential equation of connection type
`dF = ω · F`, where `ω = ∑ ω_j c_j` for the closed complex-valued forms `ω₁, …, ω_p` of degree
one on `X` and the elements `c₁, …, c_p` of degree one of the graded algebra: in every degree,
every linear coordinate of the term of `F` is differentiable, and its differential is the sum
over `j` of `ω_j` times the same coordinate of the term of `c_j * F`, with `c_j` the left factor.

See more: cdm-vassiliev-book p.276
See more: cdm-vassiliev-book p.276
Convention: closed means locally the differential of a smooth function; the differential of `F` is taken degree by degree after every linear functional, the usual differential when the pieces have finite dimension; `X` is any `C^∞` manifold of Mathlib, boundary and infinite dimension allowed. -/
def IsConnectionSolution [IsManifold I ∞ X] {p : ℕ}
    (θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (c : Fin p → 𝒜 1) (F : X → GradedCompletion 𝒜) : Prop :=
  ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
    MDifferentiable I 𝓘(ℝ, ℂ) (fun x => φ (component 𝒜 d (F x))) ∧
      ∀ x : X, mfderiv I 𝓘(ℝ, ℂ) (fun x => φ (component 𝒜 d (F x))) x =
        ∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • (θ j).1 x

end GradedCompletion
