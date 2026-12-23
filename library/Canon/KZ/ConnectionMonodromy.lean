import Canon.KZ.ConnectionEquation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The monodromy representation of a differential equation of connection type

On a smooth manifold `X`, closed complex-valued forms `ω₁, …, ω_p` of degree one and elements
`c₁, …, c_p` of degree one of a graded algebra give the equation `dI = ω · I`, `ω = ∑ ω_j c_j`,
for functions with values in the completed algebra. A solution near a point `x₀` is continued
along a loop `γ` based at `x₀` by gluing successive local solutions; the continuation of the
solution with the value `1` at `x₀` comes back to `x₀` with a value `m_γ`, a unit of the completed
algebra. The map `[γ] ↦ m_γ` on the fundamental group of `X` at `x₀` is the monodromy
representation.

## Main definitions

* `GradedCompletion.IsConnectionSolutionOn`: a solution of the equation on an open set.
* `GradedCompletion.IsContinuation`: a function on the unit interval that follows local solutions
  along a path.
* `GradedCompletion.IsMonodromyRepresentation`: a map from the fundamental group to the units of
  the completed algebra is the monodromy representation of the equation.
-/

namespace GradedCompletion

open scoped Manifold ContDiff Topology

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]
  {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [SetLike.GradedMonoid 𝒜]

/-- The function `F` on the manifold `X`, with values in the completed graded algebra, is a
solution on the open set `U` of the equation `dF = ω · F`, `ω = ∑ ω_j c_j`: at every point of
`U`, in every degree, every linear coordinate of the term of `F` is differentiable, and its
differential is the sum over `j` of `ω_j` times the same coordinate of the term of `c_j * F`,
with `c_j` the left factor. For `U` the whole of `X` this is
`GradedCompletion.IsConnectionSolution`. -/
def IsConnectionSolutionOn [IsManifold I ∞ X] {p : ℕ}
    (θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (c : Fin p → 𝒜 1) (U : Set X) (F : X → GradedCompletion 𝒜) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
    HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • (θ j).1 x)

/-- The function `J` on the unit interval is a continuation along the path `γ` of solutions of
the equation `dF = ω · F`: every time `t` has a neighbourhood on which `J` is a local solution
followed along the path, that is, there is a solution `F` of the equation on an open set that
contains the point `γ t`, with `J s = F (γ s)` for all `s` near `t`. The solutions at
neighbouring times are glued in this way, and `J 0` and `J 1` are the values of the first and of
the last of them at the ends of the path. -/
def IsContinuation [IsManifold I ∞ X] {p : ℕ}
    (θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (c : Fin p → 𝒜 1) {x y : X} (γ : Path x y) (J : unitInterval → GradedCompletion 𝒜) : Prop :=
  ∀ t : unitInterval, ∃ (U : Set X) (F : X → GradedCompletion 𝒜),
    IsConnectionSolutionOn I 𝒜 θ c U F ∧ γ t ∈ U ∧ ∀ᶠ s in 𝓝 t, J s = F (γ s)

/-- The map `ρ` from the fundamental group of the smooth manifold `X` at the point `x₀` to the
units of the completed graded algebra is the **monodromy representation** of the equation of
connection type `dI = ω · I`, where `ω = ∑ ω_j c_j` for the closed complex-valued forms
`ω₁, …, ω_p` of degree one on `X` and the elements `c₁, …, c_p` of degree one of the graded
algebra. For every loop `γ` based at `x₀`, the solution with the value `1` at `x₀` has a
continuation along `γ`, obtained by gluing successive local solutions, and `ρ` sends the class
of `γ` to the value `m_γ` with which this continuation comes back to `x₀`.

See more: cdm-vassiliev-book p.277
See more: cdm-vassiliev-book p.276
See more: cdm-vassiliev-book p.277
Convention: a continuation is a function on the unit interval equal near every time to a solution on an open set followed along the loop; the continuation along every loop is asked to exist, which the source gets from `ω ∧ ω = 0`; the fundamental group is Mathlib's, with `p * q` the class of `q` followed by `p`, for which `ρ` is multiplicative, the source's rule `m_{γ·δ} = m_δ · m_γ` for `γ` followed by `δ`. -/
def IsMonodromyRepresentation [IsManifold I ∞ X] {p : ℕ}
    (θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (c : Fin p → 𝒜 1) (x₀ : X) (ρ : FundamentalGroup X x₀ → (GradedCompletion 𝒜)ˣ) : Prop :=
  ∀ γ : Path x₀ x₀, ∃ J : unitInterval → GradedCompletion 𝒜,
    IsContinuation I 𝒜 θ c γ J ∧ J 0 = 1 ∧
      J 1 = (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : GradedCompletion 𝒜)

end GradedCompletion
