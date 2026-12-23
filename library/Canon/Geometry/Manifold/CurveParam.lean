import Canon.Geometry.Manifold.SmoothArc

/-!
# Local parametrisations of a curve and their directions

Two notions used to orient a curve lying in a manifold: a local parametrisation of a subset, and
two parametrised curves running in the same direction at a pair of parameters.

## Main definitions

* `Manifold.IsLocalParam`: a map of the real line parametrises, on the open interval from `-1`
  to `1`, a relatively open piece of a subset by a smooth embedded arc.
* `Manifold.velocity`: the velocity of a parametrised curve, as a vector of the model space.
* `Manifold.IsCodirectedAt`: the velocity of one parametrised curve at a parameter is a positive
  multiple of the velocity of another one at another parameter.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

/-- The map `γ` of the real line into `M` is a local parametrisation of the subset `C`: on the
open interval from `-1` to `1` it is a smooth embedded arc, and the image of that interval is the
intersection of `C` with an open subset of `M`. The values of `γ` off the interval play no
role. -/
def IsLocalParam (C : Set M) (γ : ℝ → M) : Prop :=
  IsSmoothArcOn I γ (Ioo (-1) 1) ∧ ∃ U : Set M, IsOpen U ∧ C ∩ U = γ '' Ioo (-1) 1

/-- The velocity of the curve `γ` at the parameter `t`: the value at `1` of its derivative,
read as a vector of the model space `E`. It is zero where `γ` is not differentiable. -/
noncomputable def velocity (γ : ℝ → M) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

/-- The curve `γ` at the parameter `s` and the curve `γ'` at the parameter `t` run in the same
direction: the velocity of `γ` at `s` is a positive multiple of the velocity of `γ'` at `t`. The
comparison is meant for parameters at which the two curves pass through the same point. -/
def IsCodirectedAt (γ γ' : ℝ → M) (s t : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ velocity I γ s = c • velocity I γ' t

end Manifold
