/-
The differential of a function of representations on the first cohomology.
-/
import Canon.Goldman.RepresentationSpace
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Differentials of functions of representations

At a representation `φ` the tangent space of the space of classes of representations is
`H¹(π; 𝔤_φ)`, and a tangent vector is the class of the velocity of a curve of representations
through `φ`.  The differential of a function is read along these curves.

## Main definitions

* `Goldman.IsDifferentialAt I φ F L`: the functional `L` on `H¹` is the differential of `F` at `φ`.
-/

open scoped Manifold ContDiff
open groupCohomology

noncomputable section

universe u

namespace Goldman

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type u} [Group π]

/-- The linear functional `L` on `H¹(π; 𝔤_φ)` is the **differential** at `φ` of the function `F`
of representations: along every smooth curve through `φ` whose velocity is the cocycle `u`, the
function `F` has at `0` the derivative `L [u]`.  Where every cocycle is a velocity there is at
most one.

See more: goldman-invariant-functions p.16
Convention: the tangent space at `φ` is `H¹(π; 𝔤_φ)`, met through velocities of curves of representations; a differential is thus asked to be differentiable along all of them and to depend on the class of the velocity alone, as it does for conjugation invariant functions. -/
def IsDifferentialAt (φ : π →* G) (F : (π →* G) → 𝕜)
    (L : H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ)) →ₗ[𝕜] 𝕜) : Prop :=
  ∀ c : 𝕜 → (π →* G), IsSmoothCurve I c → c 0 = φ →
    ∀ u : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ)),
      (∀ γ, u γ = velocity I c γ) → HasDerivAt (fun t => F (c t)) (L (H1π _ u)) 0

end Goldman
