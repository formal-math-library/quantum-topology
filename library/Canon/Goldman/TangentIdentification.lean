/-
The tangent space of a quotient of representations as first group cohomology.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Goldman.Representation.CurveLift
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tangent spaces of quotients of representations

To first order a curve of representations through `φ` is a cocycle of `π` in the Lie algebra
twisted by `Ad ∘ φ`, and a curve inside an orbit is a coboundary.  Where the quotient is a
manifold this identifies its tangent space at the class of `φ` with first cohomology.

## Main definitions

* `Goldman.IsTangentIdentification I J U p Θ`: the isomorphisms `Θ` are this identification.
-/

open groupCohomology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Goldman

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type u} [Group π]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  (J : ModelWithCorners 𝕜 EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The isomorphisms `Θ φ` are the identification of `H¹(π; 𝔤_φ)` with the tangent space at the
class of `φ` of the smooth quotient `M` of `U` by conjugation, made through first variations: every
path in `U` has as first variation a cocycle, whose class `Θ` carries to the vector tangent to the
image of the path in `M`.  The points of `U` are smooth points, so every cocycle at `φ` is the first
variation of a path in `U` through `φ`; the field that records this is no condition of its own, as
it has its proof from the first field as default.  Hence the paths determine `Θ φ`.  A path
`t ↦ g t φ (g t)⁻¹` inside the orbit of `φ` has the coboundary of the velocity of `g` as first
variation and a constant image, so the orbit directions are the coboundaries that `H¹` divides out.

See more: goldman-symplectic-nature p.6
See more: goldman-symplectic-nature p.4
See more: goldman-invariant-functions p.15
Convention: given by the property determining it, existence left to the theorems; quotient on an open invariant set of smooth points, where it is a Hausdorff manifold and every cocycle is tangent to a path; path smooth at `0`: `C^∞` at `0` at every `γ ∈ π`; first variation right-translated to `1` (`velocity`) -/
structure IsTangentIdentification [IsManifold J ∞ M] [T2Space M] (U : Set (π →* G)) (p : U → M)
    (Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) ≃ₗ[𝕜]
      TangentSpace J (p φ)) : Prop where
  /-- The manifold is the quotient of the set by conjugation. -/
  isSmoothQuotient : IsSmoothQuotient I J U p
  /-- Every cocycle is the velocity of a smooth curve in the set through its base point, because
  the points of a smooth quotient are smooth points. -/
  exists_curve : ∀ (φ : U) (z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1))),
    ∃ c : 𝕜 → U, (∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => (c t).1 γ) 0) ∧ c 0 = φ ∧
      ∀ γ, z γ = velocity I (fun t => (c t).1) γ := isSmoothQuotient.exists_curve_of_cocycle
  /-- The image of a smooth curve has at `0` the derivative `t ↦ t • Θ [z]`, where `z` is the
  velocity cocycle of the curve. -/
  exists_cocycle : ∀ c : 𝕜 → U, (∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => (c t).1 γ) 0) →
    ∃ z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (c 0).1)),
      (∀ γ, z γ = velocity I (fun t => (c t).1) γ) ∧
        HasMFDerivAt 𝓘(𝕜, 𝕜) J (p ∘ c) 0
          (ContinuousLinearMap.toSpanSingleton 𝕜 (Θ (c 0) (H1π _ z)))

end Goldman

end
