/-
The holonomy representation of a fibre of a hyperbolic mapping torus.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.Hyperbolic.Manifold
import Canon.Manifold.Orientation
import Canon.Topology.MappingTorus
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# The holonomy representation of a monodromy

Let `φ` be a homeomorphism of an oriented surface `S` whose mapping torus `M_φ` is hyperbolic: it
is the quotient of hyperbolic 3-space by a group of orientation preserving isometries, the
projection respecting the orientation `S × ℝ` of the mapping torus.  The deck transformations
that correspond to the loops of the fibre at height `0` form a homomorphism from `π₁(S)` to
`PSL(2, ℂ)`, the holonomy representation of `φ`.

## Main definitions

* `Hyperbolic.IsOrientedFor o φ K`: the complete structure `K` of the mapping torus of `φ`
  induces the orientation `o` followed by the upward direction of the line.
* `Hyperbolic.IsHolonomyAlong K q₀ r`: `r` is the holonomy of `K`, based at `q₀`, of the loops in
  the fibre at height `0`.
* `Hyperbolic.IsFibreHolonomy o φ r`: `r` is a holonomy representation of `φ`.
-/

open Filter Topology
open scoped Manifold

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S]

/-- The complete hyperbolic structure `K` of the mapping torus of `φ` is compatible with the
orientation of `S × ℝ` given by `o` and then the positive direction of the line: its group
consists of orientation preserving isometries, and every point `(c, t)` of `S × ℝ` has a lift
`D` of `MappingTorusB.mk φ` near it, continuous at it, that has local degree one when `S` is read
in a parametrisation `e` that carries the standard orientation of `ℂ` to `o` at the preimage of
`c`, and hyperbolic space in its coordinates `(z, height)`. -/
def IsOrientedFor [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (φ : S ≃ₜ S) (K : CompleteStructure (MappingTorusB φ)) :
    Prop :=
  K.Γ ≤ orientationPreserving ∧ ∀ (c : S) (t : ℝ), ∃ (D : S × ℝ → UpperHalfSpace) (e : ℂ → S)
    (a : ℂ), ContinuousAt D (c, t) ∧ (∀ᶠ b in 𝓝 (c, t), K.proj (D b) = MappingTorusB.mk φ b) ∧
    e a = c ∧ (∀ᶠ z in 𝓝 a, ContinuousAt e z) ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (_root_.Orientation.reindex ℝ ℂ
      (finCongr Complex.finrank_real_complex.symm) Complex.orientation)).PreservesAt o e a ∧
    IsOrientationPreservingAt
      (fun y : ℂ × ℝ => ((D (e y.1, y.2)).z, (D (e y.1, y.2)).t)) (a, t)

/-- The homomorphism `r` is the holonomy of the complete hyperbolic structure `K` along the fibre
at height `0` of the mapping torus of `φ`, based at the point `q₀` of hyperbolic space: the
classes of loops go to the group of `K`, and the lift from `q₀` of a loop of the fibre ends at
the image of `q₀` under the inverse of the image of the loop. -/
def IsHolonomyAlong {φ : S ≃ₜ S} (K : CompleteStructure (MappingTorusB φ)) {x₀ : S}
    (q₀ : UpperHalfSpace)
    (r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  K.proj q₀ = MappingTorusB.mk φ (x₀, 0) ∧ ∀ γ : Path x₀ x₀,
    pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ K.Γ ∧
    ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ →
      (∀ t, K.proj (L t) = MappingTorusB.mk φ (γ t, 0)) →
      L 1 = (pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀

/-- A *holonomy representation* of the homeomorphism `φ` of the oriented surface `S`: a
homomorphism from `π₁(S, x₀)` to `PSL(2, ℂ)` that is the holonomy of a complete hyperbolic
structure of the mapping torus of `φ`, inducing its orientation, composed with the map induced by
the inclusion of `S` as the fibre at height `0`.  The base point of hyperbolic space is any point
over that of the fibre.

See more: bonahon-liu-quantum-teichmuller-representations p.33
See more: bonahon-liu-quantum-teichmuller-representations p.4
Convention: the mapping torus is oriented by the surface followed by the line, and hyperbolic space by its coordinates `(Re z, Im z, height)`; Mathlib multiplies loop classes with the second factor run first, so the lift of a loop ends at the image of the base point under the inverse of its holonomy. Stated for any homeomorphism of a surface; one whose mapping torus has no such structure has no holonomy representation. -/
def IsFibreHolonomy [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (φ : S ≃ₜ S) {x₀ : S}
    (r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∃ K : CompleteStructure (MappingTorusB φ), IsOrientedFor o φ K ∧
    ∃ q₀ : UpperHalfSpace, IsHolonomyAlong K q₀ r

end Hyperbolic
