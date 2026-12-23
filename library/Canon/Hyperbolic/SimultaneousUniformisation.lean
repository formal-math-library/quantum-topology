/-
Representations that uniformise two marked complex structures of a surface at once.
-/
import Canon.Geometry.Manifold.SurfaceComplexStructure
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.LimitSet
import Canon.Surface.Curve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Covering.Basic

/-!
# Simultaneous uniformisation: the notions

A representation `ρ` of the fundamental group of a surface `S` in `PSL(2, ℂ)` uniformises a pair
of complex structures of `S`, marked by the identity map, when its image is a discrete group with
a Jordan curve as limit set and the two discs beside the curve are, through `ρ`, the universal
covers of the two structures.

## Main definitions

* `Hyperbolic.IsUniformisingCovering X ρ D p`: the quotient of the region `D` of the Riemann
  sphere by the image of `ρ` is `(S, X)`, by the map `p` and compatibly with the marking.
* `Hyperbolic.UniformisesPair X Y ρ`: `ρ` is faithful and discrete, its limit set is a Jordan
  curve and the quotients of the two discs beside it are `(S, X)` and `(S, Y)`.
-/

open scoped Manifold MatrixGroups ContDiff

namespace Hyperbolic

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [Fact (Module.finrank ℝ ℂ = 2)] {s₀ : S}

/-- The map `p` presents the surface `S` with the complex structure `X`, compatibly with the
marking, as the quotient of the region `D` of the Riemann sphere by the image of the
representation `ρ` of `π₁(S, s₀)`: `D` is open and invariant, `p` restricted to `D` is a covering
onto `S` whose fibres are exactly the orbits, in every Möbius coordinate it carries multiplication by `i`
to `X`, and `D` has a point `x` over `s₀` such that each class `γ` has a loop whose lift runs from
`ρ γ · x` to `x`.

See more: standard textbooks
Convention: the quotient is given by its projection, a map on the whole sphere of which only the values on `D` are used; the marking is the identity of `S`; the lift ends, rather than starts, at `x`, which makes `ρ` multiplicative for Mathlib's product of loops, right factor first. -/
structure IsUniformisingCovering (X : Surface.ComplexStructure ℂ S)
    (ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)) (D : Set (OnePoint ℂ)) (p : OnePoint ℂ → S) :
    Prop where
  /-- The region is open. -/
  isOpen : IsOpen D
  /-- The points of the region with the image of a given one are the points of its orbit, so
  that the region is invariant and the fibres are the orbits. -/
  fibre_eq_orbit : ∀ y ∈ D, ∀ z, z ∈ D ∧ p z = p y ↔
    ∃ h : SL(2, ℂ), (h : PSL(2, ℂ)) ∈ ρ.range ∧ moebiusAtInfinity h y = z
  /-- The projection is a covering on the region. -/
  isCoveringMap : IsCoveringMap (D.domRestrict p)
  /-- The projection is onto the surface. -/
  surjOn : Set.SurjOn p D Set.univ
  /-- In every Möbius coordinate the projection is smooth and holomorphic for the structure. -/
  holomorphic : ∀ (h : SL(2, ℂ)) (z : ℂ), moebiusAtInfinity h z ∈ D →
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => p (moebiusAtInfinity h w)) z ∧
      ∀ v : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => p (moebiusAtInfinity h w)) z (Complex.I * v) =
          X.J (p (moebiusAtInfinity h z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => p (moebiusAtInfinity h w)) z v)
  /-- Some point over the base point marks the quotient by `ρ`. -/
  exists_marking : ∃ x ∈ D, p x = s₀ ∧ ∀ (γ : FundamentalGroup S s₀) (h : SL(2, ℂ)),
    (h : PSL(2, ℂ)) = ρ γ →
      ∃ (c : Path (moebiusAtInfinity h x) x) (σ : Path s₀ s₀),
        (∀ t, c t ∈ D) ∧ (∀ t, p (c t) = σ t) ∧ FundamentalGroup.fromPath ⟦σ⟧ = γ

/-- The representation `ρ` of `π₁(S, s₀)` **simultaneously uniformises** the complex structures
`X` and `Y` of `S`, marked by the identity: it is faithful with discrete image, the limit set of
the image is a Jordan curve, and the complement of this curve consists of two disjoint open discs,
each invariant under the image, the quotient of the first being `(S, X)` and of the second
`(S, Y)`, compatibly with the markings.

See more: standard textbooks
Convention: the discs are in the order of the structures; that `X` and `Y` induce opposite orientations is no part of the notion. -/
def UniformisesPair (X Y : Surface.ComplexStructure ℂ S)
    (ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)) : Prop :=
  Function.Injective ρ ∧ DiscreteTopology ρ.range ∧
    Surface.IsSimpleClosedCurve (pslLimitSet ρ.range) ∧
    ∃ D : Fin 2 → Set (OnePoint ℂ),
      Disjoint (D 0) (D 1) ∧ D 0 ∪ D 1 = (pslLimitSet ρ.range)ᶜ ∧
      ∀ i, Nonempty (D i ≃ₜ Metric.ball (0 : ℂ) 1) ∧
        ∃ p : OnePoint ℂ → S, IsUniformisingCovering (![X, Y] i) ρ (D i) p

end Hyperbolic
