/-
Product coordinates on the region between nested balls.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Knot.Cobordism
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedBoundary

/-!
# Coordinates on an annulus

The region between nested 4-balls is a product of the 3-sphere and an interval.  Leaving out one
segment off the surface turns a morphism of linked balls into a link cobordism in `ℝ³ × [0, 1]`.

## Main definitions

* `FoamCat.BallCobordism.IsAnnulusChart f Θ`: product coordinates adapted to `f`.
* `FoamCat.IsSphereChart q τ`: `τ` is the inverse of a chart of `S³` minus `q`.
* `FoamCat.BallCobordism.IsCobordismInCoordinates f Θ τ S`: `S` is the surface of `f` in them.
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace FoamCat

/-- The map `τ` is the inverse of an orientation-preserving diffeomorphism from the unit sphere of
`ℝ⁴` minus the point `q` onto `ℝ³`.

See more: mww-invariants-4-manifolds p.22
Convention: a chart is recorded by its inverse; the sphere is the oriented boundary of the unit ball, outward normal first. -/
def IsSphereChart (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3) ∞ τ ∧ Function.Injective τ ∧ Set.range τ = {q}ᶜ ∧
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) τ

namespace BallCobordism

variable {X Y : BallLink}

/-- The map `Θ` is product coordinates on the region of `f` between the two balls: on the product
of `S³` and `[0, 1]` it is a diffeomorphism onto the region, with the top going positively onto
the outer boundary and the bottom onto the inner sphere, and near both ends the surface is, in
these coordinates, a product over its boundary link.

See more: mww-invariants-4-manifolds p.22
Convention: a diffeomorphism is a smooth bijection with bijective differentials; the source's `Y ≅ S³ × I` is taken adapted to the surface, which is a product near both ends in it, else it gives no link cobordism of `ℝ³`; that the bottom is positive for the inner ball is a consequence. -/
def IsAnnulusChart (f : BallCobordism X Y)
    (Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space) : Prop :=
  let D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := Set.univ ×ˢ Set.Icc 0 1
  ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ D ∧ Set.InjOn Θ D ∧
    (∀ q ∈ D, Function.Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ D q)) ∧
    Θ '' D = (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ ∧
    (Manifold.sphereOrientation 3).IsBoundary (fun p => Θ (p, 1)) Y.orientation ∧
    Θ '' (Set.univ ×ˢ {0}) = f.embedding '' (𝓡∂ 4).boundary X.space ∧
    ∃ ε > 0, ∀ p, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t < ε → (Θ (p, t) ∈ f.surface.carrier ↔ Θ (p, 0) ∈ f.embedding '' X.link.carrier)) ∧
      (1 - ε < t → (Θ (p, t) ∈ f.surface.carrier ↔ Θ (p, 1) ∈ Y.link.carrier))

/-- The link cobordism `S` of `ℝ³` is the surface of `f` read in the coordinates `Θ` and the chart
`τ` of the sphere: it consists in the slab of the points that they map into the surface, and
between the ends the image of a positive basis of it, taken in the other order, is positive on the
surface.  The coordinates are product coordinates of `f`, and the segment over the point left out
by the chart misses the surface.

See more: mww-invariants-4-manifolds p.22
Convention: link cobordisms of `ℝ³` are oriented by velocity then upward vector, so their boundary is incoming minus outgoing, that of a morphism of balls outgoing minus incoming; hence the swap, which keeps the directions of the links at both ends. It is compared at interior heights, fixing it on the slab. -/
def IsCobordismInCoordinates (f : BallCobordism X Y)
    (Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space)
    (τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    (S : Knot.LinkCobordism K K') : Prop :=
  f.IsAnnulusChart Θ ∧
    (∃ q, IsSphereChart q τ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) ∧
    (∀ i s, Θ (τ (K i s), 0) = f.embedding (X.link i s)) ∧
    (∀ i s, Θ (τ (K' i s), 1) = Y.link i s) ∧
    (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ Θ (τ x, t) ∈ f.surface.carrier) ∧
    ∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      Knot.IsPositiveChart S.carrier S.coframe V φ →
      ∀ v ∈ V, (φ v).2 ∈ Set.Ioo (0 : ℝ) 1 →
        let F : ℝ × ℝ → Y.space := fun w => Θ (τ (φ w).1, (φ w).2)
        ((⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ)⟩,
          ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ)⟩) :
            TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈ f.surface.frames

end BallCobordism

end FoamCat

end
