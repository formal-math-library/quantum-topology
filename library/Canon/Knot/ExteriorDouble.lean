/-
The double of the complement of a knot or link in an oriented 3-manifold.
-/
import Canon.Knot.Tube
import Canon.TopManifold.Double

/-!
# The double of a knot complement

Let `K` be a knot, or more generally a link, in a 3-manifold `M` with an orientation `o`, and let
`T : Knot.Tube K` be a tubular neighbourhood of it.  The knot complement, in the sense of the
compact manifold `E = M ∖ N(K)`, is the exterior `T.exterior` of the tube; it is a 3-manifold
with boundary, oriented as a part of `M`, and its boundary is made of the boundary tori of the
tube.  The double of the knot complement is the double `D(E) = E ∪_∂E (−E)` of this oriented
manifold with boundary, in the sense of `TopManifold.IsDouble`: two copies of `E`, the second
with the opposite orientation, with the two copies of each boundary point identified.

As for doubles in general, being the double is a predicate on the inclusions `j₁ j₂ : E → N` of
the two copies into a space `N` with an orientation `ν`; orientations are `R`-orientations in
singular homology.

## Main definition

* `Knot.Tube.IsExteriorDouble T o ν j₁ j₂`: the maps `j₁ j₂` exhibit the space `N` with the
  orientation `ν` as the double of the exterior of the tube `T`, oriented by the orientation `o`
  of the ambient 3-manifold.
-/

open AlgebraicTopology
open scoped Manifold

universe u v

namespace Knot

namespace Tube

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The maps `j₁ j₂ : E → N` exhibit the space `N`, with the orientation `ν`, as the **double of
the complement** `D(E) = E ∪_∂E (−E)` of the knot or link `L` in the 3-manifold `M` with the
orientation `o`, formed with the tubular neighbourhood `T` of `L`.

* `E = M ∖ N(L)` is the exterior `T.exterior` of the tube, a 3-manifold with boundary; its
  boundary `∂E` is made of the boundary tori of the tube, one torus for a knot.
* `E` is oriented as a part of `M`: the orientation `μ` of its interior `E ∖ ∂E` is the
  restriction of `o`, that is, the inclusion of the interior into `M` sends `μ_x` to `o_x` in the
  local homology `H_3(M | x; R)`.
* `N` with `ν` is the double of `E` with `μ` in the sense of `TopManifold.IsDouble`: `N` is two
  copies of `E`, embedded by `j₁` and `j₂`, glued along `∂E` by the identity, the orientation
  `ν` is that of `E` on the first copy and the opposite one on the second copy.

For a link in a closed 3-manifold the space `N` is a closed 3-manifold, and `o`, `j₁` and `j₂`
determine `ν`.

See more: detcherry-kalfagianni-yang-tv-volume p.19
See more: detcherry-kalfagianni-yang-tv-volume p.19
Convention: a predicate on the inclusions j₁, j₂ of the two copies in a space N oriented by ν, true of every model of the quotient; N(K) is the open unit disc bundle of a given tube T; orientations are R-orientations in singular homology (source: R = ℤ); links and any 3-manifold M allowed. -/
def IsExteriorDouble {R : Type v} [CommRing R] (T : Tube L) (o : TopManifold.ROrientation R 3 M)
    {N : Type u} [TopologicalSpace N] (ν : TopManifold.ROrientation R 3 N)
    (j₁ j₂ : T.exterior → N) : Prop :=
  ∃ μ : TopManifold.ROrientation R 3 ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ,
    (∀ x : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ,
      (homologyAlong.map R
        (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) x 3).hom (μ.toFun x).val =
          (o.toFun ((x : ↥T.exterior) : M)).val) ∧
      TopManifold.IsDouble μ ν j₁ j₂

end Tube

end Knot
