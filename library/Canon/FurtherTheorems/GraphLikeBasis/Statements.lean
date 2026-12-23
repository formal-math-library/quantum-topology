import Canon.FurtherTheorems.GraphLikeBasis.BasisVector
import Canon.WRT.IntegralLattice
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The graph-like basis of a surface with coloured points

* `FurtherTheorems.GraphLikeBasis.exists_graphLikeBasis`: the graph-like vectors of a lollipop tree
  are a basis of the integral lattice of the `SO(3)` theory.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

namespace FurtherTheorems.GraphLikeBasis

/-- **The graph-like basis of a surface with coloured points.**  Let `p ≥ 5` be prime and `A` a
primitive `2p`-th root of unity.  Let the surface `S`, with banded points of colours up to `p - 2`
and of even sum, bound a handlebody `H` of genus `g ≥ 0`, the product of a disc with holes and an
interval with the points at level zero, and let `G` be a lollipop tree in the disc whose univalent
vertices are the points, or for `g = 0`, where there are no loops, any uni-trivalent tree.  Then
each small colouring of `G` has exactly one graph-like vector, and these vectors are a basis over
`O_p` of the lattice `S_p`, spanned by the vectors of the connected 3-manifolds with boundary `S`.

Catalogue: qt-thm-w-part-gilmer-masbaum-integral-tqft-1

See more: gilmer-masbaum-integral-lattices-tqft p.9 -/
theorem exists_graphLikeBasis (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsLollipopTree G loop ∨ g = 0 ∧ IsUnitrivalentGraph G g)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i)) (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    (κ : H.toBordismB.carrier → F × ℝ) (point : Fin nV → ℕ)
    (hκ : IsPlanarProduct g G o point P H κ) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsGraphLikeVector G loop o point H κ σ v ↔ v = b σ :=
  sorry

end FurtherTheorems.GraphLikeBasis
