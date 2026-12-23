/-
The graph-like bases of the integral lattices of surfaces with coloured banded points.
-/
import Canon.FurtherTheorems.GraphLikeBasis.BasisVector
import Canon.WRT.IntegralLattice
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The graph-like basis of a surface with coloured points

* `FurtherNotions.GilmerMasbaum.exists_pointBasis`: the vectors of the small colourings of a lollipop
  tree are a basis of the integral lattice of a surface of positive genus with coloured points.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace FurtherTheorems.GraphLikeBasis

namespace FurtherNotions.GilmerMasbaum

/-- **The graph-like basis of the integral lattice of a surface with coloured points.**  Let
`p ≥ 5` be prime, `A` a primitive `2p`-th root of unity, `ζ = A²` and `h = 1 - ζ`, and let `S` be a
closed connected surface of genus `g ≥ 1` with banded points of colours up to `p - 2` and of even
sum.  Let `G` be a lollipop tree in a disc with `g` holes, which is a regular neighbourhood of it,
and let `κ` identify the handlebody `H` with boundary `S`, of any weight, with the product of this
disc with holes and an interval, where the banded points are the ends of `G` at its univalent
vertices.  Then each small colouring of `G` has exactly one vector `b(a, b, c)`, it lies in the
lattice `S_p` of `S`, spanned over `O_p` by the vectors of the 3-manifolds without closed components
with boundary `S`, and these vectors are a basis of `S_p` over `O_p`.

Catalogue: qt-thm-w-std-gilmer-masbaum-basis-coloured-points

First proved or stated (we believe): Gilmer, Masbaum (2004), Integral lattices in TQFT.
See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.8
See more: gilmer-masbaum-integral-lattices-tqft p.7 -/
theorem exists_pointBasis (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ) (hg : 1 ≤ g)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsLollipopTree G loop)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i)) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) (point : Fin nV → ℕ)
    (hκ : IsPlanarProduct g G o point P H κ) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A) (lattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsBasisVector G loop o point H κ σ v ↔ v = b σ :=
  sorry

end FurtherNotions.GilmerMasbaum
