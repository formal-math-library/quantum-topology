import Canon.AlgebraicTopology.Manifold.IntersectionForm

open CategoryTheory Opposite SimplexCategory
open scoped Manifold ContDiff

universe u

open AlgebraicTopology

namespace Manifold

/-- The Kirby–Siebenmann invariant: a class `ks(M) ∈ H⁴(M; ℤ/2)` for every connected closed
topological 4-manifold `M`, vanishing exactly when `M × ℝ` has a smooth structure. Since
`H⁴(M; ℤ/2) ≅ ℤ/2`, this law determines `ks`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.1, unnumbered (item (2)).
Catalogue: ht-def-kirby-siebenmann-invariant. -/
structure KirbySiebenmannInvariant where
  /-- The class `ks(M)`. -/
  toFun (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] : (TopCat.of M).singularCohomology (ZMod 2) 4
  /-- The obstruction law: `ks(M) = 0` exactly when `M × ℝ` (product topology) admits a
  boundaryless `C^∞` atlas on some model space. -/
  eq_zero_iff (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] : toFun M = 0 ↔
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (H : Type)
        (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
        (_ : ChartedSpace H (M × ℝ)), IsManifold I ∞ (M × ℝ)

end Manifold
