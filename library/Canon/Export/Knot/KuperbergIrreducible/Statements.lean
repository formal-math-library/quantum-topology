import Canon.Manifold.DiffeomorphicPairs
import Canon.Virtual.StableDiffeomorphism

/-!
# Irreducible representatives of links in thickened surfaces
-/

open scoped Manifold ContDiff
open Virtual

namespace Export

/-- Kuperberg's theorem, for unoriented and for oriented links in thickened surfaces: stable
equivalence, in which every orientation-preserving diffeomorphism of thickened surfaces counts as
a move, relates each link to an irreducible one, and two irreducible links which it relates
differ by one such diffeomorphism carrying one link to the other.

Catalogue: qt-thm-w-export-kuperberg-irreducible-representative-proved
Convention: homeomorphisms are diffeomorphisms, in the smooth category; the links lie in the interior and meet each component of the thickened surface; unoriented links are compared as subsets and oriented ones with their parameters up to labels, isotopy being a move. -/
theorem kuperberg_irreducible_representative :
    ((∀ P : SurfaceLink, ∃ Q : SurfaceLink, P.StablyDiffeomorphic Q ∧ Q.IsIrreducible) ∧
      ∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible → Q.StablyDiffeomorphic Q' →
        (Q.orientation.prod (Manifold.Orientation.icc 0 1)).DiffeomorphicPairs
          (Q'.orientation.prod (Manifold.Orientation.icc 0 1)) Q.link.carrier Q'.link.carrier) ∧
    (∀ P : SurfaceLink, ∃ Q : SurfaceLink, P.OrientedStablyDiffeomorphic Q ∧ Q.IsIrreducible) ∧
      ∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible →
        Q.OrientedStablyDiffeomorphic Q' → Q.IsOrientedDiffeomorphic Q' := sorry

end Export
