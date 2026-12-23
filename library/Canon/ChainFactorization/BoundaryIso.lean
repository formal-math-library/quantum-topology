/-
Identifications of the boundary objects of open–closed surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli

/-!
# Identifications of boundary objects

An open–closed boundary object consists of numbered closed boundaries and numbered open
boundaries, each open one with a brane at either end.  An identification renumbers them.

## Main definitions

* `ChainFactorization.BoundaryIso`: bijections of closed and of open boundaries keeping branes.
-/

universe u

namespace ChainFactorization

variable {L : Type u}

/-- An identification of two boundary objects `α` and `β`: a bijection of their closed boundaries
and a bijection of their open boundaries that keeps the brane at each of the two ends; these are
the symmetry maps between objects.

See more: costello-tcft-calabi-yau p.32 -/
structure BoundaryIso (α β : OpenClosedBoundary L) where
  /-- The bijection of closed boundaries. -/
  closed : Fin α.numClosed ≃ Fin β.numClosed
  /-- The bijection of open boundaries. -/
  intervals : Fin α.numOpen ≃ Fin β.numOpen
  src_eq : ∀ o, β.src (intervals o) = α.src o
  tgt_eq : ∀ o, β.tgt (intervals o) = α.tgt o

end ChainFactorization
