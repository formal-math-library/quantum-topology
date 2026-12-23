/-
Extended surfaces with coloured marked points.
-/
import Canon.Bordism.Extended
import Canon.LinearAlgebra.RaySpace

/-!
# Extended surfaces with coloured marked points

The quantum invariants of 3-manifolds with links give vector spaces for surfaces with finitely many
marked points, in which the links end.  At a marked point a link has a framing and a colour, and so
a marked point carries a direction in the surface and a colour.  Besides, the surface has a
Lagrangian subspace, as in `BordismB.ExtendedSurface`, which resolves the framing anomaly.

## Main definitions

* `FurtherNotions.MarkedExtendedSurface`: an extended surface with coloured marked points and a
  direction at each of them.
* `FurtherNotions.MarkedExtendedSurface.unmarked Y`: the extended surface `Y`, with no marked points.
  An extended surface is read in this way wherever one with marked points is expected.
-/

open BordismB
open scoped Manifold

namespace FurtherNotions

/-- An **extended surface with coloured marked points**: a closed oriented smooth surface `Σ` with a
Lagrangian subspace of its first real cohomology and a finite set of marked points, each with a
direction, a point of the ray space of the tangent space there, and a colour, a natural number.

These are the e-surfaces of Gilmer, Masbaum and van Wamelen, the objects of the theories `V_p`, but:
* a direction stands for a banded point, a small oriented arc through the point;
* the subspace is real and one of cohomology; Poincaré duality takes these subspaces to the
  Lagrangian subspaces of the first real homology, one to one
  (`FurtherNotions.MarkedExtendedSurface.exists_poincareDuality_lagrangian_iff`);
* that the colours are at most `p - 2`, with an even sum on every component, is a condition of `V_p`;
* points of colour `0` stay, while Gilmer and Masbaum identify the surface with that without them.

The marked surfaces of Andersen and Ueno have no colours, and their Lagrangian subspace is one of
the first integral homology and a sum over the components.

See more: andersen-ueno-rt-from-cft p.4
See more: gilmer-masbaum-integral-lattices-tqft p.25
See more: gmw-integral-bases-tqft p.7
Convention: the e-surface of the last page for any p, colour 0 kept as there; the Lagrangian subspace is real, by Poincaré dual classes, and any one of the whole surface, as for Walker, not only a sum over components; colours are those of Gilmer and Masbaum, whose bands follow the directions; it may be empty. -/
structure MarkedExtendedSurface extends ExtendedSurface where
  /-- The finite set of marked points. -/
  points : Finset surface.carrier
  /-- The direction at each marked point: a ray in the tangent space. -/
  ray : ∀ p : points, Module.RaySpace (TangentSpace (𝓡 2) (p : surface.carrier))
  /-- The colour of each marked point. -/
  colour : points → ℕ

namespace MarkedExtendedSurface

/-- The extended surface `Y`, with no marked points. The surfaces whose set of marked points is
empty are these, each of them for exactly one `Y` (theorem
`FurtherNotions.MarkedExtendedSurface.points_eq_empty_iff`), and their isotopy classes are those of the
orientation-preserving diffeomorphisms (theorem
`FurtherNotions.MarkedExtendedSurface.exists_markedClass_unmarked_equiv`).

See more: gilmer-masbaum-integral-lattices-tqft p.6 -/
abbrev unmarked (Y : ExtendedSurface) : MarkedExtendedSurface where
  toExtendedSurface := Y
  points := ∅
  ray p := absurd p.2 (Finset.notMem_empty _)
  colour p := absurd p.2 (Finset.notMem_empty _)

/-- An extended surface is one with marked points, namely with none. -/
instance : Coe ExtendedSurface MarkedExtendedSurface :=
  ⟨unmarked⟩

end MarkedExtendedSurface

end FurtherNotions
