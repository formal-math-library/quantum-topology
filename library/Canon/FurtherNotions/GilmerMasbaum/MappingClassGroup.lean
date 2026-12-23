/-
The extended mapping class group of a surface with coloured banded points.
-/
import Canon.WRT.MappingClassOperator
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The extended mapping class group of a surface with banded points

The extended mapping class group of a surface with coloured banded points acts linearly on the space
of the surface in the `SO(3)` theory.

## Main definition

* `FurtherNotions.GilmerMasbaum.extendedMappingClassGroup P`: this group, bundled as a group.
-/

open BordismB WRT

noncomputable section

namespace FurtherNotions.GilmerMasbaum

/-- The **extended mapping class group** `Γ̃(Σ)` of a surface `Σ` with the coloured banded points
`P`, bundled as a group, so that it is used as a type through the coercion of `GrpCat` to types.
Its elements are the pairs `(f, n)` of an integer `n` and a class `f` of orientation-preserving
diffeomorphisms of `Σ` which carry the banded points onto banded points of the same colour, up to
isotopy through such diffeomorphisms.  The product is that of
`StatementNotions.RibbonExtendedClass.instGroup`.

See more: gmw-integral-bases-tqft p.11
See more: gilmer-masbaum-integral-lattices-tqft p.25
Convention: diffeomorphisms stand for homeomorphisms; they keep the directions of the points; `(f, n)` is the mapping cylinder of `f` of weight `n`. -/
abbrev extendedMappingClassGroup {S : ExtendedSurface} (P : BandedPoints S) : GrpCat :=
  GrpCat.of (StatementNotions.RibbonExtendedClass P)

end FurtherNotions.GilmerMasbaum
