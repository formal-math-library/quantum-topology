/-
The category of chains on the moduli spaces of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Laws

/-!
# The category of chains on the moduli spaces of open–closed surfaces

The chains on the moduli spaces of Riemann surfaces with open and closed boundaries, with
coefficients in a power of the determinant lines, are the morphisms of a category.

## Main definitions

* `FurtherNotions.OpenClosedModuli.OpenClosedChains`: the category, with its composition in
  `OpenClosedChains.category`.
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- An object `(C, O, s, t)` of the category of chains on the moduli spaces of Riemann surfaces with
open and closed boundaries, with coefficients in the `d`-th power of the determinant lines: a
boundary type.  The ground field and `d` only tell the categories apart.  The category is
quasi-isomorphic to the cellular category of open–closed surfaces, as a differential graded
symmetric monoidal category, by theorem
`FurtherNotions.OpenClosedModuli.quasiIsomorphic_openClosedChains`.

See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.20
Convention: only the objects; the morphisms are given in `OpenClosedChains.category`, their grading and differential in `OpenClosedChains.chainDGCategory`, and disjoint union in `OpenClosedChains.disjointUnion`. -/
structure OpenClosedChains (K : Type u) (d : ℤ) (L : Type u) : Type u where
  /-- The numbers of boundaries and the D-branes at the ends of the open ones. -/
  boundary : OpenClosedBoundary L

namespace OpenClosedChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The category `OC^d_Λ` for the set `Λ` of D-branes: the morphisms are the complexes of chains on
the moduli spaces of surfaces with open and closed boundaries, with coefficients in the `d`-th
powers of the determinant lines.  Surfaces are composed by gluing along all boundaries in between,
and the identities are the thinnest strips and annuli.  As a differential graded symmetric monoidal
category it is quasi-isomorphic to Costello's cellular model of the category, by functors that
respect the types of boundaries: `FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`.
Strips and annuli of any length are homologous to the thinnest ones:
`FurtherNotions.OpenClosedModuli.exists_boundary_eq_sub_thin`.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.19
Convention: only the category; grading, differential and disjoint union are given by definitions of their own. Sections are multiplied by the isomorphisms of `IsGluing`. Strips and annuli have length `≥ 0` (source: `0`, homotopy equivalent). -/
instance category : Category.{u} (OpenClosedChains K d L) where
  Hom X Y := (moduliComplex K X.boundary Y.boundary).obj (det K d X.boundary Y.boundary)
  id X := thin K d (.refl X.boundary)
  comp f g := OpenClosedModuli.comp K d _ _ _ g f
  id_comp f := comp_thin_refl f
  comp_id f := thin_refl_comp f
  assoc f g h := (comp_assoc h g f).symm

end OpenClosedChains

end FurtherNotions.OpenClosedModuli

end
