import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.StrictHigher
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.CategoryTheory.Enriched.Functor
import Canon.CategoryTheory.Bicategory.Free.Quiver
import Mathlib.CategoryTheory.Bicategory.Free
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.Topology.UnitInterval

universe w v u

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Computad

variable (K : Computad.{u, v, w})

/-- Not the library's main version. The object type of the free bicategory `F^b K`: the objects of `K`. Its
1-cells are Mathlib's bracketed words `FreeBicategory.Hom` (CMS's diagrams, composed without
identification), its 2-cells `f ⟶ g` are the 2-cells `flat f ⟶ flat g` of `F K`, and its
constraints are identities. See CMS, p. 18. -/
def FreeBicategoryOld : Type u := K.Obj

variable {K}

/-- Not the library's main version. The 1-cells of `F^b K`: bracketed words in the edges of `K` (Mathlib's
`FreeBicategory.Hom`), composed by juxtaposition without identifying bracketings or units.
See CMS, p. 18. -/
scoped instance : CategoryStruct.{max u (v + 1)} K.FreeBicategoryOld where
  Hom a b := CategoryTheory.FreeBicategory.Hom (B := K.Obj) a b
  id a := CategoryTheory.FreeBicategory.Hom.id (B := K.Obj) a
  comp f g := CategoryTheory.FreeBicategory.Hom.comp f g

/-- Not the library's main version. The hom-categories of `F^b K`: the 2-cells `f ⟶ g` are the 2-cells
`flatHom f ⟶ flatHom g` of `F K`, composed as in `F K`. See CMS, p. 18. -/
scoped instance FreeBicategory.homCategoryOld (a b : K.FreeBicategoryOld) : Category (a ⟶ b) where
  Hom f g := FreeBicategory.flatHom f ⟶ FreeBicategory.flatHom g
  id f := 𝟙 (FreeBicategory.flatHom f)
  comp η θ := CategoryStruct.comp (obj := Free.of a ⟶ Free.of b) η θ
  id_comp η := Category.id_comp (obj := Free.of a ⟶ Free.of b) η
  comp_id η := Category.comp_id (obj := Free.of a ⟶ Free.of b) η
  assoc η θ ι := Category.assoc (obj := Free.of a ⟶ Free.of b) η θ ι

end CategoryTheory.Computad

namespace CategoryTheory.Computad

open CategoryTheory.Computad.FreeBicategory

/-- The 2-cells `f ⟶ g` of `F^b K` are the 2-cells of `F K` between the flattenings of `f` and
`g`. Catches 2-cells taken in another presentation (fewer or more relations, e.g. `F^p K`, or
all parallel 2-cells identified). Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem freeBicategory_hom₂_old {K : Computad.{u, v, w}} {a b : K.FreeBicategoryOld}
    (f g : a ⟶ b) :
    (f ⟶ g) = (Free.ofHom1 (R := K.noRel) (ic := true) (FreeBicategory.flat f) ⟶
      Free.ofHom1 (FreeBicategory.flat g)) :=
  rfl

end CategoryTheory.Computad
