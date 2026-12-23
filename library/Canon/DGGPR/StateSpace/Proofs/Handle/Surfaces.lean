/-
The surfaces under the fingers of the model as surfaces with rows.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.RowColour
import Canon.DGGPR.StateSpace.Proofs.Model.RowSites

/-!
# The surfaces of the model

The model pair of sites on the standard surface has the right half first.  The surface under one
finger is the surface with a row of two marks in a half, and the
surface under both that with the row of four, as objects of the category of cobordisms.

## Main definitions

* `FieldTheoryResults.DGGPR.modelBundle`: the dual of the row under a finger.
* `FieldTheoryResults.DGGPR.underRowIso`, `FieldTheoryResults.DGGPR.doubleRowIso`: the isomorphisms with the rows.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Finger DGGPR.StateSpace DGGPR.Spanning
open DefectTQFT.HandlebodyModel (handleSurface)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} (g : ℕ)

/-- The row of the surface under both fingers, of colours `A` at the first site and `B` at the
second. -/
abbrev pairFingerRow (A B : C) : List (C × Bool) :=
  fingerRow B ++ fingerRow A

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (L : CobordismLaws C)

/-- The bundle of a finger: the dual of the row of its two marks. -/
def modelBundle [BraidedCategory C] (A : (isProjective C).FullSubcategory) :
    (isProjective C).FullSubcategory :=
  ⟨((rowObj (fingerRow A.obj))ᘁ : C),
    isProjective_rightDual (isProjective_rowObj _ ⟨(A.obj, true), List.mem_cons_self, A.property⟩)⟩

/-- The surface under a finger is that with the row of two in its half. -/
def underRowIso (i : Member C) :
    (rowSitePair g).under (L := L) i ≅
      ⟨rowSurface g (Shrink.half (!i.1)) (fingerRow i.2.obj)⟩ :=
  Cob.isoMk (marksIso (S := baseSurface (C := C) g)
    (hm := ((rowSitePair g).site i.1 i.2.obj).surface.finite_marks)
    (hi := ((rowSitePair g).site i.1 i.2.obj).surface.injOn_pt)
    (hm' := (rowSurface g (Shrink.half (!i.1)) (fingerRow i.2.obj)).finite_marks)
    (hi' := (rowSurface g (Shrink.half (!i.1)) (fingerRow i.2.obj)).injOn_pt)
    (marks_surface_rowSite g (!i.1) i.2.obj))

/-- The surface under both fingers is that with the row of four. -/
def doubleRowIso (p : ColourPair C) :
    (⟨(rowSitePair g).double false p.1.obj p.2.obj⟩ : Cob L) ≅
      ⟨rowSurface g Shrink.id (pairFingerRow p.1.obj p.2.obj)⟩ :=
  Cob.isoMk (marksIso (S := baseSurface (C := C) g)
    (hm := ((rowSitePair g).double false p.1.obj p.2.obj).finite_marks)
    (hi := ((rowSitePair g).double false p.1.obj p.2.obj).injOn_pt)
    (hm' := (rowSurface g Shrink.id (pairFingerRow p.1.obj p.2.obj)).finite_marks)
    (hi' := (rowSurface g Shrink.id (pairFingerRow p.1.obj p.2.obj)).injOn_pt)
    (marks_double_rowSitePair g false p.1.obj p.2.obj))

end FieldTheoryResults.DGGPR

end
