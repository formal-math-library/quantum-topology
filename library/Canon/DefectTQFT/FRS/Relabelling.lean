/-
World sheets with other fields on the same insertions.
-/
import Canon.DefectTQFT.FRS.Double

/-!
# World sheets with other fields

The fields of the insertions of a world sheet may be changed within their spaces of fields, all
else being kept; the doubles are then the same.

## Main definitions

* `DefectTQFT.FRS.WorldSheet.withFields X F F'`: the sheet `X` with the bulk fields `F` and the
  boundary fields `F'`.
* `DefectTQFT.FRS.Double.withFields D F F'`: a double of `X` as a double of that sheet.
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The world sheet `X` with the bulk fields `F` and the boundary fields `F'` at its insertions:
surface, points, germs, objects and modules are those of `X`.

See more: standard textbooks
Convention: only the morphisms in the labels change, within the same spaces of fields. -/
def WorldSheet.withFields (X : WorldSheet k A)
    (F : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
    (F' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c)) :
    WorldSheet k A :=
  { X with
    bulkField := fun c => (F c).1
    bulkField_mem := fun c => (F c).2
    bdryField := fun c => (F' c).1
    bdryField_mem := fun c => (F' c).2 }

/-- A double of `X` as a double of `X` with other fields: the double does not depend on the
morphisms in the labels.

See more: ffrs-tft-construction-rcft p.17 ; ffrs-tft-construction-rcft p.53
Convention: the same surface, embedding and height. -/
def Double.withFields {X : WorldSheet k A} (D : Double X)
    (F : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
    (F' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c)) :
    Double (X.withFields F F') :=
  ⟨D.height, D.isBoundaryDefining, D.surface, D.incl, D.contMDiff_incl, D.injective_incl,
    D.injective_mfderiv_incl, D.range_incl, D.upper_orientation, D.lower_orientation,
    D.lagrangian_eq, D.marks_bulk, D.marks_bulk_opposite, D.marks_bdry, D.marks_over⟩

end DefectTQFT.FRS

end
