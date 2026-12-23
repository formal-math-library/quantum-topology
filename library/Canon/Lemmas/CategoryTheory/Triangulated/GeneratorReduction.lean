import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus

/-!
# Reduction to generators

Let `S` be a class of objects that generates a triangulated category under triangles and
coproducts.  The unit of an adjunction of exact functors that preserve coproducts is invertible if
it is on `S`.

## Main results

* `CategoryTheory.ObjectProperty.isLocalizing_inverseImage`: inverse images.
* `CategoryTheory.Triangulated.isIso_unit_app_of_localizingClosure`: units of adjunctions.
-/

universe w

namespace CategoryTheory

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D]
  [HasShift C ℤ] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- **Inverse images of localizing subcategories** are localizing. -/
theorem ObjectProperty.isLocalizing_inverseImage (P : ObjectProperty D) [P.IsLocalizing.{w}]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] :
    (P.inverseImage F).IsLocalizing.{w} where
  isClosedUnderCoproducts _ := ⟨fun _ ⟨p⟩ => P.prop_of_isColimit
    (isColimitOfPreserves F p.isColimit) fun j => p.prop_diag_obj j⟩

namespace Triangulated

variable {S : ObjectProperty C} (hS : ∀ X, S.localizingClosure.{w} X)

include hS

/-- **The unit of an adjunction** of exact functors that preserve coproducts is invertible if it is
at the shifts of generators. -/
theorem isIso_unit_app_of_localizingClosure {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ]
    [L.IsTriangulated] [R.CommShift ℤ] [R.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) L]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R]
    (h : ∀ X, S X → ∀ n : ℤ, IsIso (adj.unit.app (X⟦n⟧))) (X : C) : IsIso (adj.unit.app X) := by
  have hl : adj.unit.shiftInvertible.IsLocalizing.{w} :=
    { isClosedUnderCoproducts := fun J =>
        adj.unit.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J) }
  exact (NatTrans.isIso_app_iff_of_iso _ ((shiftFunctorZero C ℤ).app X)).1 (hS X _ hl h 0)

end Triangulated

end CategoryTheory
