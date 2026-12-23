import Canon.CategoryTheory.Limits.FunctorTensorProduct
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Tactic.Linarith

namespace CategoryTheory

open Limits

/-- The full subcategory of the non-zero rationals, in `ℚ` ordered as a category.
Original citation: Riehl, Categorical Homotopy Theory, §13.6.
See more: Adámek, Herrlich, Strecker, Abstract and Concrete Categories; Lurie, Kerodon.

Catalogue: ht-def-dense-subcategory. -/
abbrev nonzeroRat : ObjectProperty ℚ := fun q => q ≠ 0

/-- The subcategory is proper: `0` does not lie in it, so the witness is not the whole category.
Original citation: Riehl, Categorical Homotopy Theory, §13.6.
See more: Adámek, Herrlich, Strecker, Abstract and Concrete Categories; Lurie, Kerodon.
Catalogue: ht-def-dense-subcategory. -/
theorem nonzeroRat_ne_top : nonzeroRat ≠ ⊤ := fun h =>
  (show nonzeroRat 0 from h ▸ trivial) rfl

/-- The non-zero rationals form a dense subcategory of `ℚ`: every rational is the canonical colimit
of the non-zero rationals below it (for `0`, the supremum of the negative rationals).
Original citation: Riehl, Categorical Homotopy Theory, §13.6.
See more: Adámek, Herrlich, Strecker, Abstract and Concrete Categories; Lurie, Kerodon.
Catalogue: ht-def-dense-subcategory. -/
theorem nonzeroRat_ι_isDense : nonzeroRat.ι.IsDense where
  isDenseAt Y := ⟨{
    desc := fun s => homOfLE (by
      have key (q : ℚ) (hq : q ≠ 0) (hqY : q ≤ Y) : q ≤ s.pt := by
        let j : CostructuredArrow nonzeroRat.ι Y :=
          CostructuredArrow.mk (homOfLE hqY : nonzeroRat.ι.obj ⟨q, hq⟩ ⟶ Y)
        exact leOfHom (s.ι.app j)
      change Y ≤ s.pt
      by_cases hY : Y = 0
      · subst hY
        by_contra h
        have h' : s.pt < 0 := lt_of_not_ge h
        have := key (s.pt / 2) (by intro h0; linarith) (by linarith)
        linarith
      · exact key Y hY le_rfl)
    fac := fun _ _ => Subsingleton.elim _ _
    uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

/-- The usual assumption, cocompleteness, fails of `ℚ`:
it is not cocomplete, having no initial object (no least element).
Original citation: Riehl, Categorical Homotopy Theory, §13.6.
See more: Adámek, Herrlich, Strecker, Abstract and Concrete Categories; Lurie, Kerodon.
Catalogue: ht-def-dense-subcategory. -/
theorem rat_not_hasColimits : ¬ HasColimits ℚ := by
  intro h
  have : HasInitial ℚ := inferInstance
  have h0 := leOfHom (initial.to ((⊥_ ℚ) - 1))
  linarith

end CategoryTheory
