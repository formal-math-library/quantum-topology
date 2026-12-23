/-
The bicategory of Calabi–Yau objects is a bigroupoid.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauBicategory
import Canon.Lemmas.Bicategory.CalabiYauTransport

/-!
# The bicategory of Calabi–Yau objects is a bigroupoid

In the bicategory `CY(C)` of Calabi–Yau objects of a symmetric monoidal bicategory `C` every
1-cell is an equivalence and every 2-cell is invertible.  A 1-cell is an equivalence `f` of `C`
that is compatible with the trivialisations of the Serre automorphisms; an inverse of `f` in
`C` is compatible with them as well, because a Calabi–Yau structure is carried along an
equivalence in exactly one way and the compatibility is not changed by an invertible 2-cell.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

variable {C : SymMonBicat.{w, v, u}}

/-- Every 1-cell of the bicategory of Calabi–Yau objects is an equivalence of this bicategory:
an inverse in `C` of the equivalence under it is an equivalence compatible with the
trivialisations in the other direction, and the two invertible 2-cells of `C` are 2-cells of
the bicategory. -/
theorem calabiYau_isEquivalence {X Y : C.CalabiYauObject} (f : X ⟶ Y) : IsEquivalence f := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := (isEquivalence_iff_exists_equivalence f.1).2 f.2.1
  exact ⟨⟨f', (isEquivalence_iff_exists_equivalence f').1 ⟨f.1, ⟨j.symm⟩, ⟨i.symm⟩⟩,
      f.2.2.of_inverse i j⟩,
    ⟨@Iso.mk _ (calabiYauHomCategory _ _) _ _ i i.symm (Iso.ext i.hom_inv_id)
      (Iso.ext i.inv_hom_id)⟩,
    ⟨@Iso.mk _ (calabiYauHomCategory _ _) _ _ j j.symm (Iso.ext j.hom_inv_id)
      (Iso.ext j.inv_hom_id)⟩⟩

/-- Every 2-cell of the bicategory of Calabi–Yau objects is invertible. -/
theorem calabiYau_isIso {X Y : C.CalabiYauObject} {f g : X ⟶ Y} (η : f ⟶ g) : IsIso η :=
  ⟨⟨η.symm, Iso.ext η.hom_inv_id, Iso.ext η.inv_hom_id⟩⟩

end CategoryTheory.Bicategory.SymMonBicat
