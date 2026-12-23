/-
Labels of strings are labels of the cells of their space.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelsOne
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelsProductTwo
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelsTwo

/-!
# Labels of strings are labels of cells

## Main results

* `FurtherProofs.CatC.IsStringLabelling.isLabelling`
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe
  HigherFusion HigherCat.NUpleSimplicialSpace

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}}
  {o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)}
  {L : ∀ A B : CatCObj, (A ⟶ B) ⥤ Strings ![o A, o B]}
  {t : CatCProducts → (column Q (2 : ℕ)).obj (op ⦋0⦌)}

/-- Labels of the strings of a diagram make the cells of its space those of `Cat_ℂ`. -/
theorem IsStringLabelling.isLabelling [Quiver.IsThin ((column Q (1 : ℕ)).obj (op ⦋0⦌))]
    (h : IsStringLabelling Q o L t) (hQ : IsStringColumn (column Q (1 : ℕ)))
    (hd : ∀ x y : (column Q (1 : ℕ)).obj (op ⦋0⦌), (x ⟶ y) → x = y) :
    IsLabelling (nerveGamma Q) (objLabel o) (oneLabel L) (twoLabel L) where
  one_id := h.homMk_oneLabel_id
  two_id := homMk_twoLabel_id
  composition := h.exists_composition
  two_comp := homMk_twoLabel_comp
  obj_essSurj x := by
    obtain ⟨y, hy⟩ : ∃ y, point (column Q (1 : ℕ)) y = x :=
      chainVertex_surjective (A := (column Q (1 : ℕ)).obj (op ⦋0⦌)) x
    obtain ⟨A, f, hf⟩ := h.obj_essSurj y
    exact ⟨A, hy ▸ isEquivalentObj_point_of_isInvertibleString hQ hd f hf⟩
  one_essSurj {A B} x :=
    have := h.isEquivalence A B
    exists_isEquivalentObj_oneLabel hd x
  two_bijective {A B} F G :=
    have := h.isEquivalence A B
    bijective_homMk_twoLabel hd F G
  two_discrete := isHomotopyDiscrete_twoLabel hd
  unit := by
    obtain ⟨e, f, hf⟩ := h.unit
    exact ⟨gammaPoint e, (objMap_point ((Functor.curry.obj Q).map (SegalGamma.unitHom (1 : ℕ)))
      rfl).symm ▸ isEquivalentObj_point_of_isInvertibleString hQ hd f hf⟩
  product := h.isProductFamily
  product_two := h.isProductTwo

end FurtherProofs.CatC
