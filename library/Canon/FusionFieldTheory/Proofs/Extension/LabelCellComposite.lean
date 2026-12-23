/-
Classes of composites of arrows from 1-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites

/-!
# Classes of composites from 1-morphisms

An arrow whose 1-morphism is isomorphic to the composite of those of two arrows has the composite
class.

* `FusionFieldTheory.Extension.homMk_eq_of_iso_comp`: classes from 1-morphisms.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (arr arrFunctor exists_comp_arr_iso)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe w

/-- An arrow whose 1-morphism is isomorphic to a composite has the composite class. -/
theorem homMk_eq_of_iso_comp {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} {a : (X.homSpace x y).Obj}
    {b : (X.homSpace y z).Obj} {c : (X.homSpace x z).Obj}
    (h : Nonempty (arr hX c ≅ arr hX a ≫ arr hX b)) :
    hoCat.homMk c = hoCat.homMk a ≫ hoCat.homMk b := by
  obtain ⟨i⟩ := h
  obtain ⟨d, hd, ⟨j⟩⟩ := exists_comp_arr_iso hX a b
  refine Eq.trans ?_ hd
  exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
    (isCompleteNFoldSegal_homSpace hX x z) ((arrFunctor hX x z).preimageIso (i ≪≫ j)))

end FusionFieldTheory.Extension
