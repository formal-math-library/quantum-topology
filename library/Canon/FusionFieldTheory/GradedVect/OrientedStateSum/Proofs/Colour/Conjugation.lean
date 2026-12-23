/-
Conjugation of endomorphisms by an invertible arrow.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.TensorCat.TC.Presentation.Proofs.ArrowClasses

/-!
# Conjugation by an invertible arrow

In a complete 2-fold Segal space conjugation by an invertible arrow is read in the homotopy
bicategory of its cells, where it is an equivalence of categories of 1-morphisms.

* `FusionFieldTheory.Colour.exists_conjugation`: the equivalence, with its values.
-/

universe u

open CategoryTheory Simplicial Opposite Bicategory

namespace FusionFieldTheory.Colour

open HigherCat NUpleSimplicialSpace Dualizable CobordismLow.DimensionTwo.DualPart
open TensorCat (IsCompositeArrow)

variable {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X) {p q r : X.Obj}

/-- An arrow as a 1-morphism of the homotopy bicategory. -/
noncomputable abbrev arr (a : (X.homSpace p q).Obj) : pt hX p ⟶ pt hX q :=
  (arrFunctor hX p q).obj (hoCat.mk a)

/-- Arrows with one class are isomorphic 1-morphisms. -/
theorem nonempty_arr_iso {a b : (X.homSpace p q).Obj} (h : hoCat.homMk a = hoCat.homMk b) :
    Nonempty (arr hX a ≅ arr hX b) :=
  ⟨(arrFunctor hX p q).mapIso
    (HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (isEquivalentObj_of_homMk_eq hX h)).some⟩

/-- An arrow with the class of a composite is the composite up to isomorphism. -/
theorem nonempty_arr_comp_iso {a : (X.homSpace p q).Obj} {b : (X.homSpace q r).Obj}
    {c : (X.homSpace p r).Obj} (h : hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c) :
    Nonempty (arr hX a ≫ arr hX b ≅ arr hX c) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := (isCompositeArrow_iff_homMk hX).2 h
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj h₁
  obtain ⟨j⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj h₂
  obtain ⟨l⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj h₃
  exact ⟨whiskerRightIso ((arrFunctor hX p q).mapIso i.symm) _ ≪≫
    whiskerLeftIso _ ((arrFunctor hX q r).mapIso j.symm) ≪≫ compIso hX t ≪≫
      (arrFunctor hX p r).mapIso l⟩

include hX in
/-- An invertible arrow `a` gives an equivalence of the categories of endomorphisms of its ends,
which sends an endomorphism to those whose class is its conjugate by `a`. -/
theorem exists_conjugation (a : (X.homSpace p q).Obj) [IsIso (hoCat.homMk a)] :
    ∃ Θ : hoCat (X.homSpace q q) ⥤ hoCat (X.homSpace p p), Θ.IsEquivalence ∧
      ∀ (u : (X.homSpace p p).Obj) (F : (X.homSpace q q).Obj),
        hoCat.homMk u ≫ hoCat.homMk a = hoCat.homMk a ≫ hoCat.homMk F →
          Nonempty (Θ.obj (hoCat.mk F) ≅ hoCat.mk u) := by
  have hS := (isCompleteSegalSpace_zeroSlice hX).1
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hS (inv (hoCat.homMk a))
  have e₁ : Nonempty (arr hX a ≫ arr hX b ≅ 𝟙 (pt hX p)) := by
    obtain ⟨e⟩ := nonempty_arr_comp_iso hX (a := a) (b := b) (c := X.idHom p)
      (by rw [hb, IsIso.hom_inv_id, hoCat.homMk_idHom])
    exact ⟨e ≪≫ arrIdIso hX p⟩
  have e₂ : Nonempty (arr hX b ≫ arr hX a ≅ 𝟙 (pt hX q)) := by
    obtain ⟨e⟩ := nonempty_arr_comp_iso hX (a := b) (b := a) (c := X.idHom q)
      (by rw [hb, IsIso.inv_hom_id, hoCat.homMk_idHom])
    exact ⟨e ≪≫ arrIdIso hX q⟩
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  let K : (pt hX q ⟶ pt hX q) ⥤ (pt hX p ⟶ pt hX p) :=
    (postcompEquivalenceOfIso e₂.symm e₁ (pt hX q)).functor ⋙
      (precompEquivalenceOfIso e₁.symm e₂ (pt hX p)).functor
  refine ⟨arrFunctor hX q q ⋙ K ⋙ (arrFunctor hX p p).inv, inferInstance, fun u F h => ?_⟩
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hS (hoCat.homMk F ≫ hoCat.homMk b)
  obtain ⟨i⟩ := nonempty_arr_comp_iso hX hc.symm
  obtain ⟨j⟩ := nonempty_arr_comp_iso hX (a := a) (b := c) (c := u)
    (by rw [hc, ← Category.assoc, ← h, Category.assoc, hb, IsIso.hom_inv_id, Category.comp_id])
  exact ⟨(arrFunctor hX p p).inv.mapIso (whiskerLeftIso (arr hX a) i ≪≫ j) ≪≫
    ((arrFunctor hX p p).asEquivalence.unitIso.app (hoCat.mk u)).symm⟩

end FusionFieldTheory.Colour
