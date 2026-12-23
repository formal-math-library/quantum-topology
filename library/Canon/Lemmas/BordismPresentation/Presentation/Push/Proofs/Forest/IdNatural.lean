/-
The identity of the colours is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities

/-!
# The identity map of colours is natural

The squares by which the identity of the slots carries the actions are squares of identities, so
they commute with every cell of colours.

## Main results

* `Push.Forest.ColourMap.isBraidNatural_id`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}

/-- A factor in front of the square of an identity carrying an action. -/
theorem tensor_carriesId (p : tensorObj a X ⟶ X) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Carries.id p) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId a X) ≪≫ tensorId a (tensorObj a X)).symm
        (tensorId a X).symm (BicatSquare.idSides (tensorHom (𝟙 a) p)) := by
  conv_lhs => rw [← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a)),
    show Carries.id p = BicatSquare.changeSides (tensorId a X).symm (Iso.refl _)
      (BicatSquare.idSides p) from rfl, BicatSquare.tensor_changeSides, tensor_id_idSides,
    BicatSquare.changeSides_changeSides]
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_refl, Iso.refl_hom, Category.comp_id]

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a} (β : m ≅ braiding a a ≫ m)
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)

/-- The identity of the colours is natural and merges none. -/
theorem ColourMap.isBraidNatural_id (q : ℕ) :
    (ColourMap.id (m := m) q).IsBraidNatural i β α l where
  merge c := by
    simp only [ColourMap.id, id_eq]
    rw [tensor_carriesId, pantsHeadNat_id, BicatSquare.paste_changeSides,
      BicatSquare.paste_changeSides, BicatSquare.paste_idSides, BicatSquare.paste_idSides]
    exact (isCompatible_idSides _).changeSides _ _
  absorb c := by
    simp only [ColourMap.id, id_eq]
    rw [cupHeadNat_id, BicatSquare.paste_changeSides, BicatSquare.paste_idSides,
      BicatSquare.id_id, BicatSquare.changeSides_refl]
    exact isCompatible_idSides _
  pass c d h h' := by
    simp only [ColourMap.id, id_eq]
    have hs : ∀ p : tensorObj a (slots a q) ⟶ slots a q,
        (Carries.id p).shift = BicatSquare.changeSides
          (tensorIso (Iso.refl _) (tensorId a (slots a q)) ≪≫
            tensorId a (tensorObj a (slots a q))).symm
          (tensorId a (slots a q)).symm (BicatSquare.idSides (shift p)) := fun p => by
      simp only [Carries.shift]
      rw [tensor_carriesId, swapHeadNat_id, BicatSquare.paste_changeSides,
        BicatSquare.paste_idSides]
    rw [tensor_carriesId, hs, BicatSquare.paste_changeSides,
      BicatSquare.paste_changeSides, BicatSquare.paste_idSides, BicatSquare.paste_idSides]
    exact (isCompatible_idSides _).changeSides _ _
  collide c d h e := absurd e h

end BordismPresentation.Push.Forest
