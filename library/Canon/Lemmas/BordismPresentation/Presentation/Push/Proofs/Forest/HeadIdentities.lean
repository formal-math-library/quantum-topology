/-
The squares of pants, cups and caps at identities.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural

/-!
# Heads at identities

The squares by which pants, cups and caps at the head commute with what follows are the squares
of identities at identities, up to the unit cells of the product.

## Main results

* `Push.Forest.pantsHeadNat_id`, `Push.Forest.cupHeadNat_id`, `Push.Forest.capHeadNat_id`,
  `Push.Forest.tensor_id_idSides`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

/-- A factor in front of a square of identities. -/
theorem tensor_id_idSides {b c : M} (u : b ⟶ c) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.idSides u) =
      BicatSquare.changeSides (tensorId a b).symm (tensorId a c).symm
        (BicatSquare.idSides (tensorHom (𝟙 a) u)) := by
  rw [BicatSquare.id_id, BicatSquare.tensor_idSides]

/-- The elbow square at an identity. -/
theorem elbowExchangeSquare_id {p p' : M} (f : p ⟶ p') (c : M) :
    elbowExchangeSquare f (𝟙 c) =
      BicatSquare.changeSides (tensorId p c).symm (tensorId p' c).symm
        (BicatSquare.idSides (tensorHom f (𝟙 c))) := by
  simp only [elbowExchangeSquare]
  rw [BicatSquare.id_id, BicatSquare.tensor_idSides]

/-- The square of the cup at an identity. -/
theorem cupHeadNat_id (i : unit ⟶ a) (c : M) :
    cupHeadNat i (𝟙 c) =
      BicatSquare.changeSides (Iso.refl _) (tensorId a c).symm
        (BicatSquare.idSides (cupHead i c)) := by
  have hT := isTransformation (B := M)
  simp only [cupHeadNat]
  rw [elbowExchangeSquare_id, hT.leftUnitorNat_id' c, BicatSquare.mate_changeSides,
    BicatSquare.mate_idSides, BicatSquare.paste_changeSides, BicatSquare.paste_idSides]

/-- The square of the cap at an identity. -/
theorem capHeadNat_id (e : a ⟶ unit) (c : M) :
    capHeadNat e (𝟙 c) =
      BicatSquare.changeSides (tensorId a c).symm (Iso.refl _)
        (BicatSquare.idSides (capHead e c)) := by
  have hT := isTransformation (B := M)
  simp only [capHeadNat]
  rw [elbowExchangeSquare_id, hT.leftUnitorNat_id' c, BicatSquare.paste_changeSides,
    BicatSquare.paste_idSides]

/-- The square of the pants at an identity. -/
theorem pantsHeadNat_id (m : tensorObj a a ⟶ a) (c : M) :
    pantsHeadNat m (𝟙 c) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId a c) ≪≫ tensorId a (tensorObj a c)).symm
        (tensorId a c).symm (BicatSquare.idSides (pantsHead m c)) := by
  have hT := isTransformation (B := M)
  have e₁ : associatorInvNat (𝟙 a) (𝟙 a) (𝟙 c) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId a c) ≪≫ tensorId a (tensorObj a c)).symm
        (tensorIso (tensorId a a) (Iso.refl _) ≪≫ tensorId (tensorObj a a) c).symm
        (BicatSquare.idSides (associator a a c).inv) := by
    simp only [associatorInvNat]
    rw [hT.associatorNat_id' a a c, BicatSquare.mate_changeSides, BicatSquare.mate_idSides]
  have e₂ : BicatSquare.tensor
      (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
      (BicatSquare.id (𝟙 c)) =
      BicatSquare.changeSides
        (tensorIso (tensorId a a) (Iso.refl _) ≪≫ tensorId (tensorObj a a) c).symm
        (tensorId a c).symm (BicatSquare.idSides (tensorHom m (𝟙 c))) := by
    have hm : (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm :
        BicatSquare m m _ (𝟙 a)) =
        BicatSquare.changeSides (tensorId a a).symm (Iso.refl _) (BicatSquare.idSides m) := by
      ext
      simp [whiskerLeftIso, whiskerRightIso]
    rw [hm, BicatSquare.id_id c, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 c)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
      BicatSquare.changeSides_changeSides]
    congr 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso, PrelaxFunctor.map₂Iso_hom]
    exact (congrArg (_ ≫ ·) (tensor.map₂_id _)).trans (Category.comp_id _)
  simp only [pantsHeadNat]
  rw [e₁, e₂, BicatSquare.paste_changeSides, BicatSquare.paste_idSides]

end BordismPresentation.Push.Forest
