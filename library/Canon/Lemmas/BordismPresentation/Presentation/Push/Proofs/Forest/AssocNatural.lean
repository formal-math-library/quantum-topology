/-
The associativity of pants at the head is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitCubes

/-!
# The associativity of pants is natural

The pentagonator on inverse associators is natural, and with it the cell by which the pants at the
head are associative is natural in what follows them.

## Main results

* `Push.Forest.pentagonatorInv_natural`, `Push.Forest.pantsAssoc_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory BicategoricalCoherence
  BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' d d' : M}

/-- The pentagonator on the inverse associators is natural. -/
theorem pentagonatorInv_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d') :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (associatorInvNat g h k))
        (BicatSquare.paste (associatorInvNat f (tensorHom g h) k)
          (BicatSquare.tensor (associatorInvNat f g h) (BicatSquare.id k))))
      (BicatSquare.paste (associatorInvNat f g (tensorHom h k))
        (associatorInvNat (tensorHom f g) h k))
      (pentagonatorInv a b c d) (pentagonatorInv a' b' c' d') := by
  refine isCompatible_isoInv (isModification.pentagonator_natural f g h k) ?_ ?_
  · dsimp only [WeakInverse.comp₃, WeakInverse.comp, WeakInverse.ofEquivalence]
    repeat' first
      | with_reducible first
        | apply IsCompatible.pasteLeft
        | apply IsCompatible.pasteRight
        | exact isCompatible_mate_paste _
        | exact isCompatible_mate_paste_tensorRight _ _
        | exact (isCompatible_compTensorLeft _ _ _).trans
            (((isCompatible_refl _).tensor (isCompatible_mate_paste _)).trans
              (isCompatible_tensor_id _ _))
        | exact isCompatible_id_paste _
        | exact isCompatible_paste_id _
        | apply IsCompatible.trans
      | exact isCompatible_paste_assoc _ _ _
      | exact (isCompatible_paste_assoc _ _ _).symm
  · exact isCompatible_comp_unit (isCompatible_paste_mate _).symm (isCompatible_paste_mate _).symm

/-- The square of identities on a 1-morphism from a product of two factors. -/
abbrev pantsSquare {p q r : M} (m : tensorObj p q ⟶ r) :
    BicatSquare m m (tensorHom (𝟙 p) (𝟙 q)) (𝟙 r) :=
  whiskerRightIso (tensorId p q) m ≪≫ λ_ m ≪≫ (ρ_ m).symm

/-- The square of identities is an identity square with changed sides. -/
theorem pantsSquare_eq {p q r : M} (m : tensorObj p q ⟶ r) :
    pantsSquare m =
      BicatSquare.changeSides (tensorId p q).symm (Iso.refl _) (BicatSquare.idSides m) := by
  ext; simp

/-- The square of the inverse associator in the first variable commutes with a square there. -/
theorem isCompatible_associatorInvNatFirst {x y x' y' : M} {u : x ⟶ y} {v : x' ⟶ y'}
    {p : x ⟶ x'} {p' : y ⟶ y'} (s : BicatSquare u v p p') (g : b ⟶ b') (h : c ⟶ c') :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor s (BicatSquare.id (tensorHom g h)))
        (associatorInvNat p' g h))
      (BicatSquare.paste (associatorInvNat p g h)
        (BicatSquare.tensor (BicatSquare.tensor s (BicatSquare.id g)) (BicatSquare.id h)))
      (associatorInvNatFirst u b c) (associatorInvNatFirst v b' c') := by
  have e : ∀ {p q r t : M} (l : p ⟶ q),
      (associatorInvNatFirst l r t : BicatSquare (associator p r t).inv
        (associator q r t).inv _ _) =
        BicatSquare.changeSides (tensorIso (Iso.refl l) (tensorId r t)) (Iso.refl _)
          (associatorInvNat l (𝟙 r) (𝟙 t)) := fun l => by ext; simp
  rw [e u, e v]
  exact (isCompatible_associatorInvNat_squares s (BicatSquare.id g) (BicatSquare.id h)).changeFaces
    ((BicatSquare.isCompatible_refl s).tensor (BicatSquare.isCompatible_tensor_id g h))
    (BicatSquare.isCompatible_refl _)

variable (m : tensorObj a a ⟶ a)
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- An associativity cell commutes with the squares of identities. -/
theorem isCompatible_assoc_pantsSquare :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (pantsSquare m) (BicatSquare.id (𝟙 a)))
        (pantsSquare m))
      (BicatSquare.paste (associatorNat (𝟙 a) (𝟙 a) (𝟙 a))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSquare m))
          (pantsSquare m)))
      α α := by
  simp only [pantsSquare_eq, BicatSquare.id_id,
    SymmetricMonoidalBicategory.isTransformation.associatorNat_id']
  rw [← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 a))]
  simp only [BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
    BicatSquare.changeSides_changeSides, Iso.trans_symm, tensorIso_symm, Iso.refl_symm,
    tensorIso_refl, Iso.trans_refl, BicatSquare.paste_changeSides, BicatSquare.paste_idSides]

  exact BicatSquare.isCompatible_changeSides_idSides _

variable {X Y : M} (F : X ⟶ Y)

/-- The associativity of pants at the head is natural in what follows them. -/
theorem pantsAssoc_natural :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsHeadNat m F))
        (pantsHeadNat m F))
      (BicatSquare.paste (pantsHeadNat m (tensorHom (𝟙 a) F)) (pantsHeadNat m F))
      (pantsAssoc α X) (pantsAssoc α Y) := by
  refine IsCompatible.symm ?_
  dsimp only [pantsAssoc, pantsHeadNat, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | exact isCompatible_compTensorRight _ _ _
      | exact (isCompatible_comp₃TensorRight _ _ _ _).symm
      | exact isCompatible_associatorInvNatFirst (pantsSquare m) _ _
      | exact (isCompatible_associatorInvNat_squares _ _ _).symm
      | exact (pentagonatorInv_natural _ _ _ _).symm
      | exact isCompatible_mate_paste_tensorRight _ _
      | exact (isCompatible_assoc_pantsSquare m α).tensor (isCompatible_refl _)
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact isCompatible_paste_id _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

end BordismPresentation.Push.Forest
