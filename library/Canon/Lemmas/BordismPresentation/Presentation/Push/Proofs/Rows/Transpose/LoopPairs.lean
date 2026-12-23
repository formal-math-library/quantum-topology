/-
Pairs of one colour read as loops, along squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet.CupPants
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ClosedNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopConj

/-!
# Pairs of one colour along squares

A pair of one colour is a cup acting by the colour, so a square which commutes with the merge of
the colour carries the pair as it carries that cup and the colour.  At the head the cup followed
by pants is a 1-cell on the first factor, so a pair there passes what follows as such a 1-cell.

## Main results

* `Push.Forest.isCompatible_loopPadded`, `Push.Forest.isCompatible_cupPants`.
* `Push.Forest.isCompatible_headPair`: a pair of the newest colour passes as a 1-cell at the head.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m) {q q' : ℕ}

/-- A square which commutes with the merge of a colour carries the pair of the colour as the cup
and the colour. -/
theorem isCompatible_loopPadded (k : unit ⟶ tensorObj a a) {H : slots a q ⟶ slots a q'}
    {c : Fin q} {c' : Fin q'} (e : Carries (act m q c) (act m q' c') H)
    (he : IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
      (BicatSquare.paste (pantsHeadNat m H) e) (merge m α q c) (merge m α q' c')) :
    IsCompatible (pairSquare k e e) (BicatSquare.paste (cupHeadNat (k ≫ m) H) e)
      (loopPadded m α k c) (loopPadded m α k c') :=
  (he.pasteLeft (coevHeadNat k H)).trans
    ((isCompatible_paste_assoc _ _ _).symm.trans ((coevPants_natural m k H).pasteRight e))

/-- A cup followed by pants passes what follows as a 1-cell on the first factor. -/
theorem isCompatible_cupPants (x : unit ⟶ a) {c c' : M} (h : c ⟶ c') :
    IsCompatible
      (BicatSquare.paste (cupHeadNat x (tensorHom (𝟙 a) h)) (pantsHeadNat m h))
      (elbowExchangeSquare (((leftUnitor a).inv ≫ tensorHom x (𝟙 a)) ≫ m) h)
      (cupPants m x c) (cupPants m x c') := by
  have hi : IsCompatible
      (BicatSquare.paste (leftUnitorNat (𝟙 a)).mate
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.idSides x) (BicatSquare.id (𝟙 a)))
          (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))))
      (BicatSquare.idSides (((leftUnitor a).inv ≫ tensorHom x (𝟙 a)) ≫ m))
      (α_ _ _ _).symm (α_ _ _ _).symm := by
    simp only [show (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm) =
        BicatSquare.changeSides (tensorId a a).symm (Iso.refl _) (BicatSquare.idSides m) from
      pantsSquare_eq m, BicatSquare.id_id,
      SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id', mate_changeSides,
      mate_idSides, BicatSquare.tensor_idSides, BicatSquare.paste_changeSides, paste_idSides,
      changeSides_refl]
    exact isCompatible_idSides _
  dsimp only [cupPants, cupHeadNat, pantsHeadNat, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso]
  repeat' first
    | exact isCompatible_elbowComp _ _ _
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorRight _ _ _
      | exact isCompatible_associatorInvNatFirst (BicatSquare.idSides x) _ _
      | exact (leftUnitorInvTensor_natural _ _).symm
      | exact hi.tensor (isCompatible_refl (BicatSquare.id h))
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact isCompatible_paste_id _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The 1-cell on the first factor of a pair of one colour. -/
abbrev torusOf (m : tensorObj a a ⟶ a) (k : unit ⟶ tensorObj a a) : a ⟶ a :=
  ((leftUnitor a).inv ≫ tensorHom (k ≫ m) (𝟙 a)) ≫ m

variable (m) in
/-- A pair of the newest colour as a 1-cell on the first factor. -/
def headPair (k : unit ⟶ tensorObj a a) (q : ℕ) :
    pairAct m k (0 : Fin (q + 1)) 0 ≅ tensorHom (torusOf m k) (𝟙 (slots a q)) :=
  loopPadded m α k 0 ≪≫ cupPants m (k ≫ m) (slots a q)

set_option maxHeartbeats 800000 in
-- The actions of the newest colours unfold to pants.
/-- A pair of the newest colour passes what follows as that 1-cell. -/
theorem isCompatible_headPair (k : unit ⟶ tensorObj a a) (h : slots a q ⟶ slots a q') :
    IsCompatible
      (pairSquare k (c := (0 : Fin (q + 1))) (d := 0) (c' := (0 : Fin (q' + 1))) (d' := 0)
        (pantsHeadNat m h) (pantsHeadNat m h))
      (elbowExchangeSquare (torusOf m k) h)
      (headPair m α k q) (headPair m α k q') := by
  have h₁ := isCompatible_loopPadded (q := q + 1) (q' := q' + 1) α k (c := (0 : Fin (q + 1)))
    (c' := (0 : Fin (q' + 1))) (H := tensorHom (𝟙 a) h) (pantsHeadNat m h)
    (pantsAssoc_natural m α h)
  exact h₁.trans (isCompatible_cupPants (k ≫ m) h)

end BordismPresentation.Push.Forest
