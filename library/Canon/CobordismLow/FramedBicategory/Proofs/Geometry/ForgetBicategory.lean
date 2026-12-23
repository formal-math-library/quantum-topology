import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetUnder

/-!
# Oriented cells under the cells of the bicategory

The oriented bordisms and classes under framed ones are carried by the operations of the framed
bordism bicategory to those of the oriented one: composites, whiskerings, associators and unitors
lie over the same operations. Between any oriented bordisms under two framed ones there is a class
under each framed class.

## Main results

* `CobordismLow.FramedTwoCell.Underlies.exists_cell`: every framed class has one under it.
* `CobordismLow.FramedTwoCell.Underlies.whiskerLeft`: left whiskerings lie over left
  whiskerings, and likewise on the right.
* `CobordismLow.FramedTwoCell.Underlies.associator`: associators lie over associators, as unitors do
  over unitors.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

variable {W X Y Z : FramedPoints} {W' X' Y' Z' : Canon.BordismPoints ℤˣ}

namespace FramedTwoCell.Underlies

/-- Every class has one under it between given oriented bordisms under its ends. -/
theorem exists_cell {M N : X ⟶ Y} {A B : X' ⟶ Y'} (hA : FramedBordism.Underlies M A)
    (hB : FramedBordism.Underlies N B) (η : M ⟶ N) : ∃ θ : A ⟶ B, Underlies η θ := by
  obtain rfl := X.eq_orientedPoints hA.source
  obtain rfl := Y.eq_orientedPoints hA.target
  obtain rfl := hA.eq
  obtain rfl := hB.eq
  exact ⟨_, .oriented η⟩

/-- A whiskering on the left lies over the whiskering on the left. -/
theorem whiskerLeft {L : X ⟶ Y} {G H : Y ⟶ Z} {L' : X' ⟶ Y'} {G' H' : Y' ⟶ Z'} {η : G ⟶ H}
    {θ : G' ⟶ H'} (hL : FramedBordism.Underlies L L') (h : Underlies η θ) :
    Underlies (L ◁ η) (L' ◁ θ) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep η
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerLeft L S
  change Underlies (FramedTwoCell.whiskerLeft L (FramedTwoCell.mk S)) (Canon.TwoCell.hcomp (𝟙 L') θ)
  rw [FramedTwoCell.whiskerLeft_mk hU]
  exact isWhiskerLeft hU hL h

/-- A whiskering on the right lies over the whiskering on the right. -/
theorem whiskerRight {G H : X ⟶ Y} {L : Y ⟶ Z} {G' H' : X' ⟶ Y'} {L' : Y' ⟶ Z'} {η : G ⟶ H}
    {θ : G' ⟶ H'} (h : Underlies η θ) (hL : FramedBordism.Underlies L L') :
    Underlies (η ▷ L) (θ ▷ L') := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep η
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerRight S L
  change Underlies (FramedTwoCell.whiskerRight (FramedTwoCell.mk S) L)
    (Canon.TwoCell.hcomp θ (𝟙 L'))
  rw [FramedTwoCell.whiskerRight_mk hU]
  exact isWhiskerRight hU hL h

/-- An associator lies over the associator. -/
theorem associator {L : W ⟶ X} {M : X ⟶ Y} {N : Y ⟶ Z} {L' : W' ⟶ X'} {M' : X' ⟶ Y'}
    {N' : Y' ⟶ Z'} (hL : FramedBordism.Underlies L L') (hM : FramedBordism.Underlies M M')
    (hN : FramedBordism.Underlies N N') : Underlies (α_ L M N).hom (α_ L' M' N').hom :=
  eqToHom (L.comp_assoc M N) (Canon.MooreBordism.comp_assoc L' M' N') ((hL.comp hM).comp hN)

/-- A left unitor lies over the left unitor. -/
theorem leftUnitor {M : X ⟶ Y} {A : X' ⟶ Y'} (h : FramedBordism.Underlies M A) :
    Underlies (λ_ M).hom (λ_ A).hom :=
  eqToHom M.id_comp (Canon.MooreBordism.id_comp A) ((FramedBordism.Underlies.id h.source).comp h)

/-- A right unitor lies over the right unitor. -/
theorem rightUnitor {M : X ⟶ Y} {A : X' ⟶ Y'} (h : FramedBordism.Underlies M A) :
    Underlies (ρ_ M).hom (ρ_ A).hom :=
  eqToHom M.comp_id (Canon.MooreBordism.comp_id A) (h.comp (FramedBordism.Underlies.id h.target))

end FramedTwoCell.Underlies

end CobordismLow
