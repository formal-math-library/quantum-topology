import Canon.CobordismLow.Framed.ArcsComparison
import Canon.Lemmas.CobordismLow.Companions.SheetCells
import Canon.Lemmas.CobordismLow.Companions.Slide

/-!
# Sheets and arcs of framed bordisms

Sheets of length one are trivialised, the arcs over an identity and over a composite are compared
with the identity and with the composite of arcs, and transfers carry structural cells to
structural cells.

## Main definitions

* `CobordismLow.FramedTwoCell.sheetTriv`: the trivialisation of a sheet of length one.
* `CobordismLow.FramedTwoCell.unitCell`, `compCell`: the comparisons of arcs.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

open FramedPoints
open FramedBordism (Relabelling cylinder arcs isArcsOver_arcs isArcsOver_id)

namespace FramedTwoCell

variable {X X' X'' Y Y' Y'' Z Z' : FramedPoints}

section Structural

variable {W W' : FramedPoints} {a : X.Bijection X'} {b : Y.Bijection Y'} {c : Z.Bijection Z'}
  {d : W.Bijection W'} {M : X ⟶ Y} {M' : X' ⟶ Y'} {N : Y ⟶ Z} {N' : Y' ⟶ Z'} {P : Z ⟶ W}
  {P' : Z' ⟶ W'}

/-- Transfer of an associator along glued relabellings. -/
theorem transfer_associator (r : Relabelling a b M M') (s : Relabelling b c N N')
    (u : Relabelling c d P P') :
    transfer ((r.glue s).glue u) (r.glue (s.glue u)) (α_ M N P).hom = (α_ M' N' P').hom :=
  transfer_eqToHom _ _ (M.comp_assoc N P) (M'.comp_assoc N' P')
    (Relabelling.glue_assoc r s u)

/-- Transfer of an inverse associator along glued relabellings. -/
theorem transfer_associator_inv (r : Relabelling a b M M') (s : Relabelling b c N N')
    (u : Relabelling c d P P') :
    transfer (r.glue (s.glue u)) ((r.glue s).glue u) (α_ M N P).inv = (α_ M' N' P').inv :=
  transfer_inv _ _ (transfer_associator r s u)

/-- Transfer of a left unitor. -/
theorem transfer_leftUnitor (r : Relabelling a b M M') :
    transfer ((Relabelling.idPoints a).glue r) r (λ_ M).hom = (λ_ M').hom :=
  transfer_eqToHom _ _ M.id_comp M'.id_comp (Relabelling.idPoints_glue r)

/-- Transfer of a right unitor. -/
theorem transfer_rightUnitor (r : Relabelling a b M M') :
    transfer (r.glue (Relabelling.idPoints b)) r (ρ_ M).hom = (ρ_ M').hom :=
  transfer_eqToHom _ _ M.comp_id M'.comp_id (Relabelling.glue_idPoints r)

/-- Transfer of a composite whose parts have known transfers. -/
theorem transfer_comp_eq {M₁ M₂ : X ⟶ Y} {M₁' M₂' : X' ⟶ Y'} {r : Relabelling a b M M'}
    {r₁ : Relabelling a b M₁ M₁'} {r₂ : Relabelling a b M₂ M₂'} {x : M ⟶ M₁} {y : M₁ ⟶ M₂}
    {x' : M' ⟶ M₁'} {y' : M₁' ⟶ M₂'} (hx : transfer r r₁ x = x') (hy : transfer r₁ r₂ y = y') :
    transfer r r₂ (x ≫ y) = x' ≫ y' :=
  (transfer_comp r r₁ r₂ x y).trans (congr_arg₂ _ hx hy)

end Structural

/-- The sheet of length one as a 1-morphism. -/
abbrev sheetHom (X : FramedPoints) : X ⟶ X :=
  cylinder X 1 zero_le_one

/-- The arcs over a bijection as a 1-morphism. -/
abbrev arcsHom (φ : X.Bijection X') : X ⟶ X' :=
  arcs φ

/-- The sheet of length one, trivialised. -/
def sheetTriv (X : FramedPoints) : sheetHom X ≅ 𝟙 X :=
  shapeIso (sheetHom X) (𝟙 X)
    ((FramedBordism.toSurface_cylinder_eq X zero_le_one le_rfl).trans
      (congrArg FramedBordism.toSurface (FramedBordism.withLength_length _ le_rfl)))

/-- Transfer carries the trivialisation of a sheet to that of the sheet of the images. -/
theorem transfer_sheetTriv (φ : X.Bijection X') :
    transfer (Relabelling.ofPoints φ 1 zero_le_one) (Relabelling.idPoints φ) (sheetTriv X).hom =
      (sheetTriv X').hom :=
  transfer_shapeIso _ _ _ _ fun _ _ ↦ rfl

/-- The sheet of length zero is the identity. -/
def idSheet (X : FramedPoints) :
    Relabelling (.refl X) (.refl X) (cylinder X 0 le_rfl) (𝟙 X) :=
  Relabelling.refl _

/-- The arcs over an identity are isomorphic to the identity. -/
def unitCell (X : FramedPoints) : 𝟙 X ≅ arcsHom (Bijection.refl X) :=
  arcsComparison (isArcsOver_id X) (isArcsOver_arcs _)

/-- The comparison of the identity with arcs as an isomorphism of relabelled sheets. -/
theorem unitCell_eq (X : FramedPoints) :
    unitCell X = sheetCell (idSheet X) (Relabelling.arcs (Bijection.refl X)) :=
  arcsComparison_eq_sheetCell _ _ _ _

/-- The arcs over a composite are isomorphic to the composite of the arcs. -/
def compCell (φ : X.Bijection X') (φ' : X'.Bijection X'') :
    arcsHom φ ≫ arcsHom φ' ≅ arcsHom (φ.trans φ') :=
  arcsComparison (A := arcsHom φ ≫ arcsHom φ') ((isArcsOver_arcs φ).comp (isArcsOver_arcs φ'))
    (isArcsOver_arcs _)

/-- The comparison of a composite of arcs as an isomorphism of relabelled sheets. -/
theorem compCell_eq (φ : X.Bijection X') (φ' : X'.Bijection X'') :
    compCell φ φ' = sheetCell (A := arcsHom φ ≫ arcsHom φ')
      ((Relabelling.arcs φ).compSheet (Relabelling.arcs φ')) (Relabelling.arcs (φ.trans φ')) :=
  arcsComparison_eq_sheetCell _ _ _ _

/-- The trivialisation of two sheets in a row is that of one of them after the isomorphism of
sheets. -/
theorem trivialisedComp_sheetTriv (X : FramedPoints) :
    trivialisedComp (sheetTriv X) (sheetTriv X) = shapeIso
      (sheetHom X ≫ sheetHom X) (sheetHom X)
      (FramedBordism.cylinder_comp_toSurface X zero_le_one zero_le_one) ≪≫ sheetTriv X := by
  rw [trivialisedComp, sheetTriv, shapeIso_whiskerRight rfl]
  rw [show λ_ (sheetHom X) = eqToIso (FramedBordism.id_comp _) from rfl,
    eqToIso_eq_shapeIso]
  exact (((congrArg (_ ≪≫ ·) (shapeIso_trans _ _)).trans (shapeIso_trans _ _))).trans
    (shapeIso_trans _ _).symm

end FramedTwoCell

end CobordismLow
