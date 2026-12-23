/-
The square of a category as a monoidal homomorphism of the cartesian monoidal bicategory of
categories.
-/
import Canon.Lemmas.Bicategory.CatMonoidal
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# The square homomorphism of the bicategory of categories

The assignment `C ↦ C × C` is a homomorphism of the bicategory `Cat`, and it is monoidal for
the product of categories: the tensor comparison `χ` is the exchange of the middle factors
`(C × C) × (D × D) ⥤ (C × D) × (C × D)`, which is not an identity 1-cell, and the unit
comparison `ι` is the diagonal `1 ⥤ 1 × 1`.  The exchange commutes strictly with the
reassociations and with the projections, so the cells `ω`, `γ`, `δ` are identities and the
axioms (HTA1), (HTA2) compare pastings of identity 2-cells.

## Main definitions

* `CategoryTheory.CatCartesian.square`: the homomorphism `C ↦ C × C` of `Cat`.
* `CategoryTheory.CatCartesian.squareChi`: the exchange of the middle factors as an adjoint
  equivalence of homomorphisms.
* `CategoryTheory.CatCartesian.squareHom`: the square as monoidal homomorphism data.

The axioms (HTA1) and (HTA2) for these data are proved in
`Canon.Lemmas.Bicategory.CatSquareAxioms`.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

/-- The square of a category as a homomorphism `Cat ⥤ᵖ Cat`: a category `C` goes to `C × C`, a
functor `F` to `F × F` and a natural transformation to its product with itself.  It preserves
identities and composites of functors strictly. -/
@[reducible]
def square : Cat.{v, u} ⥤ᵖ Cat.{v, u} where
  obj X := prodObj X X
  map f := prodMap f f
  map₂ η := prodMap₂ η η
  mapId X := Iso.refl _
  mapComp f g := Iso.refl _
  map₂_id := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_comp := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_whisker_left := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_whisker_right := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_associator := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_left_unitor := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_right_unitor := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp

/-- The exchange of the two middle factors of a fourfold product, the functor
`(C × C') × (D × D') ⥤ (C × D) × (C' × D')`. -/
@[simps]
def middleFour (C C' D D' : Type u) [Category.{v} C] [Category.{v} C'] [Category.{v} D]
    [Category.{v} D'] : (C × C') × (D × D') ⥤ (C × D) × (C' × D') where
  obj p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  map f := ((f.1.1, f.2.1), (f.1.2, f.2.2))

/-- The exchange of the middle factors `(C × C) × (D × D) ⥤ (C × D) × (C × D)` as a 1-cell of
`Cat`. -/
abbrev middleFourHom (C D : Cat.{v, u}) :
    prodObj (prodObj C C) (prodObj D D) ⟶ prodObj (prodObj C D) (prodObj C D) :=
  (middleFour C C D D).toCatHom

/-- The inverse exchange `(C × D) × (C × D) ⥤ (C × C) × (D × D)` as a 1-cell of `Cat`. -/
abbrev middleFourInvHom (C D : Cat.{v, u}) :
    prodObj (prodObj C D) (prodObj C D) ⟶ prodObj (prodObj C C) (prodObj D D) :=
  (middleFour C D C D).toCatHom

/-- The exchanges of the middle factors as a strong transformation from `(C × C) × (D × D)` to
`(C × D) × (C × D)`; they are strictly natural, so the naturality 2-cells are identities. -/
def middleFourTrans :
    (square.{v, u}.prod square.{v, u}).comp tensor.{v, u} ⟶ tensor.{v, u}.comp square.{v, u} where
  app X := middleFourHom X.1 X.2
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨⟨x, x'⟩, ⟨y, y'⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      dsimp [tensor, square, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp] <;>
      simp
  naturality_id := by
    intro A
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
  naturality_comp := by
    intro A B C f g
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-- The inverse exchanges as a strong transformation, with identity naturality 2-cells. -/
def middleFourInvTrans :
    tensor.{v, u}.comp square.{v, u} ⟶ (square.{v, u}.prod square.{v, u}).comp tensor.{v, u} where
  app X := middleFourInvHom X.1 X.2
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      dsimp [tensor, square, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp] <;>
      simp
  naturality_id := by
    intro A
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
  naturality_comp := by
    intro A B C f g
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-- The exchanges of the middle factors as an adjoint equivalence of homomorphisms
`Cat × Cat ⥤ᵖ Cat`: the tensor comparison `χ` of the square.  The two exchanges are inverse to
each other on the nose, so the unit and the counit have identity components. -/
def squareChi :
    Bicategory.Equivalence ((square.{v, u}.prod square.{v, u}).comp tensor.{v, u})
      (tensor.{v, u}.comp square.{v, u}) where
  hom := middleFourTrans
  inv := middleFourInvTrans
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
      intros
      refine IsEqToHom.ext ?_ ?_ <;>
        repeat' first
          | exact isEqToHom_id _
          | apply IsEqToHom.comp
          | apply IsEqToHom.whiskerLeft
          | apply IsEqToHom.whiskerRight)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
      intros
      refine IsEqToHom.ext ?_ ?_ <;>
        repeat' first
          | exact isEqToHom_id _
          | apply IsEqToHom.comp
          | apply IsEqToHom.whiskerLeft
          | apply IsEqToHom.whiskerRight)
  left_triangle := by
      apply Iso.ext
      refine Pseudofunctor.StrongTrans.homCategory.ext fun X => ?_
      refine IsEqToHom.ext ?_ ?_ <;>
        repeat' first
          | exact isEqToHom_id _
          | apply IsEqToHom.comp

/-- The diagonal `1 ⥤ 1 × 1` of the terminal category as an adjoint equivalence of `Cat`: the
unit comparison `ι` of the square.  Its inverse is a projection, and the unit and the counit
are identities. -/
def squareIota :
    Bicategory.Equivalence Cat.chosenTerminal.{v, u}
      (prodObj Cat.chosenTerminal.{v, u} Cat.chosenTerminal.{v, u}) where
  hom := leftUnitInvHom Cat.chosenTerminal
  inv := leftUnitHom Cat.chosenTerminal
  unit := Iso.refl _
  counit := Iso.refl _
  left_triangle := by
    apply Iso.ext
    refine IsEqToHom.ext ?_ ?_ <;> exact isEqToHom_id _

set_option maxHeartbeats 4000000 in
-- the three modification laws compare pastings of identity 2-cells
/-- The square as monoidal homomorphism data of the cartesian monoidal bicategory of
categories: the tensor comparison `χ` is the exchange of the middle factors, the unit comparison
`ι` is the diagonal of the terminal category, and the cells `ω`, `γ`, `δ` are identities, since
the composites which they compare are equal functors. -/
def squareHom : MonoidalHomomorphismData monoidalBicategory.{v, u}.tensorUnit
    monoidalBicategory.{v, u}.tensorUnit where
  toPseudofunctor := square
  χ := squareChi
  ι := squareIota
  ω A B C := Iso.refl _
  ω_naturality := by
    intro A B C A' B' C' f g h
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
        | apply IsEqToHom.prodMap₂
  γ A := Iso.refl _
  γ_naturality := by
    intro A A' f
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
        | apply IsEqToHom.prodMap₂
  δ A := Iso.refl _
  δ_naturality := by
    intro A A' f
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
        | apply IsEqToHom.prodMap₂

end CategoryTheory.CatCartesian
