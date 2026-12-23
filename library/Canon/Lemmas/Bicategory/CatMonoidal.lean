/-
The cartesian monoidal bicategory of categories.
-/
import Canon.Lemmas.Bicategory.CatCells
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric.UnitLaws
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat

/-!
# The cartesian monoidal bicategory of categories

The bicategory `Cat` of categories, functors and natural transformations is a monoidal
bicategory: the tensor product is the product of categories, the associator is the
reassociation of triples, the unit is the terminal category of Mathlib's cartesian structure on
the category `Cat`, and the unitors are the projections.  The pentagonator and the 2-unitors
are identities, since the composites which they compare are equal functors.

Every 2-cell which enters a coherence axiom has components `eqToHom`, so both sides of each
axiom are equal by `CategoryTheory.CatCartesian.IsEqToHom.ext`.

## Main definitions

* `CategoryTheory.CatCartesian.tensorAssociator`: the product with the reassociation functors
  as an adjoint equivalence of homomorphisms.
* `CategoryTheory.CatCartesian.pentagonator`: the identity pentagonator.
* `CategoryTheory.CatCartesian.tensorUnit`: the terminal category with the projections.
* `CategoryTheory.CatCartesian.twoUnitors`: the identity 2-unitors.
* `CategoryTheory.CatCartesian.monoidalBicategory`: the cartesian monoidal bicategory `Cat`.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

/-! ### The associator -/

/-- The reassociation functors as a strong transformation from `(C × D) × E` to `C × (D × E)`;
they are strictly natural, so the naturality 2-cells are identities. -/
def assocTrans : tensorLeftAssoc tensor.{v, u} ⟶ tensorRightAssoc tensor.{v, u} where
  app X := assocHom X.1.1 X.1.2 X.2
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨⟨x, y⟩, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
        Bicategory.Prod.reassoc] <;>
      simp
  naturality_id := by
    intros; apply Cat.Hom₂.ext; ext ⟨⟨x, y⟩, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
        Bicategory.Prod.reassoc] <;>
      simp
  naturality_comp := by
    intros; apply Cat.Hom₂.ext; ext ⟨⟨x, y⟩, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
        Bicategory.Prod.reassoc] <;>
      simp

/-- The inverse reassociation functors as a strong transformation, with identity naturality
2-cells. -/
def assocInvTrans : tensorRightAssoc tensor.{v, u} ⟶ tensorLeftAssoc tensor.{v, u} where
  app X := assocInvHom X.1.1 X.1.2 X.2
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, ⟨y, z⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
        Bicategory.Prod.reassoc] <;>
      simp
  naturality_id := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, ⟨y, z⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
        Bicategory.Prod.reassoc] <;>
      simp
  naturality_comp := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, ⟨y, z⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
        Bicategory.Prod.reassoc] <;>
      simp

/-- The reassociation functors as an adjoint equivalence of homomorphisms `Cat³ ⥤ᵖ Cat`: they
are inverse to each other on the nose, so the unit and the counit have identity components. -/
def associator :
    Bicategory.Equivalence (tensorLeftAssoc tensor.{v, u}) (tensorRightAssoc tensor.{v, u}) where
  hom := assocTrans
  inv := assocInvTrans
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

/-- The product of categories with the reassociation functors as associator. -/
@[reducible]
def tensorAssociator : TensorAssociator Cat.{v, u} where
  tensor := tensor
  associator := associator

/-! ### The pentagonator -/

/-- The pentagonator of the product of categories: the two reassociations of a fourfold product
are equal functors, and the component is the identity. -/
def pentagonator : Pentagonator tensorAssociator.{v, u} where
  app A B C D := Iso.refl _
  naturality := by
    intro A B C D A' B' C' D' f g h k
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
        | apply IsEqToHom.prodMap₂

set_option maxHeartbeats 4000000 in
-- both sides are pastings of some thirty identity 2-cells
/-- The identity pentagonator of the product of categories satisfies the associahedron
axiom. -/
theorem associahedron : pentagonator.{v, u}.Associahedron := by
  intro A B C D E
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

/-! ### The unit -/

/-- The object of the terminal category. -/
abbrev unitPoint : Cat.chosenTerminal.{v, u} := ⟨⟨⟨⟩⟩⟩

/-- The projection `1 × C ⥤ C` as a 1-cell of `Cat`. -/
abbrev leftUnitHom (C : Cat.{v, u}) : prodObj Cat.chosenTerminal.{v, u} C ⟶ C :=
  (CategoryTheory.Prod.snd _ _).toCatHom

/-- The inclusion `C ⥤ 1 × C` as a 1-cell of `Cat`. -/
abbrev leftUnitInvHom (C : Cat.{v, u}) : C ⟶ prodObj Cat.chosenTerminal.{v, u} C :=
  (CategoryTheory.Prod.sectR unitPoint.{v, u} C).toCatHom

/-- The projection `C × 1 ⥤ C` as a 1-cell of `Cat`. -/
abbrev rightUnitHom (C : Cat.{v, u}) : prodObj C Cat.chosenTerminal.{v, u} ⟶ C :=
  (CategoryTheory.Prod.fst _ _).toCatHom

/-- The inclusion `C ⥤ C × 1` as a 1-cell of `Cat`. -/
abbrev rightUnitInvHom (C : Cat.{v, u}) : C ⟶ prodObj C Cat.chosenTerminal.{v, u} :=
  (CategoryTheory.Prod.sectL C unitPoint.{v, u}).toCatHom

/-- The projections `1 × C ⥤ C` as a strong transformation, with identity naturality
2-cells. -/
def leftUnitTrans :
    (Bicategory.Prod.sectR Cat.chosenTerminal.{v, u} Cat.{v, u}).toPseudofunctor.comp tensor ⟶
      Pseudofunctor.id Cat.{v, u} where
  app X := leftUnitHom X
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩
    dsimp [tensor, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, Bicategory.Prod.sectR]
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

/-- The inclusions `C ⥤ 1 × C` as a strong transformation, with identity naturality
2-cells. -/
def leftUnitInvTrans :
    Pseudofunctor.id Cat.{v, u} ⟶
      (Bicategory.Prod.sectR Cat.chosenTerminal.{v, u} Cat.{v, u}).toPseudofunctor.comp tensor where
  app X := leftUnitInvHom X
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext x
    refine Prod.ext ?_ ?_ <;>
    dsimp [tensor, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, Bicategory.Prod.sectR]
    simp
  naturality_id := by
    intro A
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
  naturality_comp := by
    intro A B C f g
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-- The projections `C × 1 ⥤ C` as a strong transformation, with identity naturality
2-cells. -/
def rightUnitTrans :
    (Bicategory.Prod.sectL Cat.{v, u} Cat.chosenTerminal.{v, u}).toPseudofunctor.comp tensor ⟶
      Pseudofunctor.id Cat.{v, u} where
  app X := rightUnitHom X
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩
    dsimp [tensor, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, Bicategory.Prod.sectL]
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

/-- The inclusions `C ⥤ C × 1` as a strong transformation, with identity naturality
2-cells. -/
def rightUnitInvTrans :
    Pseudofunctor.id Cat.{v, u} ⟶
      (Bicategory.Prod.sectL Cat.{v, u} Cat.chosenTerminal.{v, u}).toPseudofunctor.comp tensor where
  app X := rightUnitInvHom X
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext x
    refine Prod.ext ?_ ?_ <;>
    dsimp [tensor, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, Bicategory.Prod.sectL]
    simp
  naturality_id := by
    intro A
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
  naturality_comp := by
    intro A B C f g
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-- The projections `1 × C ⥤ C` as an adjoint equivalence of homomorphisms: the inclusions are
inverse to them on the nose, so the unit and the counit have identity components. -/
def leftUnitor :
    Bicategory.Equivalence
      ((Bicategory.Prod.sectR Cat.chosenTerminal.{v, u} Cat.{v, u}).toPseudofunctor.comp tensor)
      (Pseudofunctor.id Cat.{v, u}) where
  hom := leftUnitTrans
  inv := leftUnitInvTrans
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

/-- The projections `C × 1 ⥤ C` as an adjoint equivalence of homomorphisms: the inclusions are
inverse to them on the nose, so the unit and the counit have identity components. -/
def rightUnitor :
    Bicategory.Equivalence
      ((Bicategory.Prod.sectL Cat.{v, u} Cat.chosenTerminal.{v, u}).toPseudofunctor.comp tensor)
      (Pseudofunctor.id Cat.{v, u}) where
  hom := rightUnitTrans
  inv := rightUnitInvTrans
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

/-- The terminal category as the unit of the product of categories, with the projections as
unitors. -/
@[reducible]
def tensorUnit : TensorUnit tensorAssociator.{v, u} where
  unit := Cat.chosenTerminal
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-! ### The 2-unitors and the unit axioms -/

/-- The 2-unitors of the product of categories: the composites which they compare are equal
functors, and the components are identities. -/
def twoUnitors : TwoUnitors tensorUnit.{v, u} :=
  TwoUnitors.ofInverse
    (leftApp := fun A B => Iso.refl _)
    (left_naturality := by
      intro A B A' B' f g
      refine IsEqToHom.ext ?_ ?_ <;>
        repeat' first
          | exact isEqToHom_id _
          | apply IsEqToHom.comp
          | apply IsEqToHom.whiskerLeft
          | apply IsEqToHom.whiskerRight
          | apply IsEqToHom.prodMap₂)
    (middleApp := fun A B => Iso.refl _)
    (middle_naturality := by
      intro A B A' B' f g
      refine IsEqToHom.ext ?_ ?_ <;>
        repeat' first
          | exact isEqToHom_id _
          | apply IsEqToHom.comp
          | apply IsEqToHom.whiskerLeft
          | apply IsEqToHom.whiskerRight
          | apply IsEqToHom.prodMap₂)
    (rightApp := fun A B => Iso.refl _)
    (right_naturality := by
      intro A B A' B' f g
      refine IsEqToHom.ext ?_ ?_ <;>
        repeat' first
          | exact isEqToHom_id _
          | apply IsEqToHom.comp
          | apply IsEqToHom.whiskerLeft
          | apply IsEqToHom.whiskerRight
          | apply IsEqToHom.prodMap₂)

set_option maxHeartbeats 4000000 in
-- both sides are pastings of identity 2-cells
/-- The identity 2-unitors and the identity pentagonator satisfy the unit axiom (SM2.i). -/
theorem unitPrism₂ : twoUnitors.{v, u}.UnitPrism₂ pentagonator := by
  intro A C D
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- both sides are pastings of identity 2-cells
/-- The identity 2-unitors and the identity pentagonator satisfy the unit axiom (SM2.ii). -/
theorem unitPrism₃ : twoUnitors.{v, u}.UnitPrism₃ pentagonator := by
  intro A A' D
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

/-- The identity 2-unitors and the identity pentagonator satisfy the unit axioms. -/
instance : Supplements.MonoidalUnitLaws twoUnitors.{v, u} twoUnitors pentagonator :=
  ⟨rfl, unitPrism₂, unitPrism₃⟩

/-! ### The monoidal bicategory -/

/-- The cartesian monoidal bicategory of categories: the product of categories with the
terminal category as unit. -/
@[reducible]
def monoidalBicategory : MonoidalBicategory Cat.{v, u} where
  toTensorAssociator := tensorAssociator
  pentagonator := pentagonator
  associahedron := associahedron
  tensorUnit := tensorUnit
  twoUnitors := twoUnitors
  unitPrism₂ := unitPrism₂
  unitPrism₃ := unitPrism₃

end CategoryTheory.CatCartesian
