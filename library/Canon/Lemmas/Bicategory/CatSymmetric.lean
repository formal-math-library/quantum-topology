/-
The cartesian symmetric monoidal bicategory of categories.
-/
import Canon.Lemmas.Bicategory.CatMonoidal
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# The cartesian symmetric monoidal bicategory of categories

The cartesian monoidal bicategory `Cat` is symmetric: the braiding is the exchange of the two
factors of a product of categories, which is its own inverse, and the hexagonators and the
syllepsis are identities, since the composites which they compare are equal functors.  Every
2-cell which enters an axiom has components `eqToHom`, so both sides of each axiom are equal by
`CategoryTheory.CatCartesian.IsEqToHom.ext`.

## Main definitions

* `CategoryTheory.CatCartesian.braiding`: the exchange of the factors as an adjoint equivalence.
* `CategoryTheory.CatCartesian.hexagonators`, `CategoryTheory.CatCartesian.syllepsis`: the
  identity hexagonators and the identity syllepsis.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

/-- The exchange functor `C × D ⥤ D × C` as a 1-cell of `Cat`. -/
abbrev swapHom (C D : Cat.{v, u}) : prodObj C D ⟶ prodObj D C :=
  (CategoryTheory.Prod.swap C D).toCatHom

/-- The exchange functors as a strong transformation from the product to the product of the
exchanged pair, with identity naturality 2-cells. -/
def swapTrans :
    tensor.{v, u} ⟶ (Bicategory.Prod.swap Cat.{v, u} Cat.{v, u}).toPseudofunctor.comp tensor where
  app X := swapHom X.1 X.2
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩
    refine Prod.ext ?_ ?_ <;>
    dsimp [tensor, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, Bicategory.Prod.swap] <;>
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

/-- The exchange functors back, as a strong transformation with identity naturality 2-cells. -/
def swapInvTrans :
    (Bicategory.Prod.swap Cat.{v, u} Cat.{v, u}).toPseudofunctor.comp tensor ⟶ tensor.{v, u} where
  app X := swapHom X.2 X.1
  naturality f := Iso.refl _
  naturality_naturality := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩
    refine Prod.ext ?_ ?_ <;>
    dsimp [tensor, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, Bicategory.Prod.swap] <;>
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

/-- The exchange of the two factors as a braiding of the product of categories: an adjoint
equivalence of homomorphisms, the exchange functors being inverse to each other on the nose. -/
def braiding :
    Braiding tensorAssociator.{v, u} where
  hom := swapTrans
  inv := swapInvTrans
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

/-- The hexagonators of the exchange: the two composites of each hexagon are equal functors,
and the components are identities. -/
def hexagonators : Hexagonators braiding.{v, u} where
  hexR A B C := Iso.refl _
  hexR_naturality := by
    intro A B C A' B' C' f g h
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
        | apply IsEqToHom.prodMap₂
  hexS A B C := Iso.refl _
  hexS_naturality := by
    intro A B C A' B' C' f g h
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
        | apply IsEqToHom.prodMap₂

/-- The syllepsis of the exchange: the exchange functor is its own inverse, and the components
are identities. -/
def syllepsis : Syllepsis braiding.{v, u} where
  app A B := Iso.refl _
  naturality := by
    intro A B A' B' f g
    refine IsEqToHom.ext ?_ ?_ <;>
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-! ### The axioms -/

set_option maxHeartbeats 4000000 in
-- both sides are pastings of identity 2-cells
/-- The hexagonators and the pentagonator of the cartesian product on `Cat` satisfy the axiom
`ShuffleOneThree`. -/
theorem shuffleOneThree : hexagonators.{v, u}.ShuffleOneThree pentagonator := by
  intro A B C D
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- both sides are pastings of identity 2-cells
/-- The hexagonators of the cartesian product on `Cat` satisfy the axiom `BreenPolytope`. -/
theorem breenPolytope : hexagonators.{v, u}.BreenPolytope := by
  intro A B C
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- both sides are pastings of identity 2-cells
/-- The syllepsis and the hexagonators of the cartesian product on `Cat` satisfy the axiom
`CompatR`. -/
theorem compatR : syllepsis.{v, u}.CompatR hexagonators := by
  intro A B C
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- both sides are pastings of identity 2-cells
/-- The syllepsis and the hexagonators of the cartesian product on `Cat` satisfy the axiom
`CompatS`. -/
theorem compatS : syllepsis.{v, u}.CompatS hexagonators := by
  intro A B C
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- both sides are pastings of identity 2-cells
/-- The syllepsis of the cartesian product on `Cat` satisfies the axiom `Symmetric`. -/
theorem symmetric : syllepsis.{v, u}.Symmetric := by
  intro A B
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

end CategoryTheory.CatCartesian
