import Canon.CategoryTheory.Bicategory.Monoidal.Notation
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for the monoidal product, unit, associator and symmetry of a monoidal bicategory

The four entries of the quadruple `B.names` are read off as `B.names.1` (the product `⊗`),
`B.names.2.1` (the unit `I`), `B.names.2.2.1` (the associator `a`) and `B.names.2.2.2` (the
symmetry `b`, a function of a symmetric structure over `B`).

* In general: the product of two objects, the source and target of the components of the
  associator and of the symmetry, and the inverse components.
* In the locally discrete bicategory of a symmetric monoidal category `C`: the four pieces of
  structure are the tensor product, the unit object, the associator and the braiding of `C`.
  For the free monoid on two letters the product depends on the order of the factors; for a free
  monoidal category the unit differs from its square; for types with the cartesian product the
  symmetry exchanges the two entries of a pair.
* In the 2-category of categories with the cartesian product: the product of categories, the
  one-object category and the reassociation functor.
-/

namespace CategoryTheory.Bicategory.MonoidalNotationSanity

universe w v u

open CategoryTheory Bicategory MonoidalBicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section General

variable {M : Type u} [Bicategory.{w, v} M] (B : MonoidalBicategory M)

/-- The monoidal product of two objects is the tensor product of the monoidal structure. -/
theorem product_obj (X Y : M) : B.names.1.obj (X, Y) = B.tensorObj X Y :=
  rfl

/-- The monoidal product of two 1-cells is the tensor product of the monoidal structure. -/
theorem product_map {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y') :
    B.names.1.map (f ×ₘ g) = B.tensorHom f g :=
  rfl

/-- The component of the associator at `X, Y, Z` is a 1-cell from `(X ⊗ Y) ⊗ Z` to
`X ⊗ (Y ⊗ Z)`, the component of the associator of the monoidal structure. -/
theorem associator_app (X Y Z : M) :
    (B.names.2.2.1.hom.app ((X, Y), Z) :
        B.names.1.obj (B.names.1.obj (X, Y), Z) ⟶
          B.names.1.obj (X, B.names.1.obj (Y, Z))) =
      B.assocApp X Y Z :=
  rfl

/-- The component of the associator at `X, Y, Z` has an inverse up to invertible 2-cells, the
component of the inverse transformation. -/
theorem associator_app_inv (X Y Z : M) :
    Nonempty (B.names.2.2.1.hom.app ((X, Y), Z) ≫
        B.names.2.2.1.inv.app ((X, Y), Z) ≅
      𝟙 (B.names.1.obj (B.names.1.obj (X, Y), Z))) ∧
    Nonempty (B.names.2.2.1.inv.app ((X, Y), Z) ≫
        B.names.2.2.1.hom.app ((X, Y), Z) ≅
      𝟙 (B.names.1.obj (X, B.names.1.obj (Y, Z)))) :=
  ⟨⟨(B.assocUnitIso X Y Z).symm⟩, ⟨B.assocCounitIso X Y Z⟩⟩

/-- The monoidal unit is cancelled from a product on either side up to equivalence: there are
1-cells `I ⊗ X ⟶ X` and `X ⊗ I ⟶ X` with inverses up to invertible 2-cells. -/
theorem unit_cancel (X : M) :
    (∃ (l : B.names.1.obj (B.names.2.1, X) ⟶ X)
        (l' : X ⟶ B.names.1.obj (B.names.2.1, X)),
        Nonempty (l ≫ l' ≅ 𝟙 _) ∧ Nonempty (l' ≫ l ≅ 𝟙 _)) ∧
      ∃ (r : B.names.1.obj (X, B.names.2.1) ⟶ X)
        (r' : X ⟶ B.names.1.obj (X, B.names.2.1)),
        Nonempty (r ≫ r' ≅ 𝟙 _) ∧ Nonempty (r' ≫ r ≅ 𝟙 _) :=
  ⟨⟨B.tensorUnit.lApp X, B.tensorUnit.leftUnitor.inv.app X,
      ⟨{ hom := B.tensorUnit.leftUnitor.unit.inv.as.app X
         inv := B.tensorUnit.leftUnitor.unit.hom.as.app X
         hom_inv_id := congrArg (fun m => m.as.app X) B.tensorUnit.leftUnitor.unit.inv_hom_id
         inv_hom_id := congrArg (fun m => m.as.app X) B.tensorUnit.leftUnitor.unit.hom_inv_id }⟩,
      ⟨{ hom := B.tensorUnit.leftUnitor.counit.hom.as.app X
         inv := B.tensorUnit.leftUnitor.counit.inv.as.app X
         hom_inv_id := congrArg (fun m => m.as.app X) B.tensorUnit.leftUnitor.counit.hom_inv_id
         inv_hom_id :=
          congrArg (fun m => m.as.app X) B.tensorUnit.leftUnitor.counit.inv_hom_id }⟩⟩,
    ⟨B.tensorUnit.rApp X, B.tensorUnit.rightUnitor.inv.app X,
      ⟨{ hom := B.tensorUnit.rightUnitor.unit.inv.as.app X
         inv := B.tensorUnit.rightUnitor.unit.hom.as.app X
         hom_inv_id := congrArg (fun m => m.as.app X) B.tensorUnit.rightUnitor.unit.inv_hom_id
         inv_hom_id := congrArg (fun m => m.as.app X) B.tensorUnit.rightUnitor.unit.hom_inv_id }⟩,
      ⟨{ hom := B.tensorUnit.rightUnitor.counit.hom.as.app X
         inv := B.tensorUnit.rightUnitor.counit.inv.as.app X
         hom_inv_id := congrArg (fun m => m.as.app X) B.tensorUnit.rightUnitor.counit.hom_inv_id
         inv_hom_id :=
          congrArg (fun m => m.as.app X) B.tensorUnit.rightUnitor.counit.inv_hom_id }⟩⟩⟩

variable (σ : SymmetricMonoidalBicategory B.toTensorAssociator B.pentagonator B.associahedron
  B.tensorUnit B.twoUnitors)

/-- The component of the symmetry at `X, Y` is a 1-cell from `X ⊗ Y` to `Y ⊗ X`, the component
of the braiding. -/
theorem symmetry_app (X Y : M) :
    ((B.names.2.2.2 σ).hom.app (X, Y) :
        B.names.1.obj (X, Y) ⟶ B.names.1.obj (Y, X)) = σ.braiding.bApp X Y :=
  rfl

/-- The composite of two components of the symmetry, `X ⊗ Y ⟶ Y ⊗ X ⟶ X ⊗ Y`, is isomorphic
to the identity: the syllepsis of a symmetric monoidal bicategory. -/
theorem symmetry_app_comp (X Y : M) :
    Nonempty ((B.names.2.2.2 σ).hom.app (X, Y) ≫ (B.names.2.2.2 σ).hom.app (Y, X) ≅
      𝟙 (B.names.1.obj (X, Y))) :=
  ⟨σ.syllepsis.fullTwistIso X Y⟩

end General

section LocallyDiscrete

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- In the locally discrete bicategory of a monoidal category `C` the monoidal product of two
objects is their tensor product in `C`. -/
theorem product_discrete (X Y : C) :
    ((LocallyDiscrete.monoidalBicategory C).names.1.obj (⟨X⟩, ⟨Y⟩)).as = X ⊗ Y :=
  rfl

/-- In the locally discrete bicategory of `C` the monoidal product of two 1-cells is their
tensor product in `C`. -/
theorem product_map_discrete {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((LocallyDiscrete.monoidalBicategory C).names.1.map
      ((⟨f⟩ : LocallyDiscrete.mk X ⟶ ⟨X'⟩) ×ₘ (⟨g⟩ : LocallyDiscrete.mk Y ⟶ ⟨Y'⟩))).as = f ⊗ₘ g :=
  rfl

/-- In the locally discrete bicategory of `C` the monoidal unit is the unit object of `C`. -/
theorem unit_discrete : (LocallyDiscrete.monoidalBicategory C).names.2.1.as = 𝟙_ C :=
  rfl

/-- In the locally discrete bicategory of `C` the components of the associator are the
associators of `C`. -/
theorem associator_discrete (X Y Z : C) :
    ((LocallyDiscrete.monoidalBicategory C).names.2.2.1.hom.app ((⟨X⟩, ⟨Y⟩), ⟨Z⟩)).as =
      (α_ X Y Z).hom :=
  rfl

/-- In the locally discrete bicategory of a symmetric monoidal category `C` the components of
the symmetry are the braidings of `C`. -/
theorem symmetry_discrete [SymmetricCategory C] (X Y : C) :
    (((LocallyDiscrete.monoidalBicategory C).names.2.2.2
      (LocallyDiscrete.symmetricMonoidalBicategory C)).hom.app (⟨X⟩, ⟨Y⟩)).as =
      (β_ X Y).hom :=
  rfl

end LocallyDiscrete

section Values

open MonoidalCategory

/-- For the free monoid on two letters, seen as a discrete monoidal category, the monoidal
product of the letter `true` with the letter `false` is the word `true false`. -/
theorem product_freeMonoid :
    ((LocallyDiscrete.monoidalBicategory (Discrete (FreeMonoid Bool))).names.1.obj
      (⟨⟨FreeMonoid.of true⟩⟩, ⟨⟨FreeMonoid.of false⟩⟩)).as.as =
        FreeMonoid.of true * FreeMonoid.of false :=
  rfl

/-- The two products of the letters `true` and `false` of the free monoid are different words:
the monoidal product depends on the order of its factors. -/
theorem product_freeMonoid_ne :
    FreeMonoid.of true * FreeMonoid.of false ≠ FreeMonoid.of false * FreeMonoid.of true := by
  intro h
  have h' := congrArg FreeMonoid.toList h
  simp at h'

/-- In the free monoidal category on one generator the monoidal unit is the formal unit
object. -/
theorem unit_free :
    (LocallyDiscrete.monoidalBicategory (FreeMonoidalCategory PUnit.{1})).names.2.1.as =
      FreeMonoidalCategory.unit :=
  rfl

/-- In the free monoidal category the product `I ⊗ I` of the monoidal unit with itself is not
the object `I`. -/
theorem product_unit_unit_free :
    (LocallyDiscrete.monoidalBicategory (FreeMonoidalCategory PUnit.{1})).names.1.obj
        ((LocallyDiscrete.monoidalBicategory (FreeMonoidalCategory PUnit.{1})).names.2.1,
          (LocallyDiscrete.monoidalBicategory (FreeMonoidalCategory PUnit.{1})).names.2.1) ≠
      (LocallyDiscrete.monoidalBicategory (FreeMonoidalCategory PUnit.{1})).names.2.1 := by
  intro h
  have h' : FreeMonoidalCategory.tensor (FreeMonoidalCategory.unit (C := PUnit.{1}))
      FreeMonoidalCategory.unit = FreeMonoidalCategory.unit := congrArg LocallyDiscrete.as h
  cases h'

/-- For types with the cartesian product, the component of the symmetry at `X, Y` sends a pair
`(x, y)` to the pair `(y, x)`. -/
theorem symmetry_types (X Y : Type u) (x : X) (y : Y) :
    (((LocallyDiscrete.monoidalBicategory (Type u)).names.2.2.2
      (LocallyDiscrete.symmetricMonoidalBicategory (Type u))).hom.app (⟨X⟩, ⟨Y⟩)).as (x, y) =
        (y, x) :=
  rfl

/-- For types with the cartesian product, the component of the associator at `X, Y, Z` sends
`((x, y), z)` to `(x, (y, z))`. -/
theorem associator_types (X Y Z : Type u) (x : X) (y : Y) (z : Z) :
    ((LocallyDiscrete.monoidalBicategory (Type u)).names.2.2.1.hom.app
      ((⟨X⟩, ⟨Y⟩), ⟨Z⟩)).as ((x, y), z) = (x, (y, z)) :=
  rfl

end Values

section Cartesian

open Cat Cat.Cartesian

/-- The monoidal bicategory of categories with the cartesian product. -/
def catMonoidal : MonoidalBicategory Cat.{u, u} where
  toTensorAssociator := tensorAssociator
  pentagonator := pentagonator
  associahedron := associahedron
  tensorUnit := tensorUnit
  twoUnitors := twoUnitors
  unitPrism₂ := fun _ _ _ => Hom₂.eq_of_isEqToHom _ _
  unitPrism₃ := fun _ _ _ => Hom₂.eq_of_isEqToHom _ _

/-- The monoidal product of two categories is their product category. -/
theorem product_cat (A B : Cat.{u, u}) :
    catMonoidal.names.1.obj (A, B) = Cat.of (A × B) :=
  rfl

/-- The monoidal product of two functors is their product functor. -/
theorem product_map_cat {A A' B B' : Cat.{u, u}} (F : A ⟶ A') (G : B ⟶ B') :
    (catMonoidal.names.1.map (F ×ₘ G)).toFunctor = F.toFunctor.prod G.toFunctor :=
  rfl

/-- The monoidal unit of the cartesian product is the discrete category with one object. -/
theorem unit_cat : catMonoidal.{u}.names.2.1 = Cat.of (Discrete PUnit.{u + 1}) :=
  rfl

/-- The component of the associator of the cartesian product sends an object `((a, b), c)` of
`(A × B) × C` to the object `(a, (b, c))` of `A × (B × C)`. -/
theorem associator_cat (A B C : Cat.{u, u}) (a : A) (b : B) (c : C) :
    (catMonoidal.names.2.2.1.hom.app ((A, B), C)).toFunctor.obj ((a, b), c) =
      (a, (b, c)) :=
  rfl

end Cartesian

end CategoryTheory.Bicategory.MonoidalNotationSanity
