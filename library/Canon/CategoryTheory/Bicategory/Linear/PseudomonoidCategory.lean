/-
The braided monoidal category made of an object of `LinCat^ss_k` by the cells of a braided
pseudomonoid.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.TensorCat.Ribbon

/-!
# The braided monoidal category of a braided pseudomonoid of linear categories

In the symmetric monoidal bicategory of finite semisimple `k`-linear categories with the Deligne
product, the cells of a braided pseudomonoid on an object `A` make a braided monoidal category
of the category `A`: the tensor product of two objects is `m (x ⊠ y)`, the unit object is the
value of `e : 1 → A` on the generator of the unit category, and the associativity, unit and
braiding isomorphisms are the components of the 2-cells at the objects `x ⊠ y`, read through
the identifications of the structure 1-cells on these objects.

This file does not build that structure on `A`.  It defines its isomorphisms and the relation
which says that an equivalence from a given braided monoidal `k`-linear category to `A` is
braided monoidal for them.  For the cells which are the image of a balanced pseudomonoid under
a symmetric monoidal homomorphism, it defines the relation which says that a braided monoidal
`k`-linear category with a twist is the category so obtained.

## Main definitions

For `V : FinSemisimpleLinCat.DeligneSymMonBicat k`, an object `A`, 1-cells `m : A ⊗ A → A` and
`e : 1 → A`:

* `V.mulObj m x y`, `V.mulHom m f g`: the product `m (x ⊠ y)` of objects and of morphisms.
* `V.assocObj m α`, `V.leftUnitObj m e l`, `V.rightUnitObj m e r`, `V.braidObj m c`: the
  isomorphisms given by 2-cells `α`, `l`, `r`, `c`.
* `V.IsBraidedEquivalenceOf m e α l r c E`: the equivalence `E : C ≌ A` is a `k`-linear braided
  monoidal equivalence for these products and isomorphisms.

For a symmetric monoidal homomorphism `Z` to `LinCat^ss_k` and a balanced pseudomonoid `P` of
its source:

* `V.IsBalancedCategoryOfImage Z P C θ`: the braided monoidal `k`-linear category `C` with the
  twist `θ`, a balanced braided monoidal category, is the one which the image of `P` under `Z`
  makes of the category `Z A`.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k}
  (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)

/-- The product `m (x ⊠ y)` of two objects of `A` under a 1-cell `m : A ⊗ A → A`. -/
abbrev mulObj (x y : A) : A := m.functor.obj (V.box.pure x y)

/-- The product `m (f ⊠ g)` of two morphisms of `A` under a 1-cell `m : A ⊗ A → A`. -/
abbrev mulHom {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    V.mulObj m x y ⟶ V.mulObj m x' y' :=
  m.functor.map ((V.box.box A A).map (f ×ₘ g))

/-- The associativity isomorphism `m (m (x ⊠ y) ⊠ z) ≅ m (x ⊠ m (y ⊠ z))` given by a 2-cell
`α : (m ⊗ 1) ≫ m ≅ a ≫ (1 ⊗ m) ≫ m`: the component of `α` at `(x ⊠ y) ⊠ z`, between the
identifications `(m ⊗ 1)((x ⊠ y) ⊠ z) ≅ m (x ⊠ y) ⊠ z`, `a ((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)` and
`(1 ⊗ m)(x ⊠ (y ⊠ z)) ≅ x ⊠ m (y ⊠ z)`. -/
def assocObj
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m) (x y z : A) :
    V.mulObj m (V.mulObj m x y) z ≅ V.mulObj m x (V.mulObj m y z) :=
  m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z).symm ≪≫
    appIso α (V.box.pure (V.box.pure x y) z) ≪≫
    m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
      V.box.mapPure (𝟙 A) m x (V.box.pure y z))

/-- The left unit isomorphism `m (e 1 ⊠ x) ≅ x` given by a 2-cell `l : (e ⊗ 1) ≫ m ≅ l_A`, where
`1` is the generator of the unit category: the component of `l` at `1 ⊠ x`, between the
identifications `(e ⊗ 1)(1 ⊠ x) ≅ e 1 ⊠ x` and `l_A (1 ⊠ x) ≅ x`. -/
def leftUnitObj (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A) (x : A) :
    V.mulObj m (e.functor.obj V.unitObj) x ≅ x :=
  m.functor.mapIso (V.box.mapPure e (𝟙 A) V.unitObj x).symm ≪≫
    appIso l (V.box.pure V.unitObj x) ≪≫ V.leftPure x

/-- The right unit isomorphism `m (x ⊠ e 1) ≅ x` given by a 2-cell `r : (1 ⊗ e) ≫ m ≅ r_A`: the
component of `r` at `x ⊠ 1`, between the identifications `(1 ⊗ e)(x ⊠ 1) ≅ x ⊠ e 1` and
`r_A (x ⊠ 1) ≅ x`. -/
def rightUnitObj (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A) (x : A) :
    V.mulObj m x (e.functor.obj V.unitObj) ≅ x :=
  m.functor.mapIso (V.box.mapPure (𝟙 A) e x V.unitObj).symm ≪≫
    appIso r (V.box.pure x V.unitObj) ≪≫ V.rightPure x

/-- The braiding isomorphism `m (x ⊠ y) ≅ m (y ⊠ x)` given by a 2-cell `c : m ≅ b ≫ m`, where `b`
is the symmetry of the Deligne product: the component of `c` at `x ⊠ y`, followed by the
identification `b (x ⊠ y) ≅ y ⊠ x`. -/
def braidObj (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (x y : A) :
    V.mulObj m x y ≅ V.mulObj m y x :=
  appIso c (V.box.pure x y) ≪≫ m.functor.mapIso (V.braidPure x y)

/-- The equivalence of categories `E : C ≌ A` is a `k`-linear braided monoidal equivalence from
the braided monoidal category `C` to the category `A` with the braided monoidal structure which
the cells of a braided pseudomonoid on the object `A` of `LinCat^ss_k` give to it.  For 1-cells
`m : A ⊗ A → A`, `e : 1 → A` and invertible 2-cells `α`, `l`, `r`, `c` of the shapes of the
associator, the unitors and the braiding of such a pseudomonoid, the category `A` has the
tensor product `x ⊗ y = m (x ⊠ y)`, the unit object `e 1`, where `1` is the generator of the
unit category, and the associativity, unit and braiding isomorphisms which are the components
of the 2-cells at the objects `x ⊠ y`.  The functor `E` is `k`-linear, and there are
isomorphisms `τ : E (X ⊗ Y) ≅ m (E X ⊠ E Y)` natural in `X` and `Y` and an isomorphism
`ε : E 𝟙 ≅ e 1` under which

* `E` of the associator of `C` is the isomorphism `V.assocObj m α`,
* `E` of the left and right unitors of `C` are `V.leftUnitObj m e l` and
  `V.rightUnitObj m e r`,
* `E` of the braiding of `C` is `V.braidObj m c`.

See more: bdsv-modular-categories-bordism p.16
See more: bdsv-modular-categories-bordism p.15
See more: carqueville-runkel-introductory-lectures-tqft p.36
Convention: the monoidal structure on the category `A` is not built; the relation names it through a braided monoidal category `C` and an equivalence.  No equation is asked of the cells: when such a `C` exists, they satisfy on the objects `x ⊠ y` the equations that hold in `C`. -/
def IsBraidedEquivalenceOf
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    (c : m ≅ V.symmetric.braiding.bApp A A ≫ m)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (E : C ≌ A) : Prop :=
  ∃ (_ : E.functor.Additive) (_ : E.functor.Linear k)
    (τ : ∀ X Y : C, E.functor.obj (X ⊗ Y) ≅ V.mulObj m (E.functor.obj X) (E.functor.obj Y))
    (ε : E.functor.obj (𝟙_ C) ≅ e.functor.obj V.unitObj),
    (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      E.functor.map (f ⊗ₘ g) ≫ (τ X' Y').hom =
        (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (E.functor.map g)) ∧
    (∀ X Y W : C,
      E.functor.map (α_ X Y W).hom ≫ (τ X (Y ⊗ W)).hom ≫
          V.mulHom m (𝟙 (E.functor.obj X)) (τ Y W).hom =
        (τ (X ⊗ Y) W).hom ≫ V.mulHom m (τ X Y).hom (𝟙 (E.functor.obj W)) ≫
          (V.assocObj m α (E.functor.obj X) (E.functor.obj Y) (E.functor.obj W)).hom) ∧
    (∀ X : C,
      E.functor.map (λ_ X).hom =
        (τ (𝟙_ C) X).hom ≫ V.mulHom m ε.hom (𝟙 (E.functor.obj X)) ≫
          (V.leftUnitObj m e l (E.functor.obj X)).hom) ∧
    (∀ X : C,
      E.functor.map (ρ_ X).hom =
        (τ X (𝟙_ C)).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) ε.hom ≫
          (V.rightUnitObj m e r (E.functor.obj X)).hom) ∧
    ∀ X Y : C,
      E.functor.map (β_ X Y).hom ≫ (τ Y X).hom =
        (τ X Y).hom ≫ (V.braidObj m c (E.functor.obj X) (E.functor.obj Y)).hom

variable {M : SymMonBicat.{w₁, v₁, u₁}} (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
  (P : BalancedPseudomonoid M)

/-- The finite semisimple `k`-linear category `Z a`, the value of a homomorphism `Z` to
`LinCat^ss_k` at an object `a`. -/
abbrev imageObj (a : M) : FinSemisimpleLinCat.{w, v, u} k :=
  Z.obj a

/-- The equivalence of categories `E` from a braided monoidal `k`-linear category to the
category `Z A` is braided monoidal for the structure given by the image under the symmetric
monoidal homomorphism `Z` of the multiplication, the unit, the associator, the unitors and the
braiding of a balanced pseudomonoid `P` on `A`. -/
def IsBraidedEquivalenceOfImage {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C]
    (E : C ≌ V.imageObj Z P.carrier) : Prop :=
  V.IsBraidedEquivalenceOf (Z.mapMul P.toPseudomonoid) (Z.mapOne P.toPseudomonoid)
    (Z.mapAssoc P.toPseudomonoid) (Z.mapLeftUnit P.toPseudomonoid)
    (Z.mapRightUnit P.toPseudomonoid) (Z.mapBraid P.braid) E

/-- The braided monoidal `k`-linear category `C` with the twist `θ` is the *balanced braided
monoidal category of the image* of a balanced pseudomonoid `P` under a symmetric monoidal
homomorphism `Z` to the bicategory of finite semisimple `k`-linear categories with the Deligne
product.  The image of `P`, with carrier `A`, multiplication `m`, unit `u` and 2-cells `α`,
`λ`, `ρ`, `β`, `θ`, consists of the 1-cells `χ ≫ Z m` and `ι ≫ Z u` and of the 2-cells `Z α`,
`Z λ`, `Z ρ`, `Z β`, `Z θ` pasted with the constraint cells of `Z`.  These cells make a braided
monoidal category with a twist of the category `Z A`: the tensor product is
`x ⊗ y = (χ ≫ Z m)(x ⊠ y)`, the unit object is the value of `ι ≫ Z u` on the generator of the
unit category, and the associativity, unit and braiding isomorphisms and the twist are the
components of the 2-cells.  The relation has two parts.

* `C` with `θ` is a balanced braided monoidal category: the automorphism `θ` of the identity
  functor of `C` is a twist, `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` for all objects `X`
  and `Y`, where `c` is the braiding of `C`.  The second equation of a twist, `θ_𝟙 = 𝟙`,
  follows from this one.
* There is a `k`-linear braided monoidal equivalence `E` from `C` to the category `Z A` with the
  structure above which carries `θ` to its twist: `E (θ_X)` is the component of the 2-cell of
  the image at `E X`.

When `Z` is a field theory and `P` is the circle with the pair of pants and the disc, the category
`Z A` is `Z(S¹)`, and the relation says that `C` with `θ` is the balanced braided monoidal category
associated to the theory `Z`.

See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: bdsv-modular-categories-bordism p.46
See more: bdsv-modular-categories-bordism p.32
Convention: the category associated to a theory is taken up to balanced braided `k`-linear equivalence, as in the classification: the relation holds for the members of that class; it is defined for every balanced pseudomonoid in place of the circle; `θ_𝟙 = 𝟙` follows from the balance equation. -/
def IsBalancedCategoryOfImage (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  TensorCat.IsTwist θ ∧
    ∃ (E : C ≌ V.imageObj Z P.carrier) (_ : E.functor.Additive) (_ : E.functor.Linear k),
      V.IsBraidedEquivalenceOfImage Z P E ∧
        ∀ X : C, E.functor.map (θ.hom.app X) =
          (appIso (C := V.imageObj Z P.carrier) (D := V.imageObj Z P.carrier)
            (Z.mapTwist P.twist) (E.functor.obj X)).hom

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
