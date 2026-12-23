/-
The modular category of a field theory with values in Cauchy complete linear categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.HandleCalculus.CompletedTensor
import Canon.TensorCat.ModularCat

/-!
# The modular category of a field theory with values in `2Vect_k`

A field theory of signature type is a symmetric monoidal homomorphism `Z` from the
componentwise-signature bordism bicategory to the bicategory `2Vect_k` of Cauchy complete
`k`-linear categories with the completed tensor product.  The circle is a modular object of the
bordism bicategory, and its image makes a braided monoidal category with a twist of the category
`Z(S¹)`: the tensor product of two objects is `m (x ⊠ y)`, the unit object is the value of
`e : 1 → A` on the generator of the unit category, and the associativity, unit and braiding
isomorphisms are the components of the 2-cells at the objects `x ⊠ y`.  The anomaly on the cylinder
acts on each factor of that category by a square root of the anomaly of the factor.

## Main definitions

For `V : HandleCalculus.CompletedTensor.CompletedSymMonBicat k`:

* `FurtherTheorems.CauchyTarget.IsBraidedEquivalenceOf V m e α l r c E`: the equivalence `E : C ≌ A`
  is a `k`-linear braided monoidal equivalence for the structure which cells `m`, `e`, `α`, `l`,
  `r`, `c` on the object `A` make of the category `A`.
* `FurtherTheorems.CauchyTarget.value V Z a`: the category `Z(a)` of the field theory `Z`.
* `FurtherTheorems.CauchyTarget.IsModularObjectOn P D`: the modular object `D` extends the balanced
  pseudomonoid `P`, for instance the circle.
* `FurtherTheorems.CauchyTarget.cylinderAnomaly D`: the anomaly on the cylinder of a modular object.
* `FurtherTheorems.CauchyTarget.IsModularCategoryOf V Z D Q`: the modular category `Q` with roots of
  the anomaly is the one of the field theory `Z`, for the circle `D`.

For the finite semisimple categories with the Deligne product the first relation is
`CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat.IsBraidedEquivalenceOf`.
-/

universe u v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory TensorCat
open HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k) {A : TwoVect.{u, u, u + 1} k}
  (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)

/-- The product `m (x ⊠ y)` of two objects of `A` under a 1-cell `m : A ⊗ A → A`. -/
abbrev mulObj (x y : Ob A) : Ob A :=
  (linFunctor m).obj (V.box.pure x y)

/-- The product `m (f ⊠ g)` of two morphisms of `A` under a 1-cell `m : A ⊗ A → A`. -/
abbrev mulHom {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y') :
    mulObj V m x y ⟶ mulObj V m x' y' :=
  (linFunctor m).map (V.box.pureHom f g)

/-- The associativity isomorphism `m (m (x ⊠ y) ⊠ z) ≅ m (x ⊠ m (y ⊠ z))` given by a 2-cell
`α : (m ⊗ 1) ≫ m ≅ a ≫ (1 ⊗ m) ≫ m`: the component of `α` at `(x ⊠ y) ⊠ z`, between the
identifications `(m ⊗ 1)((x ⊠ y) ⊠ z) ≅ m (x ⊠ y) ⊠ z`, `a ((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)` and
`(1 ⊗ m)(x ⊠ (y ⊠ z)) ≅ x ⊠ m (y ⊠ z)`. -/
def assocObj
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m) (x y z : Ob A) :
    mulObj V m (mulObj V m x y) z ≅ mulObj V m x (mulObj V m y z) :=
  (linFunctor m).mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z).symm ≪≫
    appIso α (V.box.pure (V.box.pure x y) z) ≪≫
    (linFunctor m).mapIso
      ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso (V.assocPure x y z) ≪≫
        V.box.mapPure (𝟙 A) m x (V.box.pure y z))

/-- The left unit isomorphism `m (e 1 ⊠ x) ≅ x` given by a 2-cell `l : (e ⊗ 1) ≫ m ≅ l_A`, where
`1` is the generator of the unit category: the component of `l` at `1 ⊠ x`, between the
identifications `(e ⊗ 1)(1 ⊠ x) ≅ e 1 ⊠ x` and `l_A (1 ⊠ x) ≅ x`. -/
def leftUnitObj (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    (x : Ob A) : mulObj V m ((linFunctor e).obj V.unitObj) x ≅ x :=
  (linFunctor m).mapIso (V.box.mapPure e (𝟙 A) V.unitObj x).symm ≪≫
    appIso l (V.box.pure V.unitObj x) ≪≫ V.leftPure x

/-- The right unit isomorphism `m (x ⊠ e 1) ≅ x` given by a 2-cell `r : (1 ⊗ e) ≫ m ≅ r_A`: the
component of `r` at `x ⊠ 1`, between the identifications `(1 ⊗ e)(x ⊠ 1) ≅ x ⊠ e 1` and
`r_A (x ⊠ 1) ≅ x`. -/
def rightUnitObj (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    (x : Ob A) : mulObj V m x ((linFunctor e).obj V.unitObj) ≅ x :=
  (linFunctor m).mapIso (V.box.mapPure (𝟙 A) e x V.unitObj).symm ≪≫
    appIso r (V.box.pure x V.unitObj) ≪≫ V.rightPure x

/-- The braiding isomorphism `m (x ⊠ y) ≅ m (y ⊠ x)` given by a 2-cell `c : m ≅ b ≫ m`, where `b`
is the symmetry of the completed tensor product: the component of `c` at `x ⊠ y`, followed by the
identification `b (x ⊠ y) ≅ y ⊠ x`. -/
def braidObj (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (x y : Ob A) :
    mulObj V m x y ≅ mulObj V m y x :=
  appIso c (V.box.pure x y) ≪≫ (linFunctor m).mapIso (V.braidPure x y)

/-- The equivalence of categories `E : C ≌ A` is a `k`-linear braided monoidal equivalence from
the braided monoidal category `C` to the Cauchy complete category `A` with the braided monoidal
structure which the cells of a braided pseudomonoid on the object `A` of `2Vect_k` give to it.  For
1-cells `m : A ⊗ A → A`, `e : 1 → A` and invertible 2-cells `α`, `l`, `r`, `c` of the shapes of the
associator, the unitors and the braiding of such a pseudomonoid, the category `A` has the tensor
product `x ⊗ y = m (x ⊠ y)`, the unit object `e 1`, where `1` is the generator of the unit
category, and the associativity, unit and braiding isomorphisms which are the components of the
2-cells at the objects `x ⊠ y`.  The functor `E` is `k`-linear, and there are isomorphisms
`τ : E (X ⊗ Y) ≅ m (E X ⊠ E Y)` natural in `X` and `Y` and an isomorphism `ε : E 𝟙 ≅ e 1` under
which

* `E` of the associator of `C` is the isomorphism `assocObj V m α`,
* `E` of the left and right unitors of `C` are `leftUnitObj V m e l` and `rightUnitObj V m e r`,
* `E` of the braiding of `C` is `braidObj V m c`.

See more: bdsv-modular-categories-bordism p.16
See more: bdsv-modular-categories-bordism p.15
See more: carqueville-runkel-introductory-lectures-tqft p.36
Convention: the monoidal structure on the category `A` is not built; the relation names it through a braided monoidal category `C` and an equivalence.  No equation is asked of the cells: when such a `C` exists, they satisfy on the objects `x ⊠ y` the equations that hold in `C`.  The twist of the balanced presentation is left out here; `IsModularCategoryOf` adds it.  The maps between representations are not part of this notion. -/
def IsBraidedEquivalenceOf
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    (c : m ≅ V.symmetric.braiding.bApp A A ≫ m)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (E : C ≌ Ob A) : Prop :=
  ∃ (_ : E.functor.Additive) (_ : E.functor.Linear k)
    (τ : ∀ X Y : C, E.functor.obj (X ⊗ Y) ≅ mulObj V m (E.functor.obj X) (E.functor.obj Y))
    (ε : E.functor.obj (𝟙_ C) ≅ (linFunctor e).obj V.unitObj),
    (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      E.functor.map (f ⊗ₘ g) ≫ (τ X' Y').hom =
        (τ X Y).hom ≫ mulHom V m (E.functor.map f) (E.functor.map g)) ∧
    (∀ X Y W : C,
      E.functor.map (α_ X Y W).hom ≫ (τ X (Y ⊗ W)).hom ≫
          mulHom V m (𝟙 (E.functor.obj X)) (τ Y W).hom =
        (τ (X ⊗ Y) W).hom ≫ mulHom V m (τ X Y).hom (𝟙 (E.functor.obj W)) ≫
          (assocObj V m α (E.functor.obj X) (E.functor.obj Y) (E.functor.obj W)).hom) ∧
    (∀ X : C,
      E.functor.map (λ_ X).hom =
        (τ (𝟙_ C) X).hom ≫ mulHom V m ε.hom (𝟙 (E.functor.obj X)) ≫
          (leftUnitObj V m e l (E.functor.obj X)).hom) ∧
    (∀ X : C,
      E.functor.map (ρ_ X).hom =
        (τ X (𝟙_ C)).hom ≫ mulHom V m (𝟙 (E.functor.obj X)) ε.hom ≫
          (rightUnitObj V m e r (E.functor.obj X)).hom) ∧
    ∀ X Y : C,
      E.functor.map (β_ X Y).hom ≫ (τ Y X).hom =
        (τ X Y).hom ≫ (braidObj V m c (E.functor.obj X) (E.functor.obj Y)).hom

/-- The **value** `Z(a)` of the field theory `Z` on the closed 1-manifold `a`, a Cauchy complete
`k`-linear category: the object `Z a` of `2Vect_k`, as a category.

See more: bdsv-modular-categories-bordism p.46
Convention: defined for every symmetric monoidal homomorphism `Z` to `2Vect_k` and every object `a` of its source `M`; for a field theory `M` is the bordism bicategory. -/
abbrev value {M : SymMonBicat.{w₂, v₂, u₂}} (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (a : M.carrier) : CauchyCompleteLinCat.{u, u, u + 1} k :=
  toLinCat (Z.obj a)

variable {M : SymMonBicat.{w₂, v₂, u₂}}

/-- The equivalence of categories `E` onto the category `Z A` is a braided monoidal equivalence for
the structure given by the image under `Z` of the multiplication, the unit, the associator, the
unitors and the braiding of a balanced pseudomonoid `P` on `A`. -/
def IsBraidedEquivalenceOfImage (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (P : BalancedPseudomonoid M) {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (E : C ≌ Ob (Z.obj P.carrier)) : Prop :=
  IsBraidedEquivalenceOf V (Z.mapMul P.toPseudomonoid) (Z.mapOne P.toPseudomonoid)
    (Z.mapAssoc P.toPseudomonoid) (Z.mapLeftUnit P.toPseudomonoid)
    (Z.mapRightUnit P.toPseudomonoid) (Z.mapBraid P.braid) E

/-- The balanced pseudomonoid in data that satisfy the relations of the ribbon presentation: the
object `A` with the multiplication `A ⊗ A → A`, the unit `1 → A`, the associator, the unitors, the
braiding and the twist. -/
def balancedPart {D : ModularObjectData M} (h : D.IsRibbon) : BalancedPseudomonoid M where
  carrier := D.obj
  mul := D.mul
  one := D.unit
  assoc := D.assoc
  leftUnit := D.leftUnit
  rightUnit := D.rightUnit
  pentagon := h.1
  triangle := h.2.1
  braid := D.braid
  twist := D.twist
  hexagon := h.2.2.1
  hexagon' := h.2.2.2.1
  balance := h.2.2.2.2.1
  twist_one := h.2.2.2.2.2.1

/-- The data `D` form a **modular object on the balanced pseudomonoid** `P`: they satisfy the
relations of the modular presentation, and their object with its multiplication, unit, associator,
unitors, braiding and twist is `P`.

See more: bdsv-extended-3d-bordism-modular-objects p.1
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-modular-categories-bordism p.18
Convention: the further cells of `D` are any that satisfy the relations; these make the comultiplication and the counit adjoint to the multiplication and the unit on both sides, so they are unique up to isomorphism. -/
def IsModularObjectOn (P : BalancedPseudomonoid M) (D : ModularObjectData M) : Prop :=
  ∃ h : D.IsModular, balancedPart h.1 = P

/-- The **anomaly on the cylinder** of a modular object `D`, a 2-cell on the identity of its object
`A`: open the cylinder by `ε† : 1 ⟶ Δ ≫ m`, act by the twist on the first of the two factors of
`A ⊗ A`, and close it by `ε : Δ ≫ m ⟶ 1`.

See more: bdsv-modular-categories-bordism p.39
See more: bdsv-extended-3d-bordism-modular-objects p.25 -/
def cylinderAnomaly (D : ModularObjectData M) : 𝟙 D.obj ⟶ 𝟙 D.obj :=
  D.bubble D.twist.hom (𝟙 _)

/-- The equivalence `E : Q ≌ A` carries the twist of the modular category `Q` to the 2-cell `t` on
the identity of `A`, and the 2-cell `x` on the identity of `A` acts on the image of each factor of
`Q` by the root of this factor. -/
def CarriesTwistAndRoots [IsAlgClosed k] {Q : AnomalyRootedModularCat.{u, v₁, u₁} k}
    (E : Q.carrier ≌ Ob A) (t x : 𝟙 A ≅ 𝟙 A) : Prop :=
  (∀ X : Q.carrier, E.functor.map (Q.twist.hom.app X) = (appIso t (E.functor.obj X)).hom) ∧
    ∀ s : UnitFactor Q.carrier,
      (appIso x (E.functor.obj s.subobject)).hom =
        Q.root s • 𝟙 (E.functor.obj (s.subobject : Q.carrier))

/-- The modular tensor category `Q` with a square root of the anomaly in each factor is the one
**associated to** the symmetric monoidal homomorphism `Z` to `2Vect_k`, for a modular object `D` of
the source of `Z`.  When `Z` is a field theory, `D` is the circle, with the pair of pants and the
disc.  The image of `D` under `Z`, with carrier `A`, multiplication `m`, unit `e` and 2-cells `α`,
`λ`, `ρ`, `β`, `θ`, makes a braided monoidal category with a twist of the category `Z(D)`: the
tensor product is `x ⊗ y = m (x ⊠ y)`, the unit object is the value of `e` on the generator of the
unit category, and the associativity, unit and braiding isomorphisms and the twist are the
components of the 2-cells.  The anomaly on the cylinder acts on each factor of this category by a
scalar, which is a square root of the anomaly of the factor.  The relation says that there is an
equivalence of categories `E` from `Q` to `Z(D)` such that

* `E` is a `k`-linear braided monoidal equivalence for this structure;
* `E` carries the twist of `Q` to the image of the twist of `D`;
* for each factor `s` of `Q`, the image of the anomaly on the cylinder is on `E s` the root of `s`.

See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: bdsv-modular-categories-bordism p.46
See more: bdsv-modular-categories-bordism p.40
Convention: the category associated to a theory and its roots are taken up to equivalence, as in the classification: the relation holds for the members of that class; it is defined for every modular object in place of the circle; the root of a factor is the value `p⁺ / p` of the anomaly on the cylinder. -/
def IsModularCategoryOf [IsAlgClosed k] (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (D : ModularObjectData M) (Q : AnomalyRootedModularCat.{u, v₁, u₁} k) : Prop :=
  ∃ (h : D.IsModular) (E : Q.carrier ≌ Ob (Z.obj D.obj)) (x : 𝟙 D.obj ≅ 𝟙 D.obj),
    IsBraidedEquivalenceOfImage V Z (balancedPart h.1) E ∧ x.hom = cylinderAnomaly D ∧
      CarriesTwistAndRoots E (Z.mapTwist D.twist) (Z.mapTwist x)

end FurtherTheorems.CauchyTarget
