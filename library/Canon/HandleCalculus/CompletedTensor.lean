/-
The completed tensor product as a symmetric monoidal structure on Cauchy complete linear categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.TwoVect
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.TensorCat.DeligneIdempotent

/-!
# The completed tensor product on Cauchy complete linear categories

`CategoryTheory.TwoVect k` is the bicategory of Cauchy complete `k`-linear categories, `k`-linear
functors and natural transformations.  The tensor product of two of them is the Cauchy completion
of their linear tensor product: the category generated under finite direct sums and direct
summands by the pairs `x ⊠ y`, with `Hom(x, x') ⊗ₖ Hom(y, y')` as morphism spaces
(`TensorCat.IsKaroubiDeligneProduct`).  This file says when a symmetric monoidal structure on
`TwoVect k` is the one given by this product, as
`CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat` does for finite semisimple categories.

## Main definitions

* `HandleCalculus.CompletedTensor.CompletedBox S`: pure tensors for the tensor of `S`.
* `HandleCalculus.CompletedTensor.CompletedSymMonBicat k`: a symmetric monoidal structure by completed
  tensor products; `toSymMonBicat` is its symmetric monoidal bicategory.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HandleCalculus.CompletedTensor

variable {k : Type u} [Field k]

/-- The Cauchy complete linear category of an object. -/
def toLinCat (C : TwoVect.{u, u, u + 1} k) : CauchyCompleteLinCat.{u, u, u + 1} k :=
  C.as

/-- The objects of the category of an object. -/
abbrev Ob (C : TwoVect.{u, u, u + 1} k) : Type (u + 1) :=
  (toLinCat C).carrier

/-- The functor of a 1-cell. -/
abbrev linFunctor {C D : TwoVect.{u, u, u + 1} k} (F : C ⟶ D) :
    Ob C ⥤ Ob D :=
  F.1.hom.toFunctor

/-- The component at an object of the natural transformation of a 2-cell. -/
abbrev cellApp {C D : TwoVect.{u, u, u + 1} k} {F G : C ⟶ D} (η : F ⟶ G) (x : Ob C) :
    (linFunctor F).obj x ⟶ (linFunctor G).obj x :=
  η.hom.toNatTrans.app x

/-- The component at an object `x` of an invertible 2-cell `e : F ≅ G` between `k`-linear
functors: the isomorphism `F x ≅ G x`. -/
def appIso {C D : TwoVect.{u, u, u + 1} k} {F G : C ⟶ D} (e : F ≅ G) (x : Ob C) :
    (linFunctor F).obj x ≅ (linFunctor G).obj x where
  hom := cellApp e.hom x
  inv := cellApp e.inv x
  hom_inv_id := congrArg (fun t : F ⟶ F => cellApp t x) e.hom_inv_id
  inv_hom_id := congrArg (fun t : G ⟶ G => cellApp t x) e.inv_hom_id

/-- For 1-cells `F : C ⟶ D` and `G : D ⟶ C` with `𝟙 ≅ F ≫ G`, the isomorphism `G y ≅ x` that an
isomorphism `F x ≅ y` gives. -/
def transpose {C D : TwoVect.{u, u, u + 1} k} {F : C ⟶ D} {G : D ⟶ C} (η : 𝟙 C ≅ F ≫ G)
    {x : Ob C} {y : Ob D} (e : (linFunctor F).obj x ≅ y) : (linFunctor G).obj y ≅ x :=
  (linFunctor G).mapIso e.symm ≪≫ (appIso η x).symm

/-- Pure tensors for the tensor homomorphism of `S` on Cauchy complete linear categories: for all
`C`, `D` a functor `box C D : C × D ⥤ C ⊗ D`, written `(x, y) ↦ x ⊠ y`, which exhibits `C ⊗ D`
as the completed tensor product (`TensorCat.IsKaroubiDeligneProduct`: `Hom ⊗ₖ Hom ≃ Hom`, and
every object is a direct summand of a finite direct sum of pure tensors); and for all 1-cells
`F`, `G` an isomorphism `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y`, natural in the objects and the 2-cells and
compatible with identities and composition.  By
`HandleCalculus.CompletedTensor.CompletedBox.exists_isEquivalence_cauchyCompletion` the tensor
`C ⊗ D` is then the Cauchy completion of the linear tensor product, whose objects are the pairs and
whose spaces of morphisms are `Hom ⊗ₖ Hom`.

See more: bdsv-modular-categories-bordism p.10
Convention: the completed product is given by its defining property, not by a chosen model. -/
structure CompletedBox (S : TensorAssociator (TwoVect.{u, u, u + 1} k)) where
  /-- The bilinear functor `(x, y) ↦ x ⊠ y`. -/
  box (C D : TwoVect.{u, u, u + 1} k) : Ob C × Ob D ⥤ Ob (S.tensorObj C D)
  isCompletedProduct (C D : TwoVect.{u, u, u + 1} k) :
    TensorCat.IsKaroubiDeligneProduct k (box C D)
  /-- `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y`, naturally in `x` and `y`. -/
  boxMap {C C' D D' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C') (G : D ⟶ D') :
    box C D ⋙ (linFunctor (S.tensorHom F G)) ≅ (linFunctor F).prod (linFunctor G) ⋙ box C' D'
  boxMap_map₂ {C C' D D' : TwoVect.{u, u, u + 1} k} {F F' : C ⟶ C'} {G G' : D ⟶ D'}
    (η : F ⟶ F') (θ : G ⟶ G') (x : Ob C) (y : Ob D) :
    cellApp (S.tensor.map₂ (η ×ₘ θ)) ((box C D).obj (x, y)) ≫
        (boxMap F' G').hom.app (x, y) =
      (boxMap F G).hom.app (x, y) ≫ (box C' D').map (cellApp η x ×ₘ cellApp θ y)
  boxMap_id (C D : TwoVect.{u, u, u + 1} k) (x : Ob C) (y : Ob D) :
    cellApp (S.tensorIdIso C D).hom ((box C D).obj (x, y)) =
      (boxMap (𝟙 C) (𝟙 D)).hom.app (x, y)
  boxMap_comp {C C' C'' D D' D'' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C')
    (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'') (x : Ob C) (y : Ob D) :
    cellApp (tensorator S.tensor F F' G G').hom ((box C D).obj (x, y)) ≫
        (boxMap (F ≫ F') (G ≫ G')).hom.app (x, y) =
      (linFunctor (S.tensorHom F' G')).map ((boxMap F G).hom.app (x, y)) ≫
        (boxMap F' G').hom.app ((linFunctor F).obj x, (linFunctor G).obj y)

namespace CompletedBox

variable {S : TensorAssociator (TwoVect.{u, u, u + 1} k)} (B : CompletedBox S)
  {C C' D D' : TwoVect.{u, u, u + 1} k}

/-- The pure tensor `x ⊠ y`, an object of `C ⊗ D`. -/
abbrev pure (x : Ob C) (y : Ob D) :
    Ob (S.tensorObj C D) :=
  (B.box C D).obj (x, y)

/-- The pure tensor `f ⊠ g` of two morphisms. -/
abbrev pureHom {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y') :
    B.pure x y ⟶ B.pure x' y' :=
  (B.box C D).map (f ×ₘ g)

/-- The isomorphism `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y`. -/
abbrev mapPure (F : C ⟶ C') (G : D ⟶ D') (x : Ob C) (y : Ob D) :
    (linFunctor (S.tensorHom F G)).obj (B.pure x y) ≅
      B.pure ((linFunctor F).obj x) ((linFunctor G).obj y) :=
  (B.boxMap F G).app (x, y)

/-- The morphism `(F ⊗ G)(x ⊠ y) ⟶ x' ⊠ y'` of two morphisms `F x ⟶ x'` and `G y ⟶ y'`. -/
abbrev mapHom (F : C ⟶ C') (G : D ⟶ D') {x : Ob C} {y : Ob D} {x' : Ob C'} {y' : Ob D'}
    (f : (linFunctor F).obj x ⟶ x') (g : (linFunctor G).obj y ⟶ y') :
    (linFunctor (S.tensorHom F G)).obj (B.pure x y) ⟶ B.pure x' y' :=
  (B.mapPure F G x y).hom ≫ B.pureHom f g

end CompletedBox

/-- The unit `𝟙 ≅ b ≫ b⁻¹` of a braiding equivalence at a pair of objects. -/
def braidUnitIso {S : TensorAssociator (TwoVect.{u, u, u + 1} k)} (β : Braiding S)
    (C D : TwoVect.{u, u, u + 1} k) :
    𝟙 (S.tensorObj C D) ≅ β.bApp C D ≫ β.bInvApp C D where
  hom := β.unit.hom.as.app (C, D)
  inv := β.unit.inv.as.app (C, D)
  hom_inv_id := congrArg (fun m => m.as.app (C, D)) β.unit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app (C, D)) β.unit.inv_hom_id

/-- A symmetric monoidal structure on the bicategory of Cauchy complete `k`-linear categories,
`k`-linear functors and natural transformations **by the completed tensor product**: its tensor
has pure tensors (`box`), its unit category is generated by one object `1`, and the associator,
the unitors, the braiding and all the modifications are the canonical
identifications `(x ⊠ y) ⊠ z ≅ x ⊠ (y ⊠ z)`, `1 ⊠ x ≅ x`, `x ⊠ 1 ≅ x`, `x ⊠ y ≅ y ⊠ x` on pure
tensors. There is one over every field, by
`HandleCalculus.CompletedTensor.nonempty_completedSymMonBicat`. Any two are equivalent as symmetric
monoidal bicategories, over the identity:
`HandleCalculus.CompletedTensor.CompletedSymMonBicat.exists_isEquivalence`. Cauchy complete means
that finite direct sums exist and idempotents split; these are the linear categories with all
absolute colimits: `Supplements.CauchyAgreement.isCauchyComplete_iff_hasAbsoluteColimits`.

See more: standard textbooks
See more: bdsv-modular-categories-bordism p.10
Convention: the cells that the source leaves unwritten are fixed by their values on pure tensors, as in `FinSemisimpleLinCat.DeligneSymMonBicat`; the endomorphisms of `1` are the scalars, as follows from `1 ⊠ x ≅ x`; the categories are locally small, with morphisms in the universe of `k`. -/
structure CompletedSymMonBicat (k : Type u) [Field k] where
  /-- The monoidal structure: tensor, associator, pentagonator, unit, unitors, 2-unitors. -/
  monoidal : MonoidalBicategory (TwoVect.{u, u, u + 1} k)
  /-- The braiding, the hexagonators and the syllepsis, with their axioms. -/
  symmetric : SymmetricMonoidalBicategory monoidal.toTensorAssociator monoidal.pentagonator
    monoidal.associahedron monoidal.tensorUnit monoidal.twoUnitors
  /-- The bilinear functors `C × D ⥤ C ⊗ D` that exhibit `C ⊗ D` as the completed
  tensor product. -/
  box : CompletedBox monoidal.toTensorAssociator
  /-- The generating object `1` of the unit category. -/
  unitObj : Ob monoidal.tensorUnit.unit
  /-- Every object of the unit category is a direct summand of a finite sum of copies of `1`. -/
  unitObj_generates (z : Ob monoidal.tensorUnit.unit) :
    ∃ (n : ℕ) (into : Fin n → (z ⟶ unitObj)) (back : Fin n → (unitObj ⟶ z)),
      ∑ i, into i ≫ back i = 𝟙 z
  /-- `a((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)`. -/
  assocPure {C D E : TwoVect.{u, u, u + 1} k} (x : Ob C) (y : Ob D) (z : Ob E) :
    (linFunctor (monoidal.assocApp C D E)).obj (box.pure (box.pure x y) z) ≅
      box.pure x (box.pure y z)
  assocPure_natural {C D E : TwoVect.{u, u, u + 1} k} {x x' : Ob C} {y y' : Ob D} {z z' : Ob E}
    (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (linFunctor (monoidal.assocApp C D E)).map (box.pureHom (box.pureHom f g) h) ≫
        (assocPure x' y' z').hom =
      (assocPure x y z).hom ≫ box.pureHom f (box.pureHom g h)
  assocPure_map {C C' D D' E E' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C') (G : D ⟶ D')
    (K : E ⟶ E') (x : Ob C) (y : Ob D) (z : Ob E) :
    cellApp (monoidal.assocNat F G K).hom (box.pure (box.pure x y) z) ≫
        (linFunctor (monoidal.tensorHom F (monoidal.tensorHom G K))).map (assocPure x y z).hom ≫
        box.mapHom F (monoidal.tensorHom G K) (𝟙 _) (box.mapPure G K y z).hom =
      (linFunctor (monoidal.assocApp C' D' E')).map
          (box.mapHom (monoidal.tensorHom F G) K (box.mapPure F G x y).hom (𝟙 _)) ≫
        (assocPure ((linFunctor F).obj x) ((linFunctor G).obj y) ((linFunctor K).obj z)).hom
  /-- `l(1 ⊠ x) ≅ x`. -/
  leftPure {C : TwoVect.{u, u, u + 1} k} (x : Ob C) :
    (linFunctor (monoidal.tensorUnit.lApp C)).obj (box.pure unitObj x) ≅ x
  leftPure_natural {C : TwoVect.{u, u, u + 1} k} {x x' : Ob C} (f : x ⟶ x') :
    (linFunctor (monoidal.tensorUnit.lApp C)).map (box.pureHom (𝟙 unitObj) f) ≫
        (leftPure x').hom =
      (leftPure x).hom ≫ f
  leftPure_map {C C' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C') (x : Ob C) :
    cellApp (monoidal.tensorUnit.lNat F).hom (box.pure unitObj x) ≫
        (linFunctor F).map (leftPure x).hom =
      (linFunctor (monoidal.tensorUnit.lApp C')).map
          (box.mapPure (𝟙 monoidal.tensorUnit.unit) F unitObj x).hom ≫
        (leftPure ((linFunctor F).obj x)).hom
  /-- `r(x ⊠ 1) ≅ x`. -/
  rightPure {C : TwoVect.{u, u, u + 1} k} (x : Ob C) :
    (linFunctor (monoidal.tensorUnit.rApp C)).obj (box.pure x unitObj) ≅ x
  rightPure_natural {C : TwoVect.{u, u, u + 1} k} {x x' : Ob C} (f : x ⟶ x') :
    (linFunctor (monoidal.tensorUnit.rApp C)).map (box.pureHom f (𝟙 unitObj)) ≫
        (rightPure x').hom =
      (rightPure x).hom ≫ f
  rightPure_map {C C' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C') (x : Ob C) :
    cellApp (monoidal.tensorUnit.rNat F).hom (box.pure x unitObj) ≫
        (linFunctor F).map (rightPure x).hom =
      (linFunctor (monoidal.tensorUnit.rApp C')).map
          (box.mapPure F (𝟙 monoidal.tensorUnit.unit) x unitObj).hom ≫
        (rightPure ((linFunctor F).obj x)).hom
  /-- `b(x ⊠ y) ≅ y ⊠ x`. -/
  braidPure {C D : TwoVect.{u, u, u + 1} k} (x : Ob C) (y : Ob D) :
    (linFunctor (symmetric.braiding.bApp C D)).obj (box.pure x y) ≅ box.pure y x
  braidPure_natural {C D : TwoVect.{u, u, u + 1} k} {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x')
    (g : y ⟶ y') :
    (linFunctor (symmetric.braiding.bApp C D)).map (box.pureHom f g) ≫ (braidPure x' y').hom =
      (braidPure x y).hom ≫ box.pureHom g f
  braidPure_map {C C' D D' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C') (G : D ⟶ D') (x : Ob C)
    (y : Ob D) :
    cellApp (symmetric.braiding.bNat F G).hom (box.pure x y) ≫
        (linFunctor (monoidal.tensorHom G F)).map (braidPure x y).hom ≫
          (box.mapPure G F y x).hom =
      (linFunctor (symmetric.braiding.bApp C' D')).map (box.mapPure F G x y).hom ≫
        (braidPure ((linFunctor F).obj x) ((linFunctor G).obj y)).hom
  pentagonator_pure {A A' C D : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') (z : Ob C)
    (t : Ob D) :
    cellApp (monoidal.pentagonator.app A A' C D).hom
          (box.pure (box.pure (box.pure x y) z) t) ≫
        (linFunctor (monoidal.assocApp A A' (monoidal.tensorObj C D))).map
          (assocPure (box.pure x y) z t).hom ≫
        (assocPure x y (box.pure z t)).hom =
      (linFunctor (monoidal.tensorHom (𝟙 A) (monoidal.assocApp A' C D))).map
          ((linFunctor (monoidal.assocApp A (monoidal.tensorObj A' C) D)).map
              (box.mapHom (monoidal.assocApp A A' C) (𝟙 D) (assocPure x y z).hom (𝟙 t)) ≫
            (assocPure x (box.pure y z) t).hom) ≫
        box.mapHom (𝟙 A) (monoidal.assocApp A' C D) (𝟙 x) (assocPure y z t).hom
  leftUnitor_pure {A A' : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') :
    cellApp (monoidal.twoUnitors.lambda A A').inv (box.pure (box.pure unitObj x) y) ≫
        box.mapHom (monoidal.tensorUnit.lApp A) (𝟙 A') (leftPure x).hom (𝟙 y) =
      (linFunctor (monoidal.tensorUnit.lApp (monoidal.tensorObj A A'))).map
          (assocPure unitObj x y).hom ≫
        (leftPure (box.pure x y)).hom
  middleUnitor_pure {A A' : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') :
    cellApp (monoidal.twoUnitors.mu A A').inv (box.pure (box.pure x unitObj) y) ≫
        box.mapHom (monoidal.tensorUnit.rApp A) (𝟙 A') (rightPure x).hom (𝟙 y) =
      (linFunctor (monoidal.tensorHom (𝟙 A) (monoidal.tensorUnit.lApp A'))).map
          (assocPure x unitObj y).hom ≫
        box.mapHom (𝟙 A) (monoidal.tensorUnit.lApp A') (𝟙 x) (leftPure y).hom
  rightUnitor_pure {A A' : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') :
    cellApp (monoidal.twoUnitors.rho A A').inv (box.pure (box.pure x y) unitObj) ≫
        (rightPure (box.pure x y)).hom =
      (linFunctor (monoidal.tensorHom (𝟙 A) (monoidal.tensorUnit.rApp A'))).map
          (assocPure x y unitObj).hom ≫
        box.mapHom (𝟙 A) (monoidal.tensorUnit.rApp A') (𝟙 x) (rightPure y).hom
  hexR_pure {A A' C : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') (z : Ob C) :
    cellApp (symmetric.hexagonators.hexR A A' C).hom (box.pure (box.pure x y) z) ≫
        (linFunctor (monoidal.tensorHom (𝟙 A') (symmetric.braiding.bApp A C))).map
          ((linFunctor (monoidal.assocApp A' A C)).map
              (box.mapHom (symmetric.braiding.bApp A A') (𝟙 C) (braidPure x y).hom (𝟙 z)) ≫
            (assocPure y x z).hom) ≫
        box.mapHom (𝟙 A') (symmetric.braiding.bApp A C) (𝟙 y) (braidPure x z).hom =
      (linFunctor (monoidal.assocApp A' C A)).map
          ((linFunctor (symmetric.braiding.bApp A (monoidal.tensorObj A' C))).map
              (assocPure x y z).hom ≫
            (braidPure x (box.pure y z)).hom) ≫
        (assocPure y z x).hom
  hexS_pure {A A' C : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') (z : Ob C) :
    cellApp (symmetric.hexagonators.hexS A A' C).hom (box.pure x (box.pure y z)) ≫
        (linFunctor (monoidal.tensorHom (symmetric.braiding.bApp A C) (𝟙 A'))).map
          ((linFunctor (monoidal.assocInvApp A C A')).map
              (box.mapHom (𝟙 A) (symmetric.braiding.bApp A' C) (𝟙 x) (braidPure y z).hom) ≫
            (transpose (monoidal.assocUnitIso A C A') (assocPure x z y)).hom) ≫
        box.mapHom (symmetric.braiding.bApp A C) (𝟙 A') (braidPure x z).hom (𝟙 y) =
      (linFunctor (monoidal.assocInvApp C A A')).map
          ((linFunctor (symmetric.braiding.bApp (monoidal.tensorObj A A') C)).map
              (transpose (monoidal.assocUnitIso A A' C) (assocPure x y z)).hom ≫
            (braidPure (box.pure x y) z).hom) ≫
        (transpose (monoidal.assocUnitIso C A A') (assocPure z x y)).hom
  syllepsis_pure {A A' : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') :
    cellApp (symmetric.syllepsis.app A A').hom (box.pure x y) ≫
        (transpose (braidUnitIso symmetric.braiding A' A) (braidPure y x)).hom =
      (braidPure x y).hom

/-- The symmetric monoidal bicategory of Cauchy complete linear categories that such a structure `V`
gives, the identifications on pure tensors forgotten.  By
`HandleCalculus.CompletedTensor.CompletedSymMonBicat.exists_isEquivalence` any two structures give
equivalent symmetric monoidal bicategories, over the identity of the Cauchy complete linear
categories.

See more: bdsv-modular-categories-bordism p.10
Convention: a forgetful map of a given structure. -/
def CompletedSymMonBicat.toSymMonBicat (V : CompletedSymMonBicat k) :
    SymMonBicat.{u + 1, u + 1, u + 2} where
  carrier := TwoVect.{u, u, u + 1} k
  monoidal := V.monoidal
  sylleptic := V.symmetric.toSyllepticMonoidalBicategory
  isSymmetric := V.symmetric.symmetric

end HandleCalculus.CompletedTensor
