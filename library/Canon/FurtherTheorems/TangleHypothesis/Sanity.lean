import Canon.HigherCat.FunctorCategory.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.PostnikovTower
import Canon.Lemmas.Checks.HigherCatDuals.Core
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.TargetInvariance
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.FunctorsFromCells
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.FunctorsToNatDelooping
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.IteratedFunctors
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.UniversalProperty
import Canon.Lemmas.FurtherNotions.FunctorCategorySpace
import Canon.FurtherTheorems.TangleHypothesis

/-!
# Tests for the higher category of functors

* The functors to an `(∞, n)`-category form an `(∞, n)`-category.
* For all `(∞, n)`-categories `A` and `C` it has the universal property that characterises the
  category of functors up to equivalence: the isomorphism classes of functors from `E` to it are
  those of functors out of the product with `E`.  So it is the one of `HigherCat.FunctorCategory`.
* Functors of two variables are functors to the category of functors.
* The functors from a walking cell to an `(∞, n)`-category are its cells of that shape.
* The functors from an `∞`-groupoid to `C` are those to the `∞`-groupoid that underlies `C`.
* For two ordinary categories `J` and `C` it is the category of functors from `J` to `C` and of
  their natural transformations.
* Values: the functors from the point to `{0 < 1}` are its two objects, and there are three functors
  from `{0 < 1}` to itself.
* The objects are the homotopy coherent maps.
* It is more than the space of functors: the functors to the `n`-fold delooping of the natural
  numbers do not form an `∞`-groupoid when `n ≥ 1`.
* Its cells are globular: from the walking arrow of the first of two directions to the double
  delooping of the natural numbers there is only one class of transformations in the second
  direction.
* Equivalent sources have equivalent categories of functors.
* Symmetric monoidal functors and their transformations have underlying functors and transformations
  of these.
* It is the space of functors that the truncations of higher categories are defined with.
-/

namespace FurtherTheorems.TangleHypothesis

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherFusion.BoolOrder InftyNCat

universe u

variable {n : ℕ}

/-- The functors to an `(∞, n)`-category form an `(∞, n)`-category. -/
theorem isCompleteNFoldSegal_functorCategory (A : NUpleSimplicialSpace.{u} n)
    {C : NUpleSimplicialSpace.{u} n} (hC : IsCompleteNFoldSegal C) :
    IsCompleteNFoldSegal (functorCategory A C) :=
  Checks.FunctorSpace.isCompleteNFoldSegal_diagrams hC A

/-- **The universal property.**  There is an evaluation functor, and composition with it is a
bijection from the isomorphism classes of functors from `E` to `Fun(A, C)` to those of functors from
`E × A` to `C`, for every `(∞, n)`-category `E`. -/
theorem exists_obj_eq_functorCategory (A C : InftyNCat.{0} n) :
    ∃ F : FunctorCategory A C, F.obj.obj = functorCategory A.obj C.obj :=
  ⟨levelwiseFunctorCategory A C, rfl⟩

/-- Every functor category of the universal property is equivalent to it. -/
theorem nonempty_iso_of_functorCategory {A C : InftyNCat.{0} n} (F : FunctorCategory A C) :
    Nonempty ((levelwiseWeakEquivalences.{0} n).Q.obj F.obj ≅
      (levelwiseWeakEquivalences.{0} n).Q.obj
        ⟨functorCategory A.obj C.obj, isCompleteNFoldSegal_functorCategory A.obj C.property⟩) :=
  FunctorCategorySanity.nonempty_iso F (levelwiseFunctorCategory A C)

/-- Functors of two variables are functors to the category of functors: `Fun(B × A, C)` and
`Fun(B, Fun(A, C))` are equivalent. -/
theorem nonempty_iso_functorCategory_tensor (A B C : InftyNCat.{0} n) :
    Nonempty ((levelwiseWeakEquivalences.{0} n).Q.obj ⟨functorCategory (B.obj ⊗ A.obj) C.obj,
        isCompleteNFoldSegal_functorCategory _ C.property⟩ ≅
      (levelwiseWeakEquivalences.{0} n).Q.obj ⟨functorCategory B.obj (functorCategory A.obj C.obj),
        isCompleteNFoldSegal_functorCategory _
          (isCompleteNFoldSegal_functorCategory _ C.property)⟩) :=
  FunctorCategorySanity.nonempty_iso (levelwiseFunctorCategory (A.prodRight.obj B) C)
    (iteratedFunctorCategory (levelwiseFunctorCategory A C) (levelwiseFunctorCategory B _))

/-- The value of a functor from the walking cell of multi-index `k` at the generating cell. -/
def evalCell (C : NUpleSimplicialSpace.{u} n) (k : Fin n → SimplexCategory) :
    (functorCategory ((NUpleSimplicialSpace.cell.{u} n).obj k) C).core ⟶ C.obj (op k) :=
  coherentHom.evalAt (𝟭 _) (op k) (ULift.up (Quot.mk _ (𝟙 k)))

/-- The functors from a walking cell to an `(∞, n)`-category are its cells of that shape. -/
theorem isWeakEquivalence_evalCell {C : NUpleSimplicialSpace.{0} n} (hC : IsCompleteNFoldSegal C)
    (k : Fin n → SimplexCategory) : IsWeakEquivalence (evalCell C k) :=
  isWeakEquivalence_evalAt_cell hC k

/-- The objects are the functors: restriction along the projection from the product with the walking
object, which is a point, is an isomorphism from the homotopy coherent maps onto the objects. -/
theorem isIso_precomp_fst (A C : NUpleSimplicialSpace.{u} n) :
    IsIso (coherentNat.precomp
      (fst A (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) C :
        coherentNat A C ⟶ (functorCategory A C).core) := by
  let π := fst A (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))
  have h : ∀ l, IsIso (π.app l) := fun l => by
    rw [NatTrans.isIso_iff_isIso_app]
    intro q
    rw [isIso_iff_bijective]
    exact ⟨fun a b h => Prod.ext h (congrArg ULift.up
        ((MonoidalFunSanity.cellSet_zeroIndex_eq l a.2.down).trans
          (MonoidalFunSanity.cellSet_zeroIndex_eq l b.2.down).symm)),
      fun a => ⟨(a, ULift.up (Quot.mk _ (toZero l.unop))), rfl⟩⟩
  have : IsIso π := NatIso.isIso_of_isIso_app _
  exact MonoidalFunSanity.isIso_precomp π C

/-- A homotopy coherent map as an object of the category of functors. -/
def toObjects (A C : NUpleSimplicialSpace.{u} n) : coherentNat A C ⟶ (functorCategory A C).core :=
  coherentNat.precomp (fst A (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) C

/-- The objects are the homotopy coherent maps. -/
instance isIso_toObjects (A C : NUpleSimplicialSpace.{u} n) : IsIso (toObjects A C) :=
  isIso_precomp_fst A C

/-- Composition with a map of the targets, for functors, transformations and higher cells. -/
def compose (A : NUpleSimplicialSpace.{u} n) {C C' : NUpleSimplicialSpace.{u} n} (β : C ⟶ C') :
    functorCategory A C ⟶ functorCategory A C' where
  app _ := coherentNat.postcomp _ β
  naturality _ _ _ := coherentNat.precomp_postcomp _ β

/-- The functors from an `∞`-groupoid to `C` are those to the `∞`-groupoid that underlies `C`. -/
theorem isWeakEquivalence_compose_coreInclusion {A C : NUpleSimplicialSpace.{u} n}
    (hA : IsEssentiallyConstant A) (hC : ∀ k, SSet.KanComplex (C.obj k)) : IsWeakEquivalence
      ((compose A (NUpleSimplicialSpace.coreInclusion C)).app (op (zeroIndex n))) := by
  refine IsWeakEquivalence.of_comp_left (f := toObjects A (.const n C.core))
    (isWeakEquivalence_of_isIso _) ?_
  have h : toObjects A (.const n C.core) ≫
      (compose A (NUpleSimplicialSpace.coreInclusion C)).app (op (zeroIndex n)) =
        coherentNat.postcomp A (NUpleSimplicialSpace.coreInclusion C) ≫ toObjects A C :=
    coherentNat.precomp_postcomp _ _
  rw [h]
  exact (Checks.HigherCatDuals.isWeakEquivalence_postcomp_coreInclusion A C hA hC).comp
    (isWeakEquivalence_of_isIso (toObjects A C))

/-- Equivalent targets have equivalent categories of functors. -/
theorem isWeakEquivalence_compose (A : NUpleSimplicialSpace.{u} n)
    {C C' : NUpleSimplicialSpace.{u} n} (hC : IsCompleteNFoldSegal C)
    (hC' : IsCompleteNFoldSegal C') (β : C ⟶ C') (hβ : ∀ K, IsWeakEquivalence (β.app K))
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((compose A β).app k) :=
  coherentNat.isWeakEquivalence_postcomp _ β hβ (fun K => hC.2.1 K.unop) fun K => hC'.2.1 K.unop

/-- A symmetric monoidal functor has an underlying functor, with the same values. -/
theorem exists_underlying (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    ∃ U : symmMonoidalFun A B ⟶ functorCategory (A.obj (1 : ℕ)) (B.obj (1 : ℕ)),
      ∀ p : (A.obj (1 : ℕ)).Obj,
        U.app (op (zeroIndex n)) ≫ coherentHom.evalAt (𝟭 _) (op (zeroIndex n)) p =
          symmMonoidalFun.evalObj B p := by
  let e (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : CategoryTheory.Prod.sectR (C := SegalGamma)
      (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ ⋙ Functor.uncurry.obj B ≅ B.obj (1 : ℕ) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun g => (Category.comp_id _).trans
      ((symmMonoidalFun.uncurry_map_sectR B g).trans (Category.id_comp _).symm)
  refine ⟨coherentHom.map (CategoryTheory.Prod.sectR (C := SegalGamma) (1 : ℕ) _) rfl (e A).inv
    (e B).hom, fun p => ?_⟩
  rw [symmMonoidalFun.evalObj_eq]
  exact (coherentHom.map_evalAt _ rfl _ _ _ p).trans (Category.comp_id _)

/-- For two ordinary categories it is the category of functors from the one to the other. -/
theorem nonempty_iso_functorCategory_catSpace (J C : Type) [SmallCategory J] [SmallCategory C] :
    Nonempty (catSpace (J ⥤ C) ≅ functorCategory (catSpace J) (catSpace C)) :=
  have := FurtherNotions.FunctorCategorySpace.isIso_ofFunctors (J := J) (C := C)
  ⟨@asIso _ _ _ _ (FurtherNotions.FunctorCategorySpace.ofFunctors J C) this⟩

/-- The functors from the point to `{0 < 1}` are its two objects. -/
theorem card_π₀_functorCategory_point :
    Nat.card (SSet.π₀ (functorCategory (point 1).obj (orderCat.{0} (Fin 2)).obj).core) = 2 := by
  obtain ⟨F, hF⟩ := exists_obj_eq_functorCategory (point 1) (orderCat.{0} (Fin 2))
  exact hF ▸ FunctorCategorySanity.card_π₀_obj_point_fin_two F

/-- There are three functors from `{0 < 1}` to itself. -/
theorem card_π₀_functorCategory_fin_two :
    Nat.card (SSet.π₀ (functorCategory (orderCat.{0} (Fin 2)).obj
      (orderCat.{0} (Fin 2)).obj).core) = 3 := by
  obtain ⟨F, hF⟩ := exists_obj_eq_functorCategory (orderCat.{0} (Fin 2)) (orderCat (Fin 2))
  exact hF ▸ FunctorCategorySanity.card_π₀_obj_fin_two F

/-- The functors to the `n`-fold delooping of the natural numbers do not form an `∞`-groupoid. -/
theorem not_isEssentiallyConstant_functorCategory (hn : 0 < n) (A : NUpleSimplicialSpace.{0} n)
    (p : A.Obj) : ¬ IsEssentiallyConstant (functorCategory A (natDelooping n)) :=
  not_isEssentiallyConstant_coherentHom hn A p

/-- From the walking arrow of the first of two directions to the double delooping of the natural
numbers there is one class of transformations in the second direction. -/
theorem card_π₀_functorCategory_arrow : Nat.card (SSet.π₀ ((functorCategory
    ((NUpleSimplicialSpace.cell.{0} 2).obj ![⦋1⦌, ⦋0⦌]) (natDelooping 2)).obj
      (op ![⦋0⦌, ⦋1⦌]))) = 1 :=
  card_π₀_coherentHom_arrow_natDelooping

/-- Restriction along a map of the sources, for functors, transformations and higher cells. -/
def restrict {A A' : NUpleSimplicialSpace.{u} n} (f : A' ⟶ A) (C : NUpleSimplicialSpace.{u} n) :
    functorCategory A C ⟶ functorCategory A' C where
  app k := coherentNat.precomp (f ▷ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) C
  naturality k l g := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    rw [whisker_exchange]

/-- Equivalent sources have equivalent categories of functors. -/
theorem isWeakEquivalence_restrict {A A' : NUpleSimplicialSpace.{u} n} {f : A' ⟶ A}
    (hf : ∀ k, IsWeakEquivalence (f.app k)) {C : NUpleSimplicialSpace.{u} n}
    (hC : ∀ k, SSet.KanComplex (C.obj k)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((restrict f C).app k) :=
  HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun l => (hf l).tensor_right _) hC

/-- The underlying `n`-uple simplicial space of a `Γ`-object, as its row over `⟨1⟩`. -/
def rowOne (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    A.obj (1 : ℕ) ≅ Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ ⋙
      Functor.uncurry.obj A :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {k l} f => by
    change (A.obj (1 : ℕ)).map f ≫ 𝟙 _ =
      𝟙 _ ≫ (A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app k ≫ (A.obj (1 : ℕ)).map f
    rw [A.map_id, Category.comp_id]
    exact (Category.id_comp _).symm.trans (Category.id_comp _).symm

/-- The functor that underlies a symmetric monoidal functor, and the transformations and higher
cells that underlie the monoidal ones. -/
def ofMonoidal (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun A B ⟶ functorCategory (A.obj (1 : ℕ)) (B.obj (1 : ℕ)) :=
  coherentHom.map (Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ) rfl
    (rowOne A).hom (rowOne B).inv

/-- A natural transformation of `Γ`-objects has its component at `⟨1⟩` as underlying functor. -/
theorem ofMonoidal_ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    ((ofMonoidal A B).app (op (zeroIndex n))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      (coherentNat.precomp (fst (A.obj (1 : ℕ)) _) (B.obj (1 : ℕ))).app (op ⦋0⦌)
        (coherentNat.ofNatTrans (F.app (1 : ℕ))) := by
  refine Eq.trans ?_ (coherentNat.precomp_ofNatTrans _ _).symm
  refine (congrArg ((coherentNat.postcomp _ (rowOne B).inv).app (op ⦋0⦌))
    (coherentNat.precomp_ofNatTrans _ (Functor.whiskerLeft
      (Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ)
        (fst (Functor.uncurry.obj A) (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) ≫ Functor.uncurry.map F)))).trans
      ((coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_))
  ext k q ⟨x, c⟩
  rfl

/-- It is the space of functors that the truncations are defined with. -/
theorem functorCategory_eq_functorCells (A C : NUpleSimplicialSpace.{u} n) :
    functorCategory A C = functorCells A C :=
  rfl

end FurtherTheorems.TangleHypothesis
