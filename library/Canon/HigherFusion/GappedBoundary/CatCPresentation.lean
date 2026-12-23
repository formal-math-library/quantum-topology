import Canon.CategoryTheory.Monoidal.Module.Rex
import Canon.HigherCat.HoCat
import Canon.TensorCat.DeligneKelly
import Canon.TensorCat.TC.Presentation
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Data.Complex.Basic

/-!
# Presentations of the symmetric monoidal 2-category `Cat_ℂ`

Reshetikhin–Turaev theories take their values in `Cat_ℂ`: the symmetric monoidal 2-category of
finitely cocomplete `ℂ`-linear categories, right exact linear functors and natural
transformations, with the Deligne–Kelly product.  Its cells and their compositions are the
bicategory `CategoryTheory.RexCat ℂ`.  This file says when a functor `K` from Segal's category `Γ`
to 2-uple simplicial spaces, the model of a symmetric monoidal 2-category that field theories use,
is `Cat_ℂ`: it is a symmetric monoidal complete 2-fold Segal space with labels on its cells,
compatible with identities, compositions, the unit and the product.

## Main definitions

* `HigherFusion.CatCPresentation K`: `K` is presented as `Cat_ℂ`.
* `HigherFusion.IsDeligneKellyMonoidal K obj one two`: labelled cells make `K` the symmetric
  monoidal 2-category `Cat_ℂ`, with the Deligne–Kelly product.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

open TensorCat (IsHomotopyDiscrete IsUnitObj IsSymmetricTensorFamily)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

/-- An object of `Cat_ℂ`: an essentially small `ℂ`-linear category with finite colimits. -/
abbrev CatCObj : Type 2 := RexCat.{0, 0, 1} ℂ

/-- The category of finite-dimensional complex vector spaces, the unit object of `Cat_ℂ`. -/
def catCVect : CatCObj where
  carrier := FGModuleCat.{0} ℂ

/-- The functor of two variables `box` exhibits `E` as the monoidal product of `A` and `B`. -/
abbrev CatCProduct (A B E : CatCObj) : Type 1 :=
  {box : A ⥤ B ⥤ E // TensorCat.IsDeligneKellyProduct ℂ box}

/-- The 2-uple simplicial space of the cells of `K`, its value at `⟨1⟩`. -/
abbrev catCCells (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) :
    NUpleSimplicialSpace.{1} 2 :=
  K.obj (1 : ℕ)

/-- Two categories with a Deligne–Kelly product of them. -/
abbrev CatCProducts : Type 2 :=
  Σ A B E : CatCObj, CatCProduct A B E

/-- Functors `F`, `G` on the factors and `H` on the products, with isomorphisms
`H (a ⊠ b) ≅ F a ⊠ G b`, natural in the two variables, which present `H` as their product. -/
abbrev CatCProductHom (τ τ' : CatCProducts) : Type 1 :=
  Σ (F : τ.1 ⟶ τ'.1) (G : τ.2.1 ⟶ τ'.2.1) (H : τ.2.2.1 ⟶ τ'.2.2.1),
    (Functor.postcompose₂.obj H.functor).obj τ.2.2.2.1 ≅
      (((Functor.whiskeringLeft₂ _).obj F.functor).obj G.functor).obj τ'.2.2.2.1

/-- Transformations `α`, `β`, `γ` of which `γ` is, at `(a, b)`, the product `α a ⊠ β b`. -/
abbrev CatCProductHomTwo {τ τ' : CatCProducts}
    (p q : CatCProductHom τ τ') : Type 1 :=
  {s : (p.1 ⟶ q.1) × (p.2.1 ⟶ q.2.1) × (p.2.2.1 ⟶ q.2.2.1) //
    ∀ (a : τ.1) (b : τ.2.1),
      s.2.2.app ((τ.2.2.2.1.obj a).obj b) ≫ (q.2.2.2.hom.app a).app b =
        (p.2.2.2.hom.app a).app b ≫
          (Functor.uncurry.obj τ'.2.2.2.1).map (Prod.mkHom (s.1.app a) (s.2.1.app b))}

/-- A product with a product of the exchanged factors that is its flip. -/
abbrev CatCExchanges : Type 2 :=
  Σ (τ : CatCProducts) (T' : CatCProduct τ.2.1 τ.1 τ.2.2.1),
    PLift (Nonempty (τ.2.2.2.1.flip ≅ T'.1))

section

variable (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (obj : CatCObj → (catCCells K).Obj)
  (one : ∀ {A B : CatCObj}, (A ⟶ B) → ((catCCells K).homSpace (obj A) (obj B)).Obj)
  (two : ∀ {A B : CatCObj} {F G : A ⟶ B},
    (F ⟶ G) → (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj)

/-- The product clause of a presentation of `Cat_ℂ`, for given labels of the cells: `K` is a
symmetric monoidal complete 2-fold Segal space, the category of finite-dimensional vector spaces
labels a unit object, the product of objects and of 1-morphisms is the Deligne–Kelly product with
the symmetry that exchanges the two factors, and the product of 2-morphisms is that of natural
transformations. Products are read up to equivalence, none chosen; how the labels compose and
that they exhaust the cells is in the other fields of `HigherFusion.CatCPresentation`. -/
def CatCPresentation.IsDeligneMonoidal : Prop :=
  IsSymmetricMonoidalComplete K ∧ IsUnitObj K (obj catCVect) ∧
  IsSymmetricTensorFamily K (T := CatCProducts) (S := CatCProductHom) (B := CatCExchanges)
    (fun β => β.1) (fun β => ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩)
    (obj ·.1) (obj ·.2.1) (obj ·.2.2.1) (one ·.1) (one ·.2.1) (one ·.2.2.1)
    (fun β => one (𝟙 β.1.2.1)) (fun β => one (𝟙 β.1.1)) (fun β => one (𝟙 β.1.2.2.1)) ∧
  let arrow := fun {A B} (F : A ⟶ B) => objMap (homSpaceArrow _ (obj A) (obj B)) (one F)
  let square := fun {A B} {F G : A ⟶ B} (η : F ⟶ G) =>
    objMap (homSpaceMap (homSpaceArrow _ (obj A) (obj B)) (one F) (one G)) (two η)
  ∀ τ τ' : CatCProducts,
    IsSymmetricTensorFamily (K ⋙ arrowsFunctor 1) (T := CatCProductHom τ τ')
      (S := CatCProductHomTwo) (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (arrow ·.1) (arrow ·.2.1) (arrow ·.2.2.1) (square ·.1.1) (square ·.1.2.1) (square ·.1.2.2)
      (·.elim) (·.elim) (·.elim)

/-- The labelled cells make `K` the symmetric monoidal 2-category `Cat_ℂ`: categories label
objects (`obj`), right exact linear functors 1-morphisms (`one`) and natural transformations
2-morphisms (`two`), in such a way that

* identities label identities (`one_id`, `two_id`), composition along objects is composition of
  functors with horizontal composition of transformations (`composition`), and composition of
  2-morphisms is that of natural transformations (`two_comp`);
* the labels exhaust the cells (`obj_essSurj`, `one_essSurj`, `two_bijective`), the spaces of
  2-morphisms being homotopy discrete (`two_discrete`);
* two labels give equivalent cells exactly when they are equivalent: equivalent categories,
  isomorphic functors, equal transformations (`obj_equiv_iff`, `one_equiv_iff`,
  `two_bijective`);
* `K` is a symmetric monoidal complete 2-fold Segal space, the category of finite-dimensional
  vector spaces is the unit and the monoidal product of cells of every dimension is the
  Deligne–Kelly product, the symmetry exchanging the two factors (`product`).

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.4

Convention: presented, not chosen: any symmetric monoidal complete 2-fold Segal space given by the cells, compositions and product that Definition 1.7(i) states, up to invertible cells, coherence its own; that one exists is a theorem, not part of the notion; objects essentially small, a bound on size. -/
structure IsDeligneKellyMonoidal : Prop where
  /-- The identity functor labels the identity 1-morphism. -/
  one_id (A : CatCObj) : hoCat.homMk (one (𝟙 A)) = 𝟙 (hoCat.mk (obj A))
  /-- The identity transformation labels the identity 2-morphism. -/
  two_id {A B : CatCObj} (F : A ⟶ B) : hoCat.homMk (two (𝟙 F)) = 𝟙 (hoCat.mk (one F))
  /-- Composition along objects is composition of functors, with horizontal composition of
  natural transformations: composition witnesses are chosen whose sides and composite are
  identified with the labels, naturally in the transformations. -/
  composition (A B C : CatCObj) :
    let first := hoCat.map ((catCCells K).compFirst (obj A) (obj B) (obj C))
    let second := hoCat.map ((catCCells K).compSecond (obj A) (obj B) (obj C))
    let composite := hoCat.map ((catCCells K).compComposite (obj A) (obj B) (obj C))
    ∃ (t : (A ⟶ B) × (B ⟶ C) → ((catCCells K).compSpace (obj A) (obj B) (obj C)).Obj)
      (a : ∀ p, first.obj (hoCat.mk (t p)) ≅ hoCat.mk (one p.1))
      (b : ∀ p, second.obj (hoCat.mk (t p)) ≅ hoCat.mk (one p.2))
      (c : ∀ p, composite.obj (hoCat.mk (t p)) ≅ hoCat.mk (one (p.1 ≫ p.2))),
      ∀ {p q : (A ⟶ B) × (B ⟶ C)} (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2),
        ∃ u : hoCat.mk (t p) ⟶ hoCat.mk (t q),
          first.map u ≫ (a q).hom = (a p).hom ≫ hoCat.homMk (two η) ∧
          second.map u ≫ (b q).hom = (b p).hom ≫ hoCat.homMk (two θ) ∧
          composite.map u ≫ (c q).hom = (c p).hom ≫ hoCat.homMk (two ((η ▷ p.2) ≫ (q.1 ◁ θ)))
  /-- Composition of 2-morphisms is composition of natural transformations. -/
  two_comp {A B : CatCObj} {F G H : A ⟶ B} (η : F ⟶ G) (θ : G ⟶ H) :
    hoCat.homMk (two η) ≫ hoCat.homMk (two θ) = hoCat.homMk (two (η ≫ θ))
  /-- Every object is equivalent to that of a category. -/
  obj_essSurj (x : (catCCells K).Obj) : ∃ A, IsEquivalentObj _ (obj A) x
  /-- Every 1-morphism is equivalent to that of a functor. -/
  one_essSurj {A B : CatCObj} (x : ((catCCells K).homSpace (obj A) (obj B)).Obj) :
    ∃ F : A ⟶ B, IsEquivalentObj _ (one F) x
  /-- The classes of 2-morphisms are those of exactly one natural transformation. -/
  two_bijective {A B : CatCObj} (F G : A ⟶ B) :
    Function.Bijective fun η : F ⟶ G => hoCat.homMk (two η)
  /-- The objects of two categories are equivalent exactly when the categories are. -/
  obj_equiv_iff {A B : CatCObj} :
    IsEquivalentObj _ (obj A) (obj B) ↔ Nonempty (Bicategory.Equivalence A B)
  /-- The 1-morphisms of two functors are equivalent exactly when the functors are isomorphic. -/
  one_equiv_iff {A B : CatCObj} {F G : A ⟶ B} :
    IsEquivalentObj _ (one F) (one G) ↔ Nonempty (F ≅ G)
  /-- The spaces of 2-morphisms are homotopy discrete. -/
  two_discrete {A B : CatCObj} (F G : A ⟶ B) :
    IsHomotopyDiscrete
      (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).core
  /-- The monoidal structure is the Deligne–Kelly product, with vector spaces for unit. -/
  product : CatCPresentation.IsDeligneMonoidal K obj one two

end

set_option genInjectivity false in
/-- The symmetric monoidal 2-category `Cat_ℂ`, given through its cells: a presentation of a functor
`K` from Segal's category `Γ` to 2-uple simplicial spaces as that 2-category.  Essentially small
`ℂ`-linear categories with finite colimits label objects, right exact linear functors 1-morphisms
and natural transformations 2-morphisms of `K⟨1⟩`, and the labels make `K` the symmetric monoidal
2-category `Cat_ℂ` in the sense of `HigherFusion.IsDeligneKellyMonoidal`.

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.4

Convention: presented, not chosen: any symmetric monoidal complete 2-fold Segal space given by the cells, compositions and product that Definition 1.7(i) states, up to invertible cells, coherence its own; that one exists is a theorem, not part of the notion; objects essentially small, a bound on size. -/
structure CatCPresentation (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) where
  /-- The object labelled by a category. -/
  obj : CatCObj → (catCCells K).Obj
  /-- The 1-morphism labelled by a right exact linear functor. -/
  one {A B : CatCObj} : (A ⟶ B) → ((catCCells K).homSpace (obj A) (obj B)).Obj
  /-- The 2-morphism labelled by a natural transformation. -/
  two {A B : CatCObj} {F G : A ⟶ B} :
    (F ⟶ G) → (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj
  /-- The labels make `K` the symmetric monoidal 2-category `Cat_ℂ`. -/
  isCatC : IsDeligneKellyMonoidal K obj one two

namespace CatCPresentation

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

include P in
/-- A presented `Cat_ℂ` is a symmetric monoidal complete 2-fold Segal space. -/
theorem monoidal : IsSymmetricMonoidalComplete K :=
  P.isCatC.product.1

end CatCPresentation

end HigherFusion

end
