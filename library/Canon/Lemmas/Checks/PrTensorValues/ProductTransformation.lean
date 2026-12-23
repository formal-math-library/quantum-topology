/-
The Deligne–Kelly product of bimodule transformations and horizontal composition.
-/
import Canon.PrTensor.ExternalProduct

/-!
# Products of bimodule transformations and horizontal composition

The monoidal product of the 3-morphisms of the Morita theory of tensor categories is that of
`Pr`, where the product of natural transformations is functorial for both compositions. This file
treats the composition along a common 1-morphism, horizontal composition.

## Main statements

* `Checks.ProductTransformation.isProductVia_comp`: composites of products of functors are
  products of the composites.
* `Checks.ProductTransformation.isProductTransformation_hcomp`: the horizontal composite of two
  products of transformations is the product of the horizontal composites.
-/

universe u

namespace Checks.ProductTransformation

open CategoryTheory MonoidalCategory PrTensor PrTensor.BimodCatB Bicategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k} {M M' M'' : BimodCatB A₁ B₁}
  {N N' N'' : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B}
  {P P' P'' : BimodCatB A B} {E : ExternalProduct M N TA TB P}
  {E' : ExternalProduct M' N' TA TB P'} {E'' : ExternalProduct M'' N'' TA TB P''}

/-- The isomorphisms `H' (H (m ⊠ n)) ≅ H' (F m ⊠ G n) ≅ F' (F m) ⊠ G' (G n)`. -/
def compComparison {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'} {F' : M' ⟶ M''} {G' : N' ⟶ N''}
    {H' : P' ⟶ P''} (e : ProductComparison E E' F G H) (e' : ProductComparison E' E'' F' G' H') :
    ProductComparison E E'' (F ≫ F') (G ≫ G') (H ≫ H') := fun m n =>
  H'.toBimoduleFunctor.toFunctor.mapIso (e m n) ≪≫
    e' (F.toBimoduleFunctor.toFunctor.obj m) (G.toBimoduleFunctor.toFunctor.obj n)

/-- These isomorphisms present the composite of two products of functors as the product of the
composites. -/
theorem isProductVia_comp {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'} {F' : M' ⟶ M''} {G' : N' ⟶ N''}
    {H' : P' ⟶ P''} {e : ProductComparison E E' F G H} {e' : ProductComparison E' E'' F' G' H'}
    (he : IsProductVia E E' F G H e) (he' : IsProductVia E' E'' F' G' H' e') :
    IsProductVia E E'' (F ≫ F') (G ≫ G') (H ≫ H') (compComparison e e') := by
  obtain ⟨hn, hl, hr⟩ := he
  obtain ⟨hn', hl', hr'⟩ := he'
  have nat {m m' : M'.carrier} {n n' : N'.carrier} (f : m ⟶ m') (g : n ⟶ n') :
      H'.toBimoduleFunctor.toFunctor.map ((E'.functor.map f).app n) ≫
          H'.toBimoduleFunctor.toFunctor.map ((E'.functor.obj m').map g) ≫ (e' m' n').hom =
        (e' m n).hom ≫ (E''.functor.map (F'.toBimoduleFunctor.toFunctor.map f)).app _ ≫
          (E''.functor.obj _).map (G'.toBimoduleFunctor.toFunctor.map g) := by
    simpa using hn' f g
  refine ⟨fun f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · have h := congrArg H'.toBimoduleFunctor.toFunctor.map (hn f g)
    simp only [Functor.map_comp] at h
    simp [compComparison, reassoc_of% h, nat]
  · have h := congrArg H'.toBimoduleFunctor.toFunctor.map (hl a₁ a₂ m n)
    simp only [Functor.map_comp] at h
    simp only [compComparison, comp_toBimoduleFunctor, TensorCat.BimoduleFunctor.comp_obj,
      TensorCat.BimoduleFunctor.comp_map, TensorCat.BimoduleFunctor.δₗ_comp, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      Functor.map_comp, NatTrans.comp_app]
    have nat := nat (δₗ F.toBimoduleFunctor.toFunctor a₁ m) (δₗ G.toBimoduleFunctor.toFunctor a₂ n)
    rw [← δₗ_naturality_right_assoc, reassoc_of% h, hl', reassoc_of% nat,
      NatTrans.naturality_assoc]
  · have h := congrArg H'.toBimoduleFunctor.toFunctor.map (hr m n b₁ b₂)
    simp only [Functor.map_comp] at h
    simp only [compComparison, comp_toBimoduleFunctor, TensorCat.BimoduleFunctor.comp_obj,
      TensorCat.BimoduleFunctor.comp_map, TensorCat.BimoduleFunctor.δᵣ_comp, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft,
      Functor.map_comp, NatTrans.comp_app]
    have nat := nat (δᵣ F.toBimoduleFunctor.toFunctor m b₁) (δᵣ G.toBimoduleFunctor.toFunctor n b₂)
    rw [← δᵣ_naturality_left_assoc, reassoc_of% h, hr', reassoc_of% nat,
      NatTrans.naturality_assoc]

/-- The horizontal composite of two products of transformations is the product of the horizontal
composites: the monoidal product of `Pr` is functorial for both compositions. -/
theorem isProductTransformation_hcomp {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : P ⟶ P'} {α : F ⟶ F₁}
    {β : G ⟶ G₁} {γ : H ⟶ H₁} {e : ProductComparison E E' F G H}
    {e₁ : ProductComparison E E' F₁ G₁ H₁} (h : IsProductTransformation E E' e e₁ α β γ)
    {F' F₁' : M' ⟶ M''} {G' G₁' : N' ⟶ N''} {H' H₁' : P' ⟶ P''} {α' : F' ⟶ F₁'} {β' : G' ⟶ G₁'}
    {γ' : H' ⟶ H₁'} {e' : ProductComparison E' E'' F' G' H'}
    {e₁' : ProductComparison E' E'' F₁' G₁' H₁'}
    (h' : IsProductTransformation E' E'' e' e₁' α' β' γ') :
    IsProductTransformation E E'' (compComparison e e') (compComparison e₁ e₁')
      (α ▷ F' ≫ F₁ ◁ α') (β ▷ G' ≫ G₁ ◁ β') (γ ▷ H' ≫ H₁ ◁ γ') := by
  refine ⟨isProductVia_comp h.1 h'.1, isProductVia_comp h.2.1 h'.2.1, fun m n => ?_⟩
  have hγ := congrArg H'.toBimoduleFunctor.toFunctor.map (h.2.2 m n)
  simp only [Functor.map_comp] at hγ
  have nat := h'.1.1 (α.1.app m) (β.1.app n)
  simp only [Functor.map_comp, Category.assoc] at nat
  change (H'.toBimoduleFunctor.toFunctor.map (γ.1.app _) ≫ γ'.1.app _) ≫
      H₁'.toBimoduleFunctor.toFunctor.map (e₁ m n).hom ≫ (e₁' _ _).hom =
    (H'.toBimoduleFunctor.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ≫
      (E''.functor.map (F'.toBimoduleFunctor.toFunctor.map (α.1.app m) ≫ α'.1.app _)).app _ ≫
        (E''.functor.obj _).map (G'.toBimoduleFunctor.toFunctor.map (β.1.app n) ≫ β'.1.app _)
  rw [Category.assoc, ← NatTrans.naturality_assoc, h'.2.2, reassoc_of% hγ, reassoc_of% nat,
    NatTrans.naturality_assoc]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

end Checks.ProductTransformation
