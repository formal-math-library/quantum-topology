/-
Products of bimodule transformations between products of centred bimodule functors.
-/
import Canon.BraidedDualizability.ProductDiagram
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.LineatorGenerators
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.PrTensor.CentralProduct
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Products of 4-morphisms

Between two products of bimodule functors, the components `α m ⊠ β n` at the objects `m ⊠ n`
extend to one natural transformation, and the lineators need only be compared on the objects
`a₁ ⊠ a₂` acting on the objects `m ⊠ n`.

* `BraidedDualizability.exists_productTransformation`: the product of two transformations.
* `BraidedDualizability.exists_isProductDiagram_arrow`: between products of centred bimodule
  functors it forms, with its two factors, a product diagram of their bimodule functors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Section 3.
-/

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace BraidedDualizability

variable {k : Type u} [Field k]

section Bimod

variable {A₁ A₂ A B₁ B₂ B : TensCat k} {M M' : BimodCatB A₁ B₁} {N N' : BimodCatB A₂ B₂}
  {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B} {P P' : BimodCatB A B}
  {E : BimodCatB.ExternalProduct M N TA TB P} {E' : BimodCatB.ExternalProduct M' N' TA TB P'}

/-- Two bimodule transformations have a product between given products of their sources and of
their targets. -/
theorem exists_productTransformation {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
    {e : BimodCatB.ProductComparison E E' F G H}
    {e' : BimodCatB.ProductComparison E E' F' G' H'}
    (he : BimodCatB.IsProductVia E E' F G H e) (he' : BimodCatB.IsProductVia E E' F' G' H' e')
    (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', BimodCatB.IsProductTransformation E E' e e' α β γ := by
  have := P'.isLocallyPresentable
  have hH := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H
  have hH' := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H'
  obtain ⟨γ, hγ⟩ := E.isDeligneKellyProduct.exists_natTrans_app hH hH'
    (fun m n => (e m n).hom ≫
      ((E'.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)) ≫
          (e' m n).inv) (by
      intro m m' n n' f g
      have h₃ := TensorCat.curry_map_square E'.functor (α.1.naturality f) (β.1.naturality g)
      simp only [Category.assoc] at h₃
      rw [← cancel_mono (e' m' n').hom]
      simp only [Category.assoc]
      rw [he'.1 f g, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
        reassoc_of% (he.1 f g), h₃])
  have hγ' : ∀ m n, γ.app ((E.functor.obj m).obj n) ≫ (e' m n).hom = (e m n).hom ≫
      (E'.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n) := fun m n => by
    rw [hγ m n]
    simp
  have hleft := PrTensorLemmas.δₗ_comp_actionHomRight_eq_of_generators
    (T := Functor.curry.obj TA.functor) TA.isDeligneKellyProduct E.isDeligneKellyProduct
    P.leftAction_bilinear P'.leftAction_bilinear hH hH' γ (by
      intro a₁ a₂ m n
      change δₗ H.toBimoduleFunctor.toFunctor (TA.functor.obj (a₁, a₂))
            ((E.functor.obj m).obj n) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ γ.app ((E.functor.obj m).obj n)) =
        γ.app (TA.functor.obj (a₁, a₂) ⊙ₗ (E.functor.obj m).obj n) ≫
          δₗ H'.toBimoduleFunctor.toFunctor (TA.functor.obj (a₁, a₂))
            ((E.functor.obj m).obj n)
      have hnat := γ.naturality (E.leftIso a₁ a₂ m n).hom
      have hsq := TensorCat.curry_map_square E'.functor (α.2.1 a₁ m) (β.2.1 a₂ n)
      have h₀ := E'.leftIso_naturality (𝟙 a₁) (𝟙 a₂) (α.1.app m) (β.1.app n)
      rw [show TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 (TA.functor.obj (a₁, a₂)) from
        TA.functor.map_id (a₁, a₂), MonoidalLeftAction.id_actionHom,
        MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom] at h₀
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.leftIso a₁ a₂ m n).hom),
        ← cancel_mono (TA.functor.obj (a₁, a₂) ⊴ₗ (e' m n).hom), ← Category.assoc _ (γ.app _),
        hnat]
      simp only [Category.assoc]
      rw [he'.2.1 a₁ a₂ m n, reassoc_of% (hγ' (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)),
        ← MonoidalLeftAction.actionHomRight_comp, hγ' m n,
        MonoidalLeftAction.actionHomRight_comp, reassoc_of% (he.2.1 a₁ a₂ m n), ← h₀,
        reassoc_of% hsq])
  have hright := PrTensorLemmas.δᵣ_comp_actionHomLeft_eq_of_generators
    (T := Functor.curry.obj TB.functor) TB.isDeligneKellyProduct E.isDeligneKellyProduct
    P.rightAction_bilinear P'.rightAction_bilinear hH hH' γ (by
      intro m n b₁ b₂
      change δᵣ H.toBimoduleFunctor.toFunctor ((E.functor.obj m).obj n)
            (TB.functor.obj (b₁, b₂)) ≫
          (γ.app ((E.functor.obj m).obj n) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        γ.app ((E.functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)) ≫
          δᵣ H'.toBimoduleFunctor.toFunctor ((E.functor.obj m).obj n)
            (TB.functor.obj (b₁, b₂))
      have hnat := γ.naturality (E.rightIso m n b₁ b₂).hom
      have hsq := TensorCat.curry_map_square E'.functor (α.2.2 m b₁) (β.2.2 n b₂)
      have h₀ := E'.rightIso_naturality (α.1.app m) (β.1.app n) (𝟙 b₁) (𝟙 b₂)
      rw [show TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 (TB.functor.obj (b₁, b₂)) from
        TB.functor.map_id (b₁, b₂), MonoidalRightAction.actionHom_id,
        MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id] at h₀
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.rightIso m n b₁ b₂).hom),
        ← cancel_mono ((e' m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)), ← Category.assoc _ (γ.app _),
        hnat]
      simp only [Category.assoc]
      rw [he'.2.2 m n b₁ b₂, reassoc_of% (hγ' (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)),
        ← MonoidalRightAction.comp_actionHomLeft, hγ' m n,
        MonoidalRightAction.comp_actionHomLeft, reassoc_of% (he.2.2 m n b₁ b₂), ← h₀,
        reassoc_of% hsq])
  exact ⟨⟨γ, hleft, hright⟩, he, he', hγ'⟩

end Bimod

variable {X X' XX Y Y' YY : BrTensCat k} {C D : CentralAlg X Y}
  {C' D' : CentralAlg X' Y'} {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {PC : CentralAlg.Product C C' PX PY CC}
  {PD : CentralAlg.Product D D' PX PY DD} {M N : CenteredBimod C D}
  {M' N' : CenteredBimod C' D'} {Q R : CenteredBimod CC DD}
  {E : CenteredBimod.Product M M' PC PD Q} {E' : CenteredBimod.Product N N' PC PD R}

/-- Two bimodule transformations between the factors of two products of centred bimodule
functors have a product between these products: the three arrows form a product diagram. -/
theorem exists_isProductDiagram_arrow {F F' : M ⟶ N} {G G' : M' ⟶ N'} {H H' : Q ⟶ R}
    (hH : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F.toHom G.toHom
      H.toHom)
    (hH' : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F'.toHom G'.toHom
      H'.toHom)
    (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', IsProductDiagram E.toExternalProduct E'.toExternalProduct
      (ComposableArrows.mk₁ (X₀ := F.toHom) (X₁ := F'.toHom) α)
      (ComposableArrows.mk₁ (X₀ := G.toHom) (X₁ := G'.toHom) β)
      (ComposableArrows.mk₁ (X₀ := H.toHom) (X₁ := H'.toHom) γ) := by
  obtain ⟨e, he⟩ := hH
  obtain ⟨e', he'⟩ := hH'
  obtain ⟨γ, hγ⟩ := exists_productTransformation he he' α β
  refine ⟨γ, Fin.cases e fun i => Fin.cases e' (fun i => i.elim0) i, ?_⟩
  intro i j s
  fin_cases i <;> fin_cases j
  · obtain rfl : s = 𝟙 _ := Subsingleton.elim _ _
    simp only [CategoryTheory.Functor.map_id]
    refine ⟨he, he, fun m n => ?_⟩
    change 𝟙 _ ≫ _ = _ ≫ (E'.toExternalProduct.functor.map (𝟙 _)).app _ ≫
      (E'.toExternalProduct.functor.obj _).map (𝟙 _)
    simp
  · exact hγ
  · exact absurd (leOfHom s) (by decide)
  · obtain rfl : s = 𝟙 _ := Subsingleton.elim _ _
    simp only [CategoryTheory.Functor.map_id]
    refine ⟨he', he', fun m n => ?_⟩
    change 𝟙 _ ≫ _ = _ ≫ (E'.toExternalProduct.functor.map (𝟙 _)).app _ ≫
      (E'.toExternalProduct.functor.obj _).map (𝟙 _)
    simp

end BraidedDualizability
