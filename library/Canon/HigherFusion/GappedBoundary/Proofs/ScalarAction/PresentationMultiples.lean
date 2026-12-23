/-
Multiples of 3-morphisms out of the unit 1-morphism in a presentation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.UniversalOfAdjunction
import Canon.FusionFieldTheory.Framed.Proofs.LabelsComposition
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Vertical
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.RegularHom

/-!
# Multiples in a presentation

In a presentation of the 3-category of finite tensor categories the 3-morphisms between
2-morphisms out of the identity bimodule category of vector spaces into a bimodule category `M`
are, through evaluation at the one-dimensional space, the morphisms of `M`. Composition with a
2-morphism takes products with an endomorphism of the unit to such products, so a product with
the scalar `z` becomes `z` times a morphism of `M`.

* `HigherFusion.IsUnitMultiple.compositionFunctor`: composition takes products to products.
* `HigherFusion.exists_equivalence_multiples`: the equivalence with `M`, linear for the products.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory
open scoped Bicategory CategoryTheory.Prod

noncomputable section

namespace HigherFusion

section Composition

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

/-- Composition with a fixed 2-morphism after takes products to products. -/
theorem IsUnitMultiple.compositionFunctor (hC : IsSymmetricMonoidalComplete C)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ)
    {l l' : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f'')} (ξ : l ⟶ l') :
    IsUnitMultiple φ
      ((Core.compositionFunctor f f' f'' (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)).map
        (Prod.mkHom η ξ))
      ((Core.compositionFunctor f f' f'' (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)).map
        (Prod.mkHom θ ξ)) := by
  have := Core.isEquivalence_witnessPair f f' f'' (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)
  let e := (Core.witnessPair f f' f'').asEquivalence
  have hp : ∀ (μ : g ⟶ h), (Core.witnessPair f f' f'').map (e.inverse.map (Prod.mkHom μ ξ)) =
      e.counit.app _ ≫ Prod.mkHom μ ξ ≫ e.counitInv.app _ := fun μ => e.fun_inv_map _ _ _
  refine (isUnitMultiple_compComposite hC (e.inverse.map (Prod.mkHom η ξ))
    (e.inverse.map (Prod.mkHom θ ξ)) φ).1
    ((congrArg Prod.snd (hp η)).trans (congrArg Prod.snd (hp θ)).symm) ?_
  rw [show (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map
      (e.inverse.map (Prod.mkHom η ξ)) = _ from congrArg Prod.fst (hp η),
    show (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map
      (e.inverse.map (Prod.mkHom θ ξ)) = _ from congrArg Prod.fst (hp θ)]
  exact H.comp hC _ _

end Composition

section Presentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))

/-- The product of a scalar label with a transformation is its multiple. -/
theorem scalarLabel_whisker (z : ℂ)
    {f f' : FinBimodCat.regular (FinTensorCat.vect ℂ) ⟶ M} (b : f ⟶ f') :
    scalarLabel z ▷ f ≫ 𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ)) ◁ b =
      (λ_ f).hom ≫ (z • b) ≫ (λ_ f').inv := by
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
  have : Functor.Linear ℂ f.toFunctor := f.isRightExactLinear.2.1
  have : f.toFunctor.Additive := f.isRightExactLinear.1
  change f.toFunctor.map (z • 𝟙 m) ≫ b.1.app m = 𝟙 _ ≫ (z • b.1.app m) ≫ 𝟙 _
  rw [f.toFunctor.map_smul, f.toFunctor.map_id, Linear.smul_comp, Category.id_comp,
    Category.id_comp, Category.comp_id]

/-- A product with the scalar `z` is carried to `z` times the label. -/
theorem inv_map_eq_smul {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {z : ℂ} (hφ : IsUnitMultiple φ (vectScalar P 1) (vectScalar P z))
    {g h : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect ℂ)))
      (P.one M))} {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) :
    haveI := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M
    (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M).inv.map θ =
      z • (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M).inv.map η := by
  have := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M
  have hC := P.monoidal
  let R := FinBimodCat.regular (FinTensorCat.vect ℂ)
  let F := threeFunctor P R M
  let e := F.asEquivalence
  obtain ⟨i, hi⟩ := exists_compositionFunctor_iso P R R M
  have key : ∀ {f f' : R ⟶ M} (b : f ⟶ f'), IsUnitMultiple φ (F.map b) (F.map (z • b)) := by
    intro f f' b
    have h₂ := hφ.compositionFunctor hC (F.map b)
    have conj : ∀ w : ℂ, (i (𝟙 R) f).inv ≫
        (Core.compositionFunctor (P.one R) (P.one R) (P.one M)
          (isCompleteNFoldSegal_oneHom P _ _)).map (Prod.mkHom (vectScalar P w) (F.map b)) ≫
        (i (𝟙 R) f').hom = F.map (λ_ f).hom ≫ F.map (w • b) ≫ F.map (λ_ f').inv := fun w => by
      rw [← F.map_comp, ← F.map_comp, ← scalarLabel_whisker M w b, Iso.inv_comp_eq]
      exact hi (scalarLabel w) b
    have h₃ := h₂.comp hC (i (𝟙 R) f).inv (i (𝟙 R) f').hom
    have h₄ := (conj 1 ▸ conj z ▸ h₃ : IsUnitMultiple φ
      (F.map (λ_ f).hom ≫ F.map ((1 : ℂ) • b) ≫ F.map (λ_ f').inv)
      (F.map (λ_ f).hom ≫ F.map (z • b) ≫ F.map (λ_ f').inv)).comp hC
        (F.map (λ_ f).inv) (F.map (λ_ f').hom)
    rw [one_smul] at h₄
    simpa only [Category.assoc, ← F.map_comp, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using h₄
  have h₅ := H.comp hC (e.counit.app g) (e.counitInv.app h)
  rw [← e.fun_inv_map, ← e.fun_inv_map] at h₅
  exact F.map_injective (h₅.unique hC (key _))

/-- Evaluation at the one-dimensional space is an equivalence. -/
theorem isEquivalence_evalAt_unit :
    (ArrowModule.evalAt M (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
      (MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier)).IsEquivalence := by
  let o : (FinBimodCat.regular (FinTensorCat.vect ℂ)).carrier :=
    MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier
  have : (ArrowModule.orbit o).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (NatIso.ofComponents (fun c : (FinTensorCat.vect ℂ).carrier =>
        (MonoidalCategory.leftUnitor c).symm)
        fun {c d : (FinTensorCat.vect ℂ).carrier} g =>
          MonoidalCategory.leftUnitor_inv_naturality g :
        𝟭 (FinTensorCat.vect ℂ).carrier ≅ ArrowModule.orbit o)
      (CategoryTheory.Equivalence.refl (C := (FinTensorCat.vect ℂ).carrier)).isEquivalence_functor
  exact { faithful := ArrowModule.faithful_evalAt (N := M) o
          full := ArrowModule.full_evalAt (N := M) o
          essSurj := ⟨fun q => by
            obtain ⟨χ, ⟨i⟩⟩ := exists_bimoduleFunctor_unit_iso M q
            exact ⟨χ, ⟨i⟩⟩⟩ }

/-- The 2-morphisms out of the identity bimodule category of vector spaces into `M` form a
category equivalent to `M`, products with scalars going to multiples. -/
theorem exists_equivalence_multiples :
    ∃ G : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect ℂ)))
        (P.one M)) ⥤ M.carrier,
      G.IsEquivalence ∧
        ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) (z : ℂ),
          IsUnitMultiple φ (vectScalar P 1) (vectScalar P z) →
            ∀ {g h} (η θ : g ⟶ h), IsUnitMultiple φ η θ → G.map θ = z • G.map η := by
  have := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M
  have := isEquivalence_evalAt_unit M
  refine ⟨(threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M).inv ⋙
    ArrowModule.evalAt M (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
      (MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier), inferInstance,
    fun {_} φ z hφ {g h} η θ H => ?_⟩
  rw [Functor.comp_map, inv_map_eq_smul P M hφ H]
  rfl

end Presentation

end HigherFusion

end
