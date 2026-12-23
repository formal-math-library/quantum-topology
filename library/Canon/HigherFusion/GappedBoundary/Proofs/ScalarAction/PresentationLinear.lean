/-
Products with scalars at the identity bimodule category of a finite tensor category.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.WhiskerRegular
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.TensorCat.KongZheng.Identity.RegularEval
import Canon.TensorCat.TC.Adjunction
import Canon.TensorCat.TC.Subcategory
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PairComparison

/-!
# Scalars in a presentation

In a presentation of the 3-category of finite tensor categories, products of 3-morphisms with an
endomorphism of the unit that is the scalar `z` are `z`-multiples of labels: first between the
endofunctors of a bimodule category out of vector spaces, by the unit law of composition with
the identity of vector spaces, and then between bimodule functors out of the identity bimodule
category of any finite tensor category, by its unit law as right factor.

* `HigherFusion.eq_smul_id_of_vect`, `HigherFusion.eq_smul_id_regular`: identities.
* `HigherFusion.inv_map_eq_smul_of_id`: from identities to all 2-morphisms out of a bimodule
  category.
* `HigherFusion.inv_map_eq_smul_regular`, `HigherFusion.inv_map_eq_smul_vectRegular`: the results.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor vectRegular)
open scoped Bicategory CategoryTheory.Prod MonoidalCategory.MonoidalLeftAction

noncomputable section

namespace HigherFusion

universe v₁ u₁ v₂ u₂

/-- A preadditive category equivalent to one with binary products has binary biproducts. -/
theorem hasBinaryBiproducts_of_equivalence {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Limits.HasBinaryProducts D] (F : C ⥤ D) [F.IsEquivalence] :
    Limits.HasBinaryBiproducts C :=
  have : Limits.HasBinaryProducts C := Adjunction.hasLimitsOfShape_of_equivalence F
  Limits.HasBinaryBiproducts.of_hasBinaryProducts

/-- The endofunctors of vector spaces have biproducts. -/
theorem hasBinaryBiproducts_regularVect :
    Limits.HasBinaryBiproducts (FinBimodCat.regular (FinTensorCat.vect ℂ) ⟶
      FinBimodCat.regular (FinTensorCat.vect ℂ)) := by
  have := FusionFieldTheory.isEquivalence_evalUnit_vect (k := ℂ)
    (FinBimodCat.regular (FinTensorCat.vect ℂ))
  have := (FinBimodCat.regular (FinTensorCat.vect ℂ)).isFiniteAbelian.abelian
  exact hasBinaryBiproducts_of_equivalence (FusionFieldTheory.evalUnit _)

/-- The endofunctors of a finite tensor category out of vector spaces have biproducts. -/
theorem hasBinaryBiproducts_vectRegular (E : FinTensorCat.{0, 0, 1} ℂ) :
    Limits.HasBinaryBiproducts (vectRegular E ⟶ vectRegular E) := by
  obtain ⟨F, hF, -, -⟩ := FusionFieldTheory.Colour.exists_evalEquivalence E
  have := E.isFiniteAbelian.abelian
  exact hasBinaryBiproducts_of_equivalence F

/-- The endofunctors of the identity bimodule category of a finite tensor category have
biproducts. -/
theorem hasBinaryBiproducts_regular (E : FinTensorCat.{0, 0, 1} ℂ) :
    Limits.HasBinaryBiproducts (FinBimodCat.regular E ⟶ FinBimodCat.regular E) := by
  have := E.isFiniteAbelian.abelian
  have : Limits.HasFiniteBiproducts E.carrier := Abelian.hasFiniteBiproducts
  have := CenterBiproduct.hasFiniteBiproducts (C := E.carrier)
  have : (RegularEnd.ofCenter (C := E.carrier) ℂ).IsEquivalence := inferInstance
  exact @hasBinaryBiproducts_of_equivalence _ _ _ _ _ _
    (RegularEnd.ofCenter (C := E.carrier) ℂ).inv
    (RegularEnd.ofCenter (C := E.carrier) ℂ).asEquivalence.isEquivalence_inverse

section Presentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {z : ℂ}
  (hφ : IsUnitMultiple φ (vectScalar P 1) (vectScalar P z))

include hφ

/-- Identities have products. -/
theorem exists_multiple_id {C D : FinTensorCat.{0, 0, 1} ℂ} (N : FinBimodCat ℂ C D) :
    ∃ θ₀ : (𝟙 N) ⟶ 𝟙 N,
      IsUnitMultiple φ ((threeFunctor P N N).map (𝟙 (𝟙 N))) ((threeFunctor P N N).map θ₀) := by
  obtain ⟨-, -, -, -, i, -⟩ := id hφ
  obtain ⟨θ, hθ⟩ := exists_isUnitMultiple P.monoidal φ ((threeFunctor P N N).map (𝟙 (𝟙 N)))
    ((hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (P.monoidal.2 (0 : ℕ)).1
        P.monoidal.1.isWeakEquivalence_toUnit_obj_zero _ _).some ≪≫ i)
  obtain ⟨θ₀, rfl⟩ := (threeFunctor P N N).map_surjective θ
  exact ⟨θ₀, hθ⟩

/-- Out of vector spaces the identity has the scalar as product. -/
theorem eq_smul_id_of_vect {D : FinTensorCat.{0, 0, 1} ℂ}
    (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) D) [Limits.HasBinaryBiproducts (N ⟶ N)]
    {θ₀ : (𝟙 N) ⟶ 𝟙 N}
    (hN : IsUnitMultiple φ ((threeFunctor P N N).map (𝟙 (𝟙 N))) ((threeFunctor P N N).map θ₀)) :
    θ₀ = z • 𝟙 _ := by
  have := hasBinaryBiproducts_regularVect
  refine eq_smul_of_composite P (FinBimodCat.Composite.leftUnit N) (fun β h => ?_) ?_ hN
  · refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n => ?_))
    have h₀ : MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier ⊴ₗ β.1.app n = 0 := h _ n
    exact (Iso.cancel_iso_hom_left (MonoidalCategory.MonoidalLeftAction.actionUnitIso
      (C := (FinTensorCat.vect ℂ).carrier) n) _ _).1
        ((MonoidalCategory.MonoidalLeftAction.actionUnitIso_hom_naturality (β.1.app n)).trans
          ((congrArg (· ≫ _) h₀).trans (Limits.zero_comp.trans Limits.comp_zero.symm)))
  · have h₁ : IsUnitMultiple φ
        ((threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ))
          (FinBimodCat.regular (FinTensorCat.vect ℂ))).map
            ((1 : ℂ) • 𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ)))))
        ((threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ))
          (FinBimodCat.regular (FinTensorCat.vect ℂ))).map
            (z • 𝟙 (𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ))))) := hφ
    rwa [one_smul] at h₁

/-- At the identity bimodule category the identity has the scalar as product. -/
theorem eq_smul_id_regular (E : FinTensorCat.{0, 0, 1} ℂ)
    {θ₀ : (𝟙 (FinBimodCat.regular E)) ⟶ 𝟙 (FinBimodCat.regular E)}
    (hN : IsUnitMultiple φ ((threeFunctor P _ _).map (𝟙 (𝟙 (FinBimodCat.regular E))))
      ((threeFunctor P _ _).map θ₀)) :
    θ₀ = z • 𝟙 _ := by
  have := hasBinaryBiproducts_vectRegular E
  have := hasBinaryBiproducts_regular E
  obtain ⟨θ₁, hM⟩ := exists_multiple_id P hφ (vectRegular E)
  obtain rfl := eq_smul_id_of_vect P hφ (vectRegular E) hM
  refine eq_smul_of_composite P (FinBimodCat.Composite.rightUnit (vectRegular E)) (fun β h => ?_)
    hM hN
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n => ?_))
  have h₀ : MonoidalCategory.whiskerLeft (MonoidalCategory.tensorUnit E.carrier)
      (β.1.app n : (n : E.carrier) ⟶ n) = 0 := h (MonoidalCategory.tensorUnit E.carrier) n
  exact (Iso.cancel_iso_hom_left (MonoidalCategory.leftUnitor (C := E.carrier) n) _ _).1
    ((MonoidalCategory.leftUnitor_naturality (C := E.carrier) (β.1.app n)).symm.trans
      ((congrArg (· ≫ _) h₀).trans (Limits.zero_comp.trans Limits.comp_zero.symm)))

omit hφ

/-- The whiskering of a multiple of an identity is that multiple. -/
theorem smul_id_whisker {C D : FinTensorCat.{0, 0, 1} ℂ} {N N' : FinBimodCat ℂ C D} (w : ℂ)
    {f f' : N ⟶ N'} (b : f ⟶ f') :
    (w • 𝟙 (𝟙 N)) ▷ f ≫ 𝟙 N ◁ b = (λ_ f).hom ≫ (w • b) ≫ (λ_ f').inv := by
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
  have : Functor.Linear ℂ f.toFunctor := f.isRightExactLinear.2.1
  have : f.toFunctor.Additive := f.isRightExactLinear.1
  change f.toFunctor.map (w • 𝟙 m) ≫ b.1.app m = 𝟙 _ ≫ (w • b.1.app m) ≫ 𝟙 _
  rw [f.toFunctor.map_smul, f.toFunctor.map_id, Linear.smul_comp, Category.id_comp,
    Category.id_comp, Category.comp_id]

/-- Where the identity has the scalar as product, all 2-morphisms have their multiples. -/
theorem inv_map_eq_smul_of_id {C D : FinTensorCat.{0, 0, 1} ℂ} {N N' : FinBimodCat ℂ C D}
    (hid : IsUnitMultiple φ ((threeFunctor P N N).map (𝟙 (𝟙 N)))
      ((threeFunctor P N N).map (z • 𝟙 (𝟙 N))))
    {g h : hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N'))} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    haveI := isEquivalence_threeFunctor P N N'
    (threeFunctor P N N').inv.map θ = z • (threeFunctor P N N').inv.map η := by
  have := isEquivalence_threeFunctor P N N'
  have hC := P.monoidal
  let F := threeFunctor P N N'
  let e := F.asEquivalence
  obtain ⟨i, hi⟩ := FusionFieldTheory.exists_compositionFunctor_iso P N N N'
  have hid₁ : IsUnitMultiple φ ((threeFunctor P N N).map ((1 : ℂ) • 𝟙 (𝟙 N)))
      ((threeFunctor P N N).map (z • 𝟙 (𝟙 N))) := by rwa [one_smul]
  have key : ∀ {f f' : N ⟶ N'} (b : f ⟶ f'), IsUnitMultiple φ (F.map b) (F.map (z • b)) := by
    intro f f' b
    have h₂ := hid₁.compositionFunctor hC (F.map b)
    have conj : ∀ w : ℂ, (i (𝟙 N) f).inv ≫
        (FusionFieldTheory.Core.compositionFunctor (P.one N) (P.one N) (P.one N')
          (FusionFieldTheory.isCompleteNFoldSegal_oneHom P _ _)).map
            (Prod.mkHom ((threeFunctor P N N).map (w • 𝟙 (𝟙 N))) (F.map b)) ≫
        (i (𝟙 N) f').hom = F.map (λ_ f).hom ≫ F.map (w • b) ≫ F.map (λ_ f').inv := fun w => by
      rw [← F.map_comp, ← F.map_comp, ← smul_id_whisker w b, Iso.inv_comp_eq]
      exact hi (w • 𝟙 (𝟙 N)) b
    have h₃ := h₂.comp hC (i (𝟙 N) f).inv (i (𝟙 N) f').hom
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

include hφ

/-- **Products with a scalar, out of the identity bimodule category.** -/
theorem inv_map_eq_smul_regular {E : FinTensorCat.{0, 0, 1} ℂ} {N' : FinBimodCat ℂ E E}
    {g h : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular E)) (P.one N'))}
    {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) :
    haveI := isEquivalence_threeFunctor P (FinBimodCat.regular E) N'
    (threeFunctor P (FinBimodCat.regular E) N').inv.map θ =
      z • (threeFunctor P (FinBimodCat.regular E) N').inv.map η := by
  obtain ⟨θ₀, hθ₀⟩ := exists_multiple_id P hφ (FinBimodCat.regular E)
  exact inv_map_eq_smul_of_id P (eq_smul_id_regular P hφ E hθ₀ ▸ hθ₀) H

/-- **Products with a scalar, out of a tensor category over vector spaces.** -/
theorem inv_map_eq_smul_vectRegular {E : FinTensorCat.{0, 0, 1} ℂ}
    {N' : FinBimodCat ℂ (FinTensorCat.vect ℂ) E}
    {g h : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (vectRegular E)) (P.one N'))}
    {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) :
    haveI := isEquivalence_threeFunctor P (vectRegular E) N'
    (threeFunctor P (vectRegular E) N').inv.map θ =
      z • (threeFunctor P (vectRegular E) N').inv.map η := by
  have := hasBinaryBiproducts_vectRegular E
  obtain ⟨θ₀, hθ₀⟩ := exists_multiple_id P hφ (vectRegular E)
  exact inv_map_eq_smul_of_id P (eq_smul_id_of_vect P hφ _ hθ₀ ▸ hθ₀) H

end Presentation

end HigherFusion

end
