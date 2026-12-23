/-
Associativity of pairings of chain complexes, read on elements.
-/
import Canon.Lemmas.ChainFactorization.ComplexMultiplication

/-!
# Associativity of pairings on elements

Pairings `X ⊗ Y ⟶ U`, `U ⊗ Z ⟶ W`, `Y ⊗ Z ⟶ V`, `X ⊗ V ⟶ W` of chain complexes of modules
associate once they do on homogeneous elements.
-/

open CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace ChainFactorization

variable {R : Type u} [CommRing R] {X Y Z U V W : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Pairings that associate on homogeneous elements associate. -/
theorem assoc_of_apply (f : X ⊗ Y ⟶ U) (g : U ⊗ Z ⟶ W) (f' : Y ⊗ Z ⟶ V) (g' : X ⊗ V ⟶ W)
    (H : ∀ {p q r n : ℕ} (h : p + q + r = n) (h' : p + (q + r) = n) (x : X.X p) (y : Y.X q)
      (z : Z.X r),
      (g.f n).hom ((HomologicalComplex.ιTensorObj U Z (p + q) r n h).hom
        ((f.f (p + q)).hom ((HomologicalComplex.ιTensorObj X Y p q (p + q) rfl).hom (x ⊗ₜ y))
          ⊗ₜ z)) =
      (g'.f n).hom ((HomologicalComplex.ιTensorObj X V p (q + r) n h').hom
        (x ⊗ₜ (f'.f (q + r)).hom
          ((HomologicalComplex.ιTensorObj Y Z q r (q + r) rfl).hom (y ⊗ₜ z))))) :
    (f ▷ Z) ≫ g = (α_ X Y Z).hom ≫ (X ◁ f') ≫ g' := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  have hpq : p + q + r = n := h
  have hqr : p + (q + r) = n := by omega
  have eL : HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
        (curriedTensor (ModuleCat R)) X Y Z (.down ℕ) (.down ℕ) p q r n h ≫ (f ▷ Z).f n =
      ((HomologicalComplex.ιTensorObj X Y p q (p + q) rfl ≫ f.f (p + q)) ▷ Z.X r) ≫
        HomologicalComplex.ιTensorObj U Z (p + q) r n hpq := by
    rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl hpq,
      Category.assoc, MonoidalCategory.comp_whiskerRight, Category.assoc]
    congr 1
    refine (HomologicalComplex.ι_mapBifunctorMap f (𝟙 Z) (curriedTensor _) (.down ℕ)
      (p + q) r n hpq).trans ?_
    simp
  have eR : HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
        (curriedTensor (ModuleCat R)) X Y Z (.down ℕ) (.down ℕ) p q r n h ≫
          (α_ X Y Z).hom.f n ≫ (X ◁ f').f n =
      (α_ (X.X p) (Y.X q) (Z.X r)).hom ≫
        (X.X p ◁ (HomologicalComplex.ιTensorObj Y Z q r (q + r) rfl ≫ f'.f (q + r))) ≫
          HomologicalComplex.ιTensorObj X V p (q + r) n hqr := by
    rw [associator_hom_f, HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
    congr 1
    rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ (ComplexShape.down ℕ) _ _ p q r (q + r) n
      rfl hqr, MonoidalCategory.whiskerLeft_comp]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    congr 1
    refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 X) f' (curriedTensor _) (.down ℕ)
      p (q + r) n hqr).trans ?_
    simp
  simp only [HomologicalComplex.comp_f]
  conv_rhs => rw [← Category.assoc ((α_ X Y Z).hom.f n), ← Category.assoc]
  rw [← Category.assoc, eL, eR]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply TensorProduct.ext
  ext x y z
  exact H hpq hqr x y z

end ChainFactorization

end
