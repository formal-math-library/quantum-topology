import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.ComplexBaseChange
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedCompMonoidal

/-!
# The projection formula for K-flat complexes

If a map `S ⊗ K ⟶ N` exhibits `K` as the restriction of `N`, then for every K-flat complex `P` over
`R` the induced map `S ⊗ (K ⊗ P) ⟶ N ⊗ (S ⊗ P)` exhibits `K ⊗ P` as the restriction of
`N ⊗ (S ⊗ P)`.
-/

universe w u

open CategoryTheory Limits MonoidalCategory HomologicalComplex ModuleCat
open Functor.OplaxMonoidal
open scoped TensorProduct ChangeOfRings

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

open TensorComplexes

variable {R S : Type u} [CommRing R] [CommRing S] (α : R →+* S)

/-- The projection formula for modules, on adjoint maps. -/
lemma homEquiv_δ_tensorExtendScalarsIso {X : ModuleCat.{u} R} {Y : ModuleCat.{u} S}
    (f : (extendScalars α).obj X ⟶ Y) (M : ModuleCat.{u} R) :
    (extendRestrictScalarsAdj α).homEquiv _ _ (δ (extendScalars α) X M ≫ f ▷ _) ≫
        (tensorExtendScalarsIso α Y M).hom =
      (extendRestrictScalarsAdj α).homEquiv _ _ f ▷ M := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x m => ?_
  let y : Y := f ((1 : S) ⊗ₜ[R,α] x)
  exact (tensorExtendScalarsIso_hom_tmul Y M y 1 m).trans
    (congrArg (fun t : (restrictScalars α).obj Y => t ⊗ₜ[R] m) (one_smul S y))

attribute [local instance] complexSymmetric extendScalarsBraided complexExtendBraided
  kFlatExtendBraided

variable {α} {K P : (kFlat R).FullSubcategory} {N : (kFlat S).FullSubcategory}

/-- Extension of scalars of a tensor product of complexes, on a summand. -/
lemma map_ι_δ (i j n : ℤ) (h : i + j = n) :
    (extendScalars α).map (ιTensorObj K.obj P.obj i j n h) ≫ (δ (kFlatExtend α) K P).hom.f n =
      δ (extendScalars α) (K.obj.X i) (P.obj.X j) ≫ ιOn (extendScalars α) K.obj P.obj i j n h := by
  have e₁ : complexMuX (extendScalars α) K.obj P.obj n ≫ (δ (kFlatExtend α) K P).hom.f n = 𝟙 _ := by
    have e := congrArg (fun t => t.hom.f n) (Functor.Monoidal.μ_δ (kFlatExtend α) K P)
    refine Eq.trans ?_ e
    exact congrArg (fun t => t.f n ≫ (δ (kFlatExtend α) K P).hom.f n) (kFlatExtend_μ α K P).symm
  have e₂ := ιOn_complexMuX_assoc (extendScalars α) K.obj P.obj i j n h
    ((δ (kFlatExtend α) K P).hom.f n)
  have e₃ : ιOn (extendScalars α) K.obj P.obj i j n h = _ :=
    (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) e₁.symm).trans e₂)
  rw [e₃]
  exact (Functor.Monoidal.δ_μ_assoc (extendScalars α) _ _ _).symm

/-- The map of complexes for the projection formula. -/
def projectionHom (k : (kFlatExtend α).obj K ⟶ N) (P : (kFlat R).FullSubcategory) :
    (kFlatExtend α).obj (K ⊗ P) ⟶ N ⊗ (kFlatExtend α).obj P :=
  δ (kFlatExtend α) K P ≫ k ▷ _

/-- The adjoint of the map for the projection formula. -/
lemma adjunct_projectionHom (k : (kFlatExtend α).obj K ⟶ N) :
    adjunct α (projectionHom k P) ≫
        (CochainComplex.tensorExtendScalarsIso α N.obj P.obj).hom =
      CochainComplex.leftMap (curriedTensor (ModuleCat.{u} R)) P.obj (adjunct α k) := by
  refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun i j h => ?_
  have h₁ : ιOn (extendScalars α) K.obj P.obj i j n h ≫ (k ▷ (kFlatExtend α).obj P).hom.f n =
      (k.hom.f i ▷ (extendScalars α).obj (P.obj.X j)) ≫
        ιTensorObj N.obj ((kFlatExtend α).obj P).obj i j n h := by
    refine (ι_mapBifunctorMap _ _ _ _ i j n h).trans ?_
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _))
  have h₂ : (extendScalars α).map (ιTensorObj K.obj P.obj i j n h) ≫ (projectionHom k P).hom.f n =
      (δ (extendScalars α) (K.obj.X i) (P.obj.X j) ≫ k.hom.f i ▷ _) ≫
        ιTensorObj N.obj ((kFlatExtend α).obj P).obj i j n h := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_ι_δ i j n h)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
  have h₃ := (extendRestrictScalarsAdj α).homEquiv_naturality_left
    (ιTensorObj K.obj P.obj i j n h) ((projectionHom k P).hom.f n)
  have h₄ := CochainComplex.ι_tensorExtendHom α N.obj P.obj i j n h
  have h₅ := homEquiv_δ_tensorExtendScalarsIso α (k.hom.f i) (P.obj.X j)
  have h₆ := (extendRestrictScalarsAdj α).homEquiv_naturality_right
    (δ (extendScalars α) (K.obj.X i) (P.obj.X j) ≫ k.hom.f i ▷ _)
    (ιTensorObj N.obj ((kFlatExtend α).obj P).obj i j n h)
  have h₇ : ιTensorObj K.obj P.obj i j n h ≫ (CochainComplex.leftMap
      (curriedTensor (ModuleCat.{u} R)) P.obj (adjunct α k)).f n =
        ((extendRestrictScalarsAdj α).homEquiv _ _ (k.hom.f i) ▷ P.obj.X j) ≫
          ιTensorObj (((restrictScalars α).mapHomologicalComplex _).obj N.obj) P.obj i j n h := by
    refine (ι_mapBifunctorMap _ _ _ _ i j n h).trans ?_
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _))
  refine Eq.trans ?_ h₇.symm
  rw [← h₅]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (h₃.symm.trans ((congrArg _ h₂).trans h₆))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans (Category.assoc _ _ _).symm)

/-- The projection formula preserves universal maps. -/
lemma quasiIso_projectionHom (k : (kFlatExtend α).obj K ⟶ N) (P : (kFlat R).FullSubcategory)
    (hk : QuasiIso (adjunct α k)) : QuasiIso (adjunct α (projectionHom k P)) := by
  have h₁ := P.property.quasiIso_tensor (adjunct α k)
  rw [← adjunct_projectionHom] at h₁
  have h₂ : QuasiIso (CochainComplex.tensorExtendScalarsIso α N.obj P.obj).hom := inferInstance
  exact quasiIso_of_comp_right (hφ := h₂) (hφφ' := h₁) _ _

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} S)]

attribute [local instance] derivedMonoidal derivedSymmetric kFlatQBraided derivedPullBraided

/-- The map of the projection formula in the derived category. -/
lemma derivedPull_projection (k : (kFlatExtend α).obj K ⟶ N) (P : (kFlat R).FullSubcategory) :
    δ (derivedPull α) ((kFlatQ R).obj K) ((kFlatQ R).obj P) ≫
        (((derivedPullIso α K).hom ≫ (kFlatQ S).map k) ⊗ₘ 𝟙 _) =
      (derivedPull α).map (Functor.LaxMonoidal.μ (kFlatQ R) K P) ≫
        ((derivedPullIso α (K ⊗ P)).hom ≫ (kFlatQ S).map (projectionHom k P)) ≫
          δ (kFlatQ S) N ((kFlatExtend α).obj P) ≫ (𝟙 _ ⊗ₘ (derivedPullIso α P).inv) := by
  have e₁ := NatTrans.IsMonoidal.tensor (τ := (Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R)
    (kFlatExtend α ⋙ kFlatQ S) (derivedPull α)).hom) K P
  have e₂ : Functor.LaxMonoidal.μ (derivedPull α) ((kFlatQ R).obj K) ((kFlatQ R).obj P) ≫
      (derivedPull α).map (Functor.LaxMonoidal.μ (kFlatQ R) K P) ≫ (derivedPullIso α (K ⊗ P)).hom =
        ((derivedPullIso α K).hom ⊗ₘ (derivedPullIso α P).hom) ≫
          Functor.LaxMonoidal.μ (kFlatQ S) _ _ ≫
            (kFlatQ S).map (Functor.LaxMonoidal.μ (kFlatExtend α) K P) :=
    (Category.assoc _ _ _).symm.trans e₁
  have e₃ : Functor.LaxMonoidal.μ (kFlatExtend α) K P ≫ projectionHom k P = k ▷ _ :=
    Functor.Monoidal.μ_δ_assoc _ _ _ _
  rw [← cancel_epi (Functor.LaxMonoidal.μ (derivedPull α) _ _), Functor.Monoidal.μ_δ_assoc]
  simp only [Category.assoc]
  have e₅ := congrArg (· ≫ (kFlatQ S).map (projectionHom k P) ≫
    δ (kFlatQ S) N ((kFlatExtend α).obj P) ≫ (𝟙 _ ⊗ₘ (derivedPullIso α P).inv)) e₂
  simp only [Category.assoc] at e₅
  rw [e₅, ← Functor.map_comp_assoc, e₃, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.Monoidal.μ_δ_assoc, ← tensorHom_id]
  simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, Iso.hom_inv_id]

end ComplementaryLemmas.KernelConvolution
