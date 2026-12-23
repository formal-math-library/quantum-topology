import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedComp
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.MonoidalTransformation

/-!
# Derived inverse images along compositions, as monoidal functors

The isomorphism between the derived inverse image along a composition of maps of commutative rings
and the composition of the derived inverse images respects tensor products.
-/

universe w w' w'' u

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open Functor.LaxMonoidal Functor.OplaxMonoidal TensorProduct ChangeOfRings

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T)

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars along a composition respects tensor products. -/
lemma extendScalarsComp_δ (M N : ModuleCat.{u} R) :
    (ModuleCat.extendScalarsComp φ ψ).hom.app (M ⊗ N) ≫
        δ (ModuleCat.extendScalars φ ⋙ ModuleCat.extendScalars ψ) M N =
      δ (ModuleCat.extendScalars (ψ.comp φ)) M N ≫
        ((ModuleCat.extendScalarsComp φ ψ).hom.app M ⊗ₘ
          (ModuleCat.extendScalarsComp φ ψ).hom.app N) := by
  refine ((ModuleCat.extendRestrictScalarsAdj (ψ.comp φ)).homEquiv _ _).injective
    (ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_)
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  refine (congrArg (ConcreteCategory.hom
    (δ (ModuleCat.extendScalars φ ⋙ ModuleCat.extendScalars ψ) M N))
      (ModuleCat.extendScalarsComp_hom_app_one_tmul φ ψ (M ⊗ N) (m ⊗ₜ n))).trans ?_
  exact (congrArg₂ (fun (a : (ModuleCat.extendScalars φ ⋙ ModuleCat.extendScalars ψ).obj M)
    (b : (ModuleCat.extendScalars φ ⋙ ModuleCat.extendScalars ψ).obj N) => a ⊗ₜ[T] b)
      (ModuleCat.extendScalarsComp_hom_app_one_tmul φ ψ M m)
      (ModuleCat.extendScalarsComp_hom_app_one_tmul φ ψ N n)).symm

/-- The structure map from the extension of `R` to `S`. -/
lemma extendScalars_η_tmul (r : R) :
    (ConcreteCategory.hom (η (ModuleCat.extendScalars φ))) ((1 : S) ⊗ₜ[R,φ] r) = φ r := by
  let := φ.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid_tmul (R := R) (A := S) r (1 : S)).trans
    (Algebra.algebraMap_eq_smul_one r).symm

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars along a composition respects units. -/
lemma extendScalarsComp_η :
    (ModuleCat.extendScalarsComp φ ψ).hom.app (𝟙_ (ModuleCat.{u} R)) ≫
        η (ModuleCat.extendScalars φ ⋙ ModuleCat.extendScalars ψ) =
      η (ModuleCat.extendScalars (ψ.comp φ)) := by
  refine ((ModuleCat.extendRestrictScalarsAdj (ψ.comp φ)).homEquiv _ _).injective
    (ModuleCat.hom_ext (LinearMap.ext fun (r : R) => ?_))
  refine (congrArg (ConcreteCategory.hom
    (η (ModuleCat.extendScalars φ ⋙ ModuleCat.extendScalars ψ)))
      (ModuleCat.extendScalarsComp_hom_app_one_tmul φ ψ (𝟙_ (ModuleCat.{u} R)) r)).trans ?_
  refine (congrArg (fun s : S => (ConcreteCategory.hom (η (ModuleCat.extendScalars ψ)))
    ((1 : T) ⊗ₜ[S,ψ] s)) (extendScalars_η_tmul φ r)).trans ?_
  exact (extendScalars_η_tmul ψ (φ r)).trans (extendScalars_η_tmul (ψ.comp φ) r).symm

/-- Extension of scalars along a composition is a monoidal isomorphism. -/
instance : (ModuleCat.extendScalarsComp φ ψ).hom.IsMonoidal :=
  isMonoidal_of_oplax _ (extendScalarsComp_η φ ψ) (extendScalarsComp_δ φ ψ)

attribute [local instance] complexSymmetric extendScalarsBraided complexExtendBraided
  kFlatExtendBraided

/-- The structure map of units for extension of scalars of K-flat complexes. -/
lemma kFlatExtend_ε : (ε (kFlatExtend φ)).hom = complexEps (ModuleCat.extendScalars φ) :=
  (congrArg (complexEps (ModuleCat.extendScalars φ) ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _)

/-- The structure map of tensor products for extension of scalars of K-flat complexes. -/
lemma kFlatExtend_μ (K L : (kFlat R).FullSubcategory) :
    (μ (kFlatExtend φ) K L).hom = complexMu (ModuleCat.extendScalars φ) K.obj L.obj :=
  (congrArg (complexMu (ModuleCat.extendScalars φ) K.obj L.obj ≫ ·)
    (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- Extension of scalars of K-flat complexes along a composition is a monoidal isomorphism. -/
instance : (kFlatExtendComp φ ψ).hom.IsMonoidal where
  unit := (kFlat T).ι.map_injective <| by
    have h := complexEps_comp (ModuleCat.extendScalarsComp φ ψ).hom
    rw [← kFlatExtend_ε, ← kFlatExtend_ε, ← kFlatExtend_ε] at h
    exact h
  tensor K L := (kFlat T).ι.map_injective <| by
    have h := complexMu_comp (ModuleCat.extendScalarsComp φ ψ).hom K.obj L.obj
    rw [← kFlatExtend_μ, ← kFlatExtend_μ] at h
    exact h.trans (congrArg (fun f => _ ≫ f ≫ _)
      (kFlatExtend_μ ψ ((kFlatExtend φ).obj K) ((kFlatExtend φ).obj L)).symm)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  [HasDerivedCategory.{w''} (ModuleCat.{u} T)]

attribute [local instance] derivedMonoidal derivedSymmetric kFlatQBraided derivedPullBraided

/-- The derived inverse image extends scalars of K-flat complexes, as a monoidal functor. -/
instance : (Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend φ ⋙ kFlatQ S)
    (derivedPull φ)).hom.IsMonoidal :=
  Localization.Monoidal.lifting_isMonoidal _ _ _ _

/-- The composition of two derived inverse images on K-flat complexes, as a monoidal functor. -/
instance : (kFlatPullComp φ ψ).hom.IsMonoidal :=
  isMonoidal_comp (τ := ((kFlatQ R).associator (derivedPull φ) (derivedPull ψ)).inv)
    inferInstance <| isMonoidal_comp (τ := Functor.whiskerRight (Localization.Lifting.iso (kFlatQ R)
      (kFlatQuasiIso R) (kFlatExtend φ ⋙ kFlatQ S) (derivedPull φ)).hom (derivedPull ψ))
    inferInstance <| isMonoidal_comp
      (τ := ((kFlatExtend φ).associator (kFlatQ S) (derivedPull ψ)).hom)
    inferInstance <| isMonoidal_comp (τ := (kFlatExtend φ).whiskerLeft (Localization.Lifting.iso
      (kFlatQ S) (kFlatQuasiIso S) (kFlatExtend ψ ⋙ kFlatQ T) (derivedPull ψ)).hom)
      (τ' := ((kFlatExtend φ).associator (kFlatExtend ψ) (kFlatQ T)).inv)
    inferInstance inferInstance

/-- The derived inverse image along a composition is the composition of the derived inverse images,
as a monoidal functor. -/
instance : (derivedPullComp φ ψ).hom.IsMonoidal := by
  have := Localization.essSurj (kFlatQ R) (kFlatQuasiIso R)
  refine isMonoidal_of_whiskerLeft (kFlatQ R) _ ?_
  have h : Functor.whiskerLeft (kFlatQ R) (derivedPullComp φ ψ).hom =
      (Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend (ψ.comp φ) ⋙ kFlatQ T)
        (derivedPull (ψ.comp φ))).hom ≫ Functor.whiskerRight (kFlatExtendComp φ ψ).hom (kFlatQ T) ≫
          (kFlatPullComp φ ψ).inv := by
    ext K
    exact Localization.liftNatTrans_app _ _ _ _ _ _ _ K
  rw [h]
  exact isMonoidal_comp inferInstance (isMonoidal_comp
    (τ := Functor.whiskerRight (kFlatExtendComp φ ψ).hom (kFlatQ T)) inferInstance inferInstance)

end ComplementaryLemmas.TensorComplexes
