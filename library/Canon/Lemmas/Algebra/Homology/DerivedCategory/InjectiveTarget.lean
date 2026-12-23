import Canon.Lemmas.Algebra.Homology.MapsToInjective
import Canon.Lemmas.MicrolocalSheaf.KInjectiveHom
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Morphisms from complexes to injective objects

Let `I` be an injective object of an abelian category. The morphisms in the derived category from a
complex `K` to the complex with `I` in degree `n` are the morphisms from the cohomology of `K` in
degree `n` to `I`.

## Main results

* `DerivedCategory.bijective_map_single`: the bijection.
* `DerivedCategory.Plus.bijective_map_single`: the same for complexes that are bounded below.
-/

open CategoryTheory HomologicalComplex

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {I : C} [Injective I] {n : ℤ}

/-- The case of the images of complexes. -/
theorem bijective_map_Q_single {J : CochainComplex C ℤ} (hJ : J = (single C (.up ℤ) n).obj I)
    (K : CochainComplex C ℤ) :
    Function.Bijective fun f : Q.obj K ⟶ Q.obj J ↦ (homologyFunctor C n).map f := by
  have (i : ℤ) : Injective (J.X i) := by
    subst hJ
    by_cases hi : i = n
    · subst hi
      exact Injective.of_iso (singleObjXSelf (.up ℤ) i I).symm inferInstance
    · exact (isZero_single_obj_X (.up ℤ) n I i hi).injective
  have : J.IsStrictlyGE n := hJ ▸ inferInstance
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J n
  let α := homologyFunctorFactors C n
  have e (φ : K ⟶ J) : α.hom.app K ≫ homologyMap φ n ≫ α.inv.app J =
      (homologyFunctor C n).map (Q.map φ) := NatIso.naturality_2 α φ
  constructor
  · intro f g h
    obtain ⟨φ, rfl⟩ := Q_map_surjective_of_isKInjective K J f
    obtain ⟨ψ, rfl⟩ := Q_map_surjective_of_isKInjective K J g
    subst hJ
    obtain ⟨h⟩ := CochainComplex.nonempty_homotopy_to_single (φ := φ) (ψ := ψ)
      ((cancel_epi (α.hom.app K)).1 ((cancel_mono (α.inv.app _)).1 ((Category.assoc _ _ _).trans
        ((e φ).trans (h.trans ((e ψ).symm.trans (Category.assoc _ _ _).symm))))))
    exact Q_map_eq_of_homotopy C h
  · intro (g : (Q ⋙ homologyFunctor C n).obj K ⟶ (Q ⋙ homologyFunctor C n).obj J)
    subst hJ
    obtain ⟨φ, hφ⟩ := CochainComplex.exists_homologyMap_single_eq
      ((α.inv.app K ≫ g ≫ α.hom.app _) ≫ (singleObjHomologySelfIso _ n I).hom)
    exact ⟨Q.map φ, (e φ).symm.trans ((congrArg (α.hom.app K ≫ · ≫ α.inv.app _)
      ((Iso.cancel_iso_hom_right _ _ _).1 hφ)).trans
        (((α.app K).homCongr (α.app _)).symm_apply_apply g))⟩

/-- The morphisms in the derived category to an injective object in degree `n` are the morphisms
from the cohomology in degree `n`. -/
theorem bijective_map_single (K : DerivedCategory C) :
    Function.Bijective fun f : K ⟶ (singleFunctor C n).obj I ↦ (homologyFunctor C n).map f := by
  obtain ⟨L, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := Q) K
  obtain ⟨h, h'⟩ := bijective_map_Q_single (n := n) (I := I) rfl L
  refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
  · refine (cancel_epi e.hom).1 (h ?_)
    exact ((homologyFunctor C n).map_comp _ _).trans ((congrArg _ hfg).trans
      ((homologyFunctor C n).map_comp _ _).symm)
  · obtain ⟨f, hf⟩ := h' ((homologyFunctor C n).map e.hom ≫ g)
    exact ⟨e.inv ≫ f, ((homologyFunctor C n).map_comp _ _).trans ((congrArg _ hf).trans
      (((homologyFunctor C n).mapIso e).inv_hom_id_assoc g))⟩

namespace Plus

variable (C) in
/-- The cohomology in degree `n` of an object in degree `n`. -/
noncomputable def singleCompHomologyIso (n : ℤ) : singleFunctor C n ⋙ homologyFunctor C n ≅ 𝟭 C :=
  singleFunctorCompHomologyFunctorIso C n

/-- The morphisms in the bounded below derived category to an injective object in degree `n` are the
morphisms from the cohomology in degree `n`. -/
theorem bijective_map_single (K : DerivedCategory.Plus C) :
    Function.Bijective fun f : K ⟶ (singleFunctor C n).obj I ↦
      (homologyFunctor C n).map f ≫ (singleCompHomologyIso C n).hom.app I :=
  (((singleCompHomologyIso C n).app I).homToEquiv.bijective.comp
    (DerivedCategory.bijective_map_single (n := n) (I := I) (ι.obj K))).comp
      ((Functor.FullyFaithful.ofFullyFaithful ι).map_bijective K ((singleFunctor C n).obj I))

end Plus

end DerivedCategory
