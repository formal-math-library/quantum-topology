import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Equivalences of abelian categories and `Ext`

An equivalence of abelian categories induces an equivalence of derived categories, so it is
bijective on all `Ext` groups. No projective or injective objects are needed.

## Main results

* `CategoryTheory.Functor.mapExtAddHom_bijective_of_isEquivalence`: the statement.
* `CategoryTheory.Functor.mapExtLinearEquiv`: its linear form.
-/

universe t t' w w' v v' u u'

noncomputable section

namespace CategoryTheory.Functor

open Limits Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.IsEquivalence]

instance : (F.mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence :=
  haveI : F.asEquivalence.functor.PreservesZeroMorphisms :=
    inferInstanceAs F.PreservesZeroMorphisms
  (F.asEquivalence.mapHomologicalComplex (ComplexShape.up ℤ)).isEquivalence_functor

instance : (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
    (ComplexShape.up ℤ)).IsLocalizedEquivalence := by
  have : (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).functor.IsEquivalence :=
    inferInstanceAs (F.mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence
  refine LocalizerMorphism.IsLocalizedEquivalence.of_equivalence _ fun K L f (hf : QuasiIso f) => ?_
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let g := G.preimage ((G.objObjPreimageIso K).hom ≫ f ≫ (G.objObjPreimageIso L).inv)
  have hg : G.map g = (G.objObjPreimageIso K).hom ≫ f ≫ (G.objObjPreimageIso L).inv :=
    G.map_preimage _
  refine ⟨_, _, g, ?_, ⟨Arrow.isoMk (G.objObjPreimageIso K) (G.objObjPreimageIso L) ?_⟩⟩
  · change QuasiIso g
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology g F]
    change QuasiIso (G.map g)
    rw [hg]
    infer_instance
  · change (G.objObjPreimageIso K).hom ≫ f = G.map g ≫ (G.objObjPreimageIso L).hom
    simp [hg]

instance [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D] :
    F.mapDerivedCategory.IsEquivalence :=
  let Φ := F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  haveI : CatCommSq Φ.functor DerivedCategory.Q DerivedCategory.Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  Φ.isEquivalence DerivedCategory.Q DerivedCategory.Q _

variable [HasExt.{w} C] [HasExt.{w'} D] (X Y : C) (n : ℕ)

attribute [local instance] HasDerivedCategory.standard in
/-- An equivalence of abelian categories is bijective on `Ext`. -/
theorem mapExtAddHom_bijective_of_isEquivalence :
    Function.Bijective (F.mapExtAddHom X Y n) := by
  refine ⟨fun a b h => Ext.ext (F.mapDerivedCategory.map_injective ?_), fun b => ?_⟩
  · have h' := congrArg Ext.hom h
    simp only [mapExtAddHom_apply, Ext.mapExactFunctor_hom, cancel_epi, cancel_mono] at h'
    rw [ShiftedHom.map, ShiftedHom.map, cancel_mono] at h'
    exact h'
  · let z := (F.mapDerivedCategorySingleFunctor 0).hom.app X ≫ b.hom ≫
      ((F.mapDerivedCategorySingleFunctor 0).inv.app Y)⟦(n : ℤ)⟧' ≫
        (F.mapDerivedCategory.commShiftIso (n : ℤ)).inv.app _
    refine ⟨Ext.homEquiv.symm (F.mapDerivedCategory.preimage z), Ext.ext ?_⟩
    simp [z, mapExtAddHom_apply, Ext.mapExactFunctor_hom, ShiftedHom.map, ← Functor.map_comp]

variable (R : Type*) [Ring R] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [F.Linear R]

/-- The linear equivalence of `Ext` groups induced by a linear equivalence of categories. -/
def mapExtLinearEquiv : Ext.{w} X Y n ≃ₗ[R] Ext.{w'} (F.obj X) (F.obj Y) n :=
  LinearEquiv.ofBijective (F.mapExtLinearMap R X Y n)
    (F.mapExtAddHom_bijective_of_isEquivalence X Y n)

end CategoryTheory.Functor
