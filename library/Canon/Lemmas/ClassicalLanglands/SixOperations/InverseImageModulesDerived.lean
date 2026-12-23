import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageRingComp

/-!
# Derived direct images along composites

The direct image of `f⁻¹R`-modules preserves K-injective complexes, having an exact left adjoint,
so its derived functor composes with any derived functor: `R(gf)_* ≅ Rg_* Rf_*`.

* `ClassicalLanglands.derivedInverseImageAdjunction`: `f⁻¹ ⊣ Rf_*` on derived categories.
* `ClassicalLanglands.derivedPushforwardCompIso`: `R(gf)_* ≅ Rg_* Rf_*`.
-/

noncomputable section

universe w₁ w₂ w₃ w v v' v'' u u' u''

open CategoryTheory Limits TopologicalSpace Opposite

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasDerivedCategory.{w₃} C]
  [(Qh (C := A)).IsLeftAdjoint] [(Qh (C := B)).IsLeftAdjoint]

/-- The derived functor of a composite is the composite of the derived functors when the first
functor preserves K-injective complexes. -/
def kInjectiveDerivedCompIso
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (hF : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))
    {H : A ⥤ C} [H.Additive] (e : F ⋙ G ≅ H) :
    kInjectiveDerived F ⋙ kInjectiveDerived G ≅ kInjectiveDerived H :=
  (have := isIso_compositionMap h F G hF; (asIso (compositionMap F G)).symm) ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso e (.up ℤ)) Qh)

end DerivedCategory

namespace ClassicalLanglands

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Every complex of modules over a sheaf of rings has a K-injective resolution. -/
theorem exists_kInjective_resolution_sheafOfModules
    (S : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} S) ℤ) :
    ∃ (I : CochainComplex (SheafOfModules.{u} S) ℤ) (i : K ⟶ I), I.IsKInjective ∧ QuasiIso i := by
  have := SheafOfModules.isGrothendieckAbelian S
  obtain ⟨I, η, h⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} S)
  exact ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩

variable (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})

/-- The direct image of `f⁻¹R`-modules preserves K-injective complexes. -/
theorem isKInjective_map_inverseImagePushforward
    (I : CochainComplex (SheafOfModules.{u} (inverseImageRing f R.obj)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  (inverseImageModulesAdjunction f R).isKInjective_mapHomologicalComplex_obj I

/-- Restriction of scalars to `f⁻¹g⁻¹P` preserves K-injective complexes. -/
theorem isKInjective_map_restrictScalarsComp
    (P : Sheaf (Opens.grothendieckTopology Z) RingCat.{u})
    (I : CochainComplex (SheafOfModules.{u} (inverseImageRing (f ≫ g) P.obj)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((restrictScalarsComp f g P).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  have : (restrictScalarsComp f g P).asEquivalence.symm.inverse.Additive :=
    inferInstanceAs (restrictScalarsComp f g P).Additive
  have : (restrictScalarsComp f g P).asEquivalence.symm.functor.Additive :=
    (restrictScalarsComp f g P).asEquivalence.symm.toAdjunction.left_adjoint_additive
  (restrictScalarsComp f g P).asEquivalence.symm.toAdjunction.isKInjective_mapHomologicalComplex_obj
    I

/-- `f⁻¹ ⊣ Rf_*` on derived categories. -/
def derivedInverseImageAdjunction [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (inverseImageRing f R.obj))]
    [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing f R.obj))).IsLeftAdjoint] :
    (inverseImageModules f R).mapDerivedCategory ⊣
      DerivedCategory.kInjectiveDerived (inverseImagePushforward f R) :=
  (inverseImageModulesAdjunction f R).mapDerivedCategory

variable (P : Sheaf (Opens.grothendieckTopology Z) RingCat.{u})
  [HasDerivedCategory.{w₁}
    (SheafOfModules.{u} (inverseImageRing f (inverseImageRing g P.obj).obj))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (inverseImageRing g P.obj))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} P)]
  [(DerivedCategory.Qh
    (C := SheafOfModules.{u} (inverseImageRing f (inverseImageRing g P.obj).obj))).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing g P.obj))).IsLeftAdjoint]

/-- `Rg_* Rf_*` is the derived functor of `g_* f_*`. -/
def derivedPushforwardCompIso :
    DerivedCategory.kInjectiveDerived (inverseImagePushforward f (inverseImageRing g P.obj)) ⋙
        DerivedCategory.kInjectiveDerived (inverseImagePushforward g P) ≅
      DerivedCategory.kInjectiveDerived
        (inverseImagePushforward f (inverseImageRing g P.obj) ⋙ inverseImagePushforward g P) :=
  DerivedCategory.kInjectiveDerivedCompIso
    (exists_kInjective_resolution_sheafOfModules (X := X) _)
    (inverseImagePushforward f (inverseImageRing g P.obj)) (inverseImagePushforward g P)
    (fun I _ => isKInjective_map_inverseImagePushforward f _ I) (Iso.refl _)

/-- **`R(gf)_* ≅ Rg_* Rf_*`**, after restriction of scalars along `f⁻¹g⁻¹P ≅ (gf)⁻¹P`. -/
def derivedPushforwardCompositeIso
    [HasDerivedCategory.{w} (SheafOfModules.{u} (inverseImageRing (f ≫ g) P.obj))]
    [(DerivedCategory.Qh
      (C := SheafOfModules.{u} (inverseImageRing (f ≫ g) P.obj))).IsLeftAdjoint] :
    DerivedCategory.kInjectiveDerived (restrictScalarsComp f g P) ⋙
        DerivedCategory.kInjectiveDerived (inverseImagePushforward f (inverseImageRing g P.obj)) ⋙
          DerivedCategory.kInjectiveDerived (inverseImagePushforward g P) ≅
      DerivedCategory.kInjectiveDerived (inverseImagePushforward (f ≫ g) P) :=
  Functor.isoWhiskerLeft _ (derivedPushforwardCompIso f g P) ≪≫
    DerivedCategory.kInjectiveDerivedCompIso
      (exists_kInjective_resolution_sheafOfModules (X := X) _)
      (restrictScalarsComp f g P)
      (inverseImagePushforward f (inverseImageRing g P.obj) ⋙ inverseImagePushforward g P)
      (fun I _ => isKInjective_map_restrictScalarsComp f g P I)
      (inverseImagePushforwardCompIso f g P).symm

end ClassicalLanglands
