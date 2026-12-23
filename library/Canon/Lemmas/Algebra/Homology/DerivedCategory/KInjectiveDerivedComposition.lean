import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedExactSquare

/-!
# Derived functors of composites with exact functors

Let `F : A ⥤ B` be exact and `G : B ⥤ C` left exact with an adapted class in which cosyzygies end
and which contains the images of injective objects. Then the derived functor of `F ⋙ G` computed
by K-injective complexes is `F` followed by that of `G`, although `F` need not keep K-injective
complexes. Likewise an exact functor after `G` passes through the derived functor.

## Main results

* `DerivedCategory.exactCompKInjectiveDerivedIso`
* `DerivedCategory.kInjectiveDerivedCompExactIso`
-/

noncomputable section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasDerivedCategory.{w''} C]
  [(Qh (C := A)).IsLeftAdjoint]

/-- An exact functor after the derived functor is the derived functor of the composite. -/
def kInjectiveDerivedCompExactIso {G : A ⥤ B} [G.Additive] {b : B ⥤ C} [b.Additive]
    [PreservesFiniteLimits b] [PreservesFiniteColimits b] {H : A ⥤ C} [H.Additive]
    (e : G ⋙ b ≅ H) :
    kInjectiveDerived G ⋙ b.mapDerivedCategory ≅ kInjectiveDerived H :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ b.mapDerivedCategoryFactorsh ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)) Qh)

variable [(Qh (C := B)).IsLeftAdjoint] {G : B ⥤ C} [G.Additive] [PreservesFiniteLimits G]
  {P : ObjectProperty B} (hP : G.IsAcyclicClass P) {d : ℕ} (hd : ∀ X, P.CosyzygiesIn d X)
  (hB : ∀ K : CochainComplex B ℤ, ∃ (I : CochainComplex B ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (I.X n))

include hP hd hB

/-- The unit of `Qh ⊣ R` at a complex with terms in the class becomes invertible under `G`. -/
theorem isIso_map_unit_of_mem (K : CochainComplex B ℤ) (hK : ∀ n, P (K.X n)) :
    IsIso ((G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).map
      ((Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.app
        ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj K))) := by
  have h := isIso_toKInjectiveDerived_app hP hd hB K hK
  suffices IsIso ((((Adjunction.ofIsLeftAdjoint (Qh (C := B))).whiskerLeft _).unit.app
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)).app
        ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj K)) by
    rwa [Adjunction.whiskerLeft_unit_app_app] at this
  simpa [toKInjectiveDerived] using h

variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Composition with an exact functor**: the derived functor of `F ⋙ G` is `F` followed by that
of `G`, if `F` takes injective objects into a class adapted to `G` in which cosyzygies end. -/
def exactCompKInjectiveDerivedIso
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (I.X n))
    (hF : ∀ M : A, Injective M → P (F.obj M)) :
    kInjectiveDerived (F ⋙ G) ≅ F.mapDerivedCategory ⋙ kInjectiveDerived G :=
  haveI : IsIso (Functor.whiskerRight (rightAdjointQhExactMap F)
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
    obtain ⟨I, f, hI, hf, hIinj⟩ := hA (Q.objPreimage X)
    have := isIso_unit_of_isKInjective I
    let e : (HomotopyCategory.quotient A (.up ℤ)).obj I ≅
        (Functor.rightAdjoint (Qh (C := A))).obj X :=
      @asIso _ _ _ _ ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.app _) this ≪≫
        (Functor.rightAdjoint (Qh (C := A))).mapIso
          ((quotientCompQhIso A).app I ≪≫ (asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso X)
    have h₁ := isIso_map_unit_of_mem hP hd hB ((F.mapHomologicalComplex (.up ℤ)).obj I)
      fun n => hF _ (hIinj n)
    have h₂ : IsIso ((Functor.whiskerRight (Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit
        (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)).app
          ((F.mapHomotopyCategory (.up ℤ)).obj ((Functor.rightAdjoint (Qh (C := A))).obj X))) :=
      (NatTrans.isIso_app_iff_of_iso _ ((F.mapHomotopyCategory (.up ℤ)).mapIso e)).1 h₁
    have h₃ := isIso_counit_rightAdjoint_Qh fun K =>
      let ⟨J, g, hJ, hg, _⟩ := hA K
      ⟨J, g, hJ, hg⟩
    simp only [rightAdjointQhExactMap, Functor.whiskerRight_app, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.leftUnitor_hom_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id, Functor.map_comp]
    simp only [Functor.whiskerRight_app] at h₂
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂ inferInstance) ?_
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (Functor.map_isIso _ _))
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.refl _).isIso_hom)
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      ((Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).symm) Qh ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    asIso (Functor.whiskerRight (rightAdjointQhExactMap F)
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)) ≪≫
    Functor.associator _ _ _

end DerivedCategory

end
