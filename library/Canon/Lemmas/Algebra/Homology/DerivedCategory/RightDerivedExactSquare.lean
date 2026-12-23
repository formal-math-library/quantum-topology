import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective

/-!
# Right derived functors and exact functors in a commutative square

Consider abelian categories with enough K-injective complexes, additive functors `G : A ⥤ B` and
`G' : A' ⥤ B'`, exact functors `a : A ⥤ A'` and `b : B ⥤ B'` and an isomorphism `G ⋙ b ≅ a ⋙ G'`.
If `a` keeps K-injective complexes, then `a` commutes with the right adjoints of `Qh`, and so the
derived functors of `G` and `G'` computed by K-injective complexes commute with `a` and `b`.

## Main definitions

* `DerivedCategory.isIso_rightAdjointQhExactMap`: `R ⋙ a ≅ a ⋙ R'`.
* `DerivedCategory.rightDerivedExactSquareIso`: the comparison of derived functors.
-/

universe v v' v'' v''' u u' u'' u'''

open CategoryTheory Limits

noncomputable section

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]
  {A' : Type u'} [Category.{v'} A'] [Abelian A'] [HasDerivedCategory A']
  [(Qh (C := A)).IsLeftAdjoint]

/-- The counit of `Qh ⊣ R` is invertible. -/
theorem isIso_counit_rightAdjoint_Qh
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    IsIso (Adjunction.ofIsLeftAdjoint (Qh (C := A))).counit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
  obtain ⟨I, f, hI, hf⟩ := h (Q.objPreimage X)
  let e : Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj I) ≅ X :=
    (quotientCompQhIso A).app I ≪≫ (asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso X
  refine (NatTrans.isIso_app_iff_of_iso _ e).1 ?_
  have := isIso_unit_of_isKInjective I
  have hc := (Adjunction.ofIsLeftAdjoint (Qh (C := A))).left_triangle_components
    ((HomotopyCategory.quotient A (.up ℤ)).obj I)
  have : IsIso ((Qh (C := A)).map ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.app
      ((HomotopyCategory.quotient A (.up ℤ)).obj I))) :=
    Functor.map_isIso _ _
  have : IsIso ((Qh (C := A)).map ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.app
      ((HomotopyCategory.quotient A (.up ℤ)).obj I)) ≫
      (Adjunction.ofIsLeftAdjoint (Qh (C := A))).counit.app
        (Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj I))) := by
    erw [hc]
    exact (Iso.refl _).isIso_hom
  exact IsIso.of_isIso_comp_left ((Qh (C := A)).map ((Adjunction.ofIsLeftAdjoint
    (Qh (C := A))).unit.app ((HomotopyCategory.quotient A (.up ℤ)).obj I))) _

variable [(Qh (C := A')).IsLeftAdjoint] (a : A ⥤ A') [a.Additive] [PreservesFiniteLimits a]
  [PreservesFiniteColimits a]

/-- The mate of `Qh ⋙ a ≅ a ⋙ Qh` for the right adjoints of `Qh`. -/
def rightAdjointQhExactMap :
    (Functor.rightAdjoint (Qh (C := A))) ⋙ a.mapHomotopyCategory (.up ℤ) ⟶
      a.mapDerivedCategory ⋙ (Functor.rightAdjoint (Qh (C := A'))) :=
  Functor.whiskerLeft (Functor.rightAdjoint (Qh (C := A)))
      (Functor.whiskerLeft (a.mapHomotopyCategory (.up ℤ))
          (Adjunction.ofIsLeftAdjoint (Qh (C := A'))).unit ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight a.mapDerivedCategoryFactorsh.inv (Functor.rightAdjoint (Qh (C := A'))) ≫
        (Functor.associator _ _ _).hom) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Adjunction.ofIsLeftAdjoint (Qh (C := A))).counit
      (a.mapDerivedCategory ⋙ Functor.rightAdjoint (Qh (C := A'))) ≫
    (Functor.leftUnitor _).hom

/-- An exact functor which keeps K-injective complexes commutes with the right adjoints of
`Qh`. -/
theorem isIso_rightAdjointQhExactMap
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (ha : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((a.mapHomologicalComplex (.up ℤ)).obj I)) :
    IsIso (rightAdjointQhExactMap a) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_iso_rightAdjoint h X
  have := ha I hI
  have h₁ := isIso_unit_of_isKInjective ((a.mapHomologicalComplex (.up ℤ)).obj I)
  have h₂ : IsIso ((Adjunction.ofIsLeftAdjoint (Qh (C := A'))).unit.app
      ((a.mapHomotopyCategory (.up ℤ)).obj ((Functor.rightAdjoint (Qh (C := A))).obj X))) :=
    (NatTrans.isIso_app_iff_of_iso _ ((a.mapHomotopyCategory (.up ℤ)).mapIso e)).1 h₁
  have h₃ := isIso_counit_rightAdjoint_Qh h
  simp only [rightAdjointQhExactMap, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.leftUnitor_hom_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Functor.comp_map]
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂ inferInstance) ?_
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) (Iso.refl _).isIso_hom

variable {B : Type u''} [Category.{v''} B] [Abelian B] [HasDerivedCategory B]
  {B' : Type u'''} [Category.{v'''} B'] [Abelian B'] [HasDerivedCategory B']
  {G : A ⥤ B} [G.Additive] {G' : A' ⥤ B'} [G'.Additive] {b : B ⥤ B'} [b.Additive]
  [PreservesFiniteLimits b] [PreservesFiniteColimits b]

/-- The derived functor of `G`, followed by `b`, is `a` followed by the derived functor of `G'`,
if `G ⋙ b ≅ a ⋙ G'` and the exact functor `a` keeps K-injective complexes. -/
def rightDerivedExactSquareIso (e : G ⋙ b ≅ a ⋙ G')
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (ha : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((a.mapHomologicalComplex (.up ℤ)).obj I)) :
    ((Functor.rightAdjoint (Qh (C := A))) ⋙ G.mapHomotopyCategory (.up ℤ) ⋙ Qh) ⋙
        b.mapDerivedCategory ≅
      a.mapDerivedCategory ⋙
        (Functor.rightAdjoint (Qh (C := A'))) ⋙ G'.mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  haveI := isIso_rightAdjointQhExactMap a h ha
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ b.mapDerivedCategoryFactorsh ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso e (.up ℤ) ≪≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ G')) (.up ℤ)).symm) Qh ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (rightAdjointQhExactMap a)) _ ≪≫
    Functor.associator _ _ _

end DerivedCategory
