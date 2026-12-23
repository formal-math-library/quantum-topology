import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Right derived functors of unbounded complexes by K-injective resolutions

Let `C` be an abelian category in which every complex has a quasi-isomorphism to a K-injective
one. Then `Qh : K(C) ⥤ D(C)` has a right adjoint `R`, with values in K-injective complexes, and
for an additive functor `F` the composite of `R`, `F` and `Qh` is a right derived functor of `F`.
So derived functors are computed on K-injective complexes, are triangulated, and compose as soon
as the first functor preserves K-injective complexes, as a right adjoint of an exact functor does.

## Main results

* `CategoryTheory.Adjunction.isLeftKanExtension_rightAdjoint_comp`: the left Kan extension of a
  functor along a left adjoint is precomposition with the right adjoint.
* `CategoryTheory.Adjunction.isKInjective_mapHomologicalComplex_obj`: a right adjoint of an exact
  functor preserves K-injective complexes.
* `DerivedCategory.isLeftAdjoint_Qh`: existence of the adjoint `R`.
* `DerivedCategory.isRightDerivedFunctor_rightAdjointComp`,
  `DerivedCategory.isIso_app_of_isKInjective`, `DerivedCategory.nonempty_iso_rightAdjointComp_obj`:
  the derived functor and its value on a K-injective complex.
* `DerivedCategory.isIso_compositionMap`: composition of derived functors.
-/

universe v v' v'' u u' u''

open CategoryTheory Limits

namespace CategoryTheory

namespace Adjunction

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {H : Type u''}
  [Category.{v''} H] {L : C ⥤ D} {R : D ⥤ C}

/-- The left Kan extension of `F` along a left adjoint is precomposition with the right
adjoint. -/
theorem isLeftKanExtension_rightAdjoint_comp (adj : L ⊣ R) (F : C ⥤ H) :
    (R ⋙ F).IsLeftKanExtension ((adj.whiskerLeft H).unit.app F) :=
  ⟨⟨IsInitial.ofUniqueHom
    (fun Y ↦ StructuredArrow.homMk (((adj.whiskerLeft H).homEquiv F Y.right).symm Y.hom)
      (by
        have := ((adj.whiskerLeft H).homEquiv F Y.right).apply_symm_apply Y.hom
        rw [Adjunction.homEquiv_unit] at this
        exact this))
    (fun Y m ↦ StructuredArrow.ext _ _ <|
      ((adj.whiskerLeft H).homEquiv F Y.right).eq_symm_apply.2
        ((Adjunction.homEquiv_unit (adj.whiskerLeft H) _ _ m.right).trans (StructuredArrow.w m)))⟩⟩

end Adjunction

namespace Adjunction

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

omit [G.Additive] in
/-- An exact functor preserves acyclic complexes. -/
lemma acyclic_mapHomologicalComplex_obj {K : CochainComplex A ℤ} (hK : K.Acyclic) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := fun i ↦
  (hK i).map F

/-- A right adjoint of an exact functor preserves K-injective complexes. -/
theorem isKInjective_mapHomologicalComplex_obj (adj : F ⊣ G) (I : CochainComplex B ℤ)
    [I.IsKInjective] : CochainComplex.IsKInjective ((G.mapHomologicalComplex (.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} f hK := by
    let f' : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ I :=
      { f := fun i ↦ (adj.homEquiv (K.X i) (I.X i)).symm (f.f i)
        comm' := fun i j _ ↦ (adj.homEquiv_naturality_right_symm (f.f i) (I.d i j)).symm.trans
          ((congrArg (adj.homEquiv (K.X i) (I.X j)).symm (f.comm i j)).trans
            (adj.homEquiv_naturality_left_symm (K.d i j) (f.f j))) }
    let η : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
      { f := fun i ↦ adj.unit.app (K.X i)
        comm' := fun i j _ ↦ (adj.unit.naturality (K.d i j)).symm }
    refine ⟨(Homotopy.ofEq ?_).trans (((G.mapHomotopy (CochainComplex.IsKInjective.homotopyZero f'
      (acyclic_mapHomologicalComplex_obj hK))).compLeft η).trans (Homotopy.ofEq ?_))⟩
    · ext i
      exact ((adj.homEquiv (K.X i) (I.X i)).apply_symm_apply (f.f i)).symm.trans
        (adj.homEquiv_unit _ _ _)
    · simp

end Adjunction

end CategoryTheory

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasDerivedCategory C]

/-- If every complex has a quasi-isomorphism to a K-injective one, then `Qh` has a right
adjoint. -/
theorem isLeftAdjoint_Qh
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    (Qh (C := A)).IsLeftAdjoint := by
  choose I f hI hf using h
  let e (X : DerivedCategory A) :
      Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj (I (Q.objPreimage X))) ≅ X :=
    (quotientCompQhIso A).app _ ≪≫
      (have := hf (Q.objPreimage X); (asIso (Q.map (f (Q.objPreimage X)))).symm) ≪≫
      Q.objObjPreimageIso X
  let E (K : HomotopyCategory A (.up ℤ)) (X : DerivedCategory A) :
      (Qh.obj K ⟶ X) ≃ (K ⟶ (HomotopyCategory.quotient A (.up ℤ)).obj (I (Q.objPreimage X))) :=
    ((Equiv.ofBijective _ (have := hI (Q.objPreimage X)
      CochainComplex.IsKInjective.Qh_map_bijective K _)).trans
        ((Iso.refl _).homCongr (e X))).symm
  have hE (K : HomotopyCategory A (.up ℤ)) (X : DerivedCategory A)
      (ψ : K ⟶ (HomotopyCategory.quotient A (.up ℤ)).obj (I (Q.objPreimage X))) :
      (E K X).symm ψ = Qh.map ψ ≫ (e X).hom := by
    simp [E, Iso.homCongr]
  exact (Adjunction.adjunctionOfEquivRight E fun K' K X g φ ↦ (E K' X).symm.injective (by
    rw [Equiv.symm_apply_apply, hE, Functor.map_comp, Category.assoc, ← hE,
      Equiv.symm_apply_apply])).isLeftAdjoint

variable [(Qh (C := A)).IsLeftAdjoint]

/-- The unit of `Qh ⊣ R` is invertible at K-injective complexes. -/
lemma isIso_unit_of_isKInjective (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.app ((HomotopyCategory.quotient A (.up
      ℤ)).obj I)) := by
  refine isIso_of_yoneda_map_bijective _ fun K ↦ ?_
  have h₁ := ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).homEquiv K _).bijective.comp
    (CochainComplex.IsKInjective.Qh_map_bijective K I)
  have h₂ : ∀ g : K ⟶ (HomotopyCategory.quotient A (.up ℤ)).obj I,
      g ≫ (Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.app _ = (Adjunction.ofIsLeftAdjoint (Qh
        (C := A))).homEquiv K _ (Qh.map g) := fun g ↦
    ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.naturality g).trans
      ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).homEquiv_unit _ _ _).symm
  exact (funext h₂ : (fun g ↦ g ≫ _) = _) ▸ h₁

/-- Every value of `R` is a K-injective complex, up to isomorphism in the homotopy category. -/
lemma exists_isKInjective_iso_rightAdjoint
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (X : DerivedCategory A) :
    ∃ I : CochainComplex A ℤ, I.IsKInjective ∧
      Nonempty ((HomotopyCategory.quotient A (.up ℤ)).obj I ≅ (Functor.rightAdjoint (Qh (C :=
        A))).obj X) := by
  obtain ⟨I, f, hI, hf⟩ := h (Q.objPreimage X)
  have := isIso_unit_of_isKInjective I
  exact ⟨I, hI, ⟨@asIso _ _ _ _ ((Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.app _) this ≪≫
    (Functor.rightAdjoint (Qh (C := A))).mapIso
    ((quotientCompQhIso A).app I ≪≫ (asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso X)⟩⟩

/-- The composite of `R`, `F` and `Qh` is a right derived functor of `F`. -/
theorem isRightDerivedFunctor_rightAdjointComp {H : Type*} [Category* H]
    (F : HomotopyCategory A (.up ℤ) ⥤ H) :
    ((Functor.rightAdjoint (Qh (C := A))) ⋙ F).IsRightDerivedFunctor (((Adjunction.ofIsLeftAdjoint
      (Qh (C := A))).whiskerLeft H).unit.app F)
      (HomotopyCategory.quasiIso A (.up ℤ)) :=
  ⟨(Adjunction.ofIsLeftAdjoint (Qh (C := A))).isLeftKanExtension_rightAdjoint_comp F⟩

/-- Any right derived functor is computed on K-injective complexes. -/
theorem isIso_app_of_isKInjective {H : Type*} [Category* H]
    {F : HomotopyCategory A (.up ℤ) ⥤ H} (RF : DerivedCategory A ⥤ H) (α : F ⟶ Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (.up ℤ))]
    (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso (α.app ((HomotopyCategory.quotient A (.up ℤ)).obj I)) := by
  have := isRightDerivedFunctor_rightAdjointComp F
  have := isIso_unit_of_isKInjective I
  rw [← Functor.rightDerived_fac_app ((Functor.rightAdjoint (Qh (C := A))) ⋙ F)
    (((Adjunction.ofIsLeftAdjoint (Qh (C := A))).whiskerLeft H).unit.app F)
    (HomotopyCategory.quasiIso A (.up ℤ)) RF α]
  have : IsIso (Functor.rightDerivedDesc ((Functor.rightAdjoint (Qh (C := A))) ⋙ F)
    (((Adjunction.ofIsLeftAdjoint (Qh (C := A))).whiskerLeft H).unit.app F)
      (HomotopyCategory.quasiIso A (.up ℤ)) RF α) :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 inferInstance
  have : IsIso ((((Adjunction.ofIsLeftAdjoint (Qh (C := A))).whiskerLeft H).unit.app F).app
      ((HomotopyCategory.quotient A (.up ℤ)).obj I)) := by
    rw [Adjunction.whiskerLeft_unit_app_app]
    exact @Functor.map_isIso _ _ _ _ _ _ F _ (isIso_unit_of_isKInjective I)
  exact IsIso.comp_isIso

/-- The derived functor at an object represented by a K-injective complex is the functor applied to
the complex. -/
theorem nonempty_iso_rightAdjointComp_obj (F : A ⥤ B) [F.Additive] {X : DerivedCategory A}
    {I : CochainComplex A ℤ} [I.IsKInjective] (e : X ≅ Q.obj I) :
    Nonempty ((Qh.rightAdjoint ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh).obj X ≅
      Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I)) :=
  have := isIso_unit_of_isKInjective I
  let η := (Adjunction.ofIsLeftAdjoint (Qh (C := A))).unit.app
    ((HomotopyCategory.quotient A (.up ℤ)).obj I)
  ⟨(Qh.rightAdjoint ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh).mapIso
      (e ≪≫ ((quotientCompQhIso A).app I).symm) ≪≫
    (F.mapHomotopyCategory (.up ℤ) ⋙ Qh).mapIso (asIso η).symm ≪≫
    Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app I) ≪≫ (quotientCompQhIso B).app _⟩

variable [(Qh (C := B)).IsLeftAdjoint]

/-- The comparison map for a composite: the unit of `Qh ⊣ R` on `B` at the value of `F` on the
K-injective representative, then `G`. -/
noncomputable def compositionMap (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive] :
    (Functor.rightAdjoint (Qh (C := A))) ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ G.mapHomotopyCategory
      (.up ℤ) ⋙ Qh ⟶
      ((Functor.rightAdjoint (Qh (C := A))) ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh) ⋙
        Qh.rightAdjoint ⋙ G.mapHomotopyCategory (.up ℤ) ⋙ Qh where
  app X := Qh.map ((G.mapHomotopyCategory (.up ℤ)).map
    ((Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.app _))
  naturality X Y f := by
    refine (Qh.map_comp _ _).symm.trans (Eq.trans ?_ (Qh.map_comp _ _))
    refine congrArg Qh.map <| ((G.mapHomotopyCategory (.up ℤ)).map_comp _ _).symm.trans
      (Eq.trans ?_ ((G.mapHomotopyCategory (.up ℤ)).map_comp _ _))
    exact congrArg (G.mapHomotopyCategory (.up ℤ)).map
      ((Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.naturality _)

/-- The derived functor of a composite is the composite of the derived functors, if the first
functor preserves K-injective complexes. -/
theorem isIso_compositionMap
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (hF : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    IsIso (compositionMap F G) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X ↦ ?_
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_iso_rightAdjoint h X
  have := hF I hI
  have h₁ := isIso_unit_of_isKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)
  have : IsIso ((Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.app
      ((F.mapHomotopyCategory (.up ℤ)).obj ((Functor.rightAdjoint (Qh (C := A))).obj X))) :=
    (NatTrans.isIso_app_iff_of_iso _ ((F.mapHomotopyCategory (.up ℤ)).mapIso e)).1 h₁
  exact @Functor.map_isIso _ _ _ _ _ _ Qh _
    (@Functor.map_isIso _ _ _ _ _ _ (G.mapHomotopyCategory (.up ℤ)) _ this)

/-- The derived functor computed by K-injective complexes commutes with shifts. -/
@[implicit_reducible]
noncomputable def rightAdjointQhCommShift : (Functor.rightAdjoint (Qh (C := A))).CommShift ℤ :=
  (Adjunction.ofIsLeftAdjoint (Qh (C := A))).rightAdjointCommShift ℤ

/-- The right adjoint of `Qh` is triangulated. -/
theorem isTriangulated_rightAdjoint_Qh :
    @Functor.IsTriangulated _ _ _ _ _ _ (Functor.rightAdjoint (Qh (C := A)))
      rightAdjointQhCommShift _ _ _ _ _ _ _ _ := by
  let := rightAdjointQhCommShift (A := A)
  have := (Adjunction.ofIsLeftAdjoint (Qh (C := A))).commShift_of_leftAdjoint ℤ
  exact (Adjunction.ofIsLeftAdjoint (Qh (C := A))).isTriangulated_rightAdjoint

end DerivedCategory
