import Canon.ClassicalLanglands.DerivedExtendScalars
import Canon.Lemmas.ClassicalLanglands.DerivedExtendScalarsFlat
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Data.ZMod.Basic

/-!
# Tests for derived extension of scalars

On a K-projective complex `- ⊗^L_A A'` is termwise extension of scalars, so it sends `A` to
`A'`, and so it does for flat modules in degree zero. The maps out of `M ⊗^L_A A'` into a module
in degree zero are those out of `M ⊗_A A'`. It is the identity along an identity and composes
along composites. It is not the underived tensor product: along `ℤ ⟶ ℤ/2` it does not send
`ℤ/2` to a projective module in degree zero, and `ℤ/2 ⊗^L_ℤ ℤ/2` maps to `(ℤ/2)[1]` by a
nonzero map.
-/

namespace ModuleCat

universe w w' u

open CategoryTheory Limits

variable {A A' : CommRingCat.{u}} (φ : A ⟶ A') [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A')]

/-- On a K-projective complex, `- ⊗^L_A A'` is extension of scalars in each degree. -/
theorem nonempty_derivedExtendScalars_iso (P : CochainComplex (ModuleCat.{u} A) ℤ)
    [P.IsKProjective] :
    letI := (extendRestrictScalarsAdj φ.hom).left_adjoint_additive
    Nonempty ((derivedExtendScalars φ).obj (DerivedCategory.Q.obj P) ≅
      DerivedCategory.Q.obj (((extendScalars.{u} φ.hom).mapHomologicalComplex _).obj P)) := by
  let := (extendRestrictScalarsAdj φ.hom).left_adjoint_additive
  let adj := derivedExtendScalarsAdj φ
  let η := (extendRestrictScalarsAdj φ.hom).derivedUnitAt P
  have hη := (extendRestrictScalarsAdj φ.hom).bijective_derivedUnitAt_comp P
  let a := (adj.homEquiv _ _).symm η
  obtain ⟨b, hb⟩ := (hη ((derivedExtendScalars φ).obj (DerivedCategory.Q.obj P))).surjective
    (adj.homEquiv _ _ (𝟙 _))
  refine ⟨⟨a, b, ?_, ?_⟩⟩
  · apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hb
  · apply (hη _).injective
    change η ≫ (restrictScalars.{u} φ.hom).mapDerivedCategory.map (b ≫ a) = η ≫ _
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.map_comp, ← Category.assoc]
    refine (congrArg (· ≫ _) hb).trans ?_
    rw [← adj.homEquiv_naturality_right, Category.id_comp]
    exact Equiv.apply_symm_apply _ _

/-- A free module of rank one goes to a free module of rank one. -/
theorem nonempty_derivedExtendScalars_self_iso :
    Nonempty ((derivedExtendScalars φ).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A') 0).obj (ModuleCat.of A' A')) := by
  let := (extendRestrictScalarsAdj φ.hom).left_adjoint_additive
  have : Projective (ModuleCat.of A A) := (IsProjective.iff_projective _).1 inferInstance
  let P := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  have : ∀ n, Projective (P.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn).projective
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P 0
  obtain ⟨e⟩ := nonempty_derivedExtendScalars_iso φ P
  let := φ.hom.toAlgebra
  exact ⟨(derivedExtendScalars φ).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).app _) ≪≫ e ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex _ (ComplexShape.up ℤ) 0).app _ ≪≫
        (CochainComplex.singleFunctor _ 0).mapIso
          (TensorProduct.AlgebraTensorModule.rid A A' A').toModuleIso) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A') 0).app _).symm⟩

/-- A morphism of degree one out of a projective module in degree zero vanishes. -/
theorem eq_zero_of_projective_hom {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {P N : ModuleCat.{u} R} [Projective P]
    (t : (DerivedCategory.singleFunctor _ 0).obj P ⟶
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧) : t = 0 := by
  let : HasExt.{w} (ModuleCat.{u} R) := hasExt_of_hasDerivedCategory _
  obtain ⟨e, rfl⟩ := (Abelian.Ext.homEquiv (X := P) (Y := N) (n := 1)).surjective t
  rw [Abelian.Ext.eq_zero_of_projective e]
  exact map_zero (Abelian.Ext.homAddEquiv (X := P) (Y := N) (n := 1))

/-- If a short exact sequence of `A`-modules starting with the restriction of `N` does not
split, its quotient `M` has a nonzero map `M ⊗^L_A A' ⟶ N[1]`. -/
theorem exists_hom_shift_ne_zero {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (N : ModuleCat.{u} A') (e : (restrictScalars φ.hom).obj N ≅ S.X₁)
    (hsplit : ¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) :
    ∃ q : (derivedExtendScalars φ).obj ((DerivedCategory.singleFunctor _ 0).obj S.X₃) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧, q ≠ 0 := by
  by_contra! hq0
  let G := restrictScalars.{u} φ.hom
  let j : G.mapDerivedCategory.obj (((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧ :=
    (G.mapDerivedCategory.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso ((G.mapDerivedCategorySingleFunctor 0).app N ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso e)
  have hz (t : (DerivedCategory.singleFunctor _ 0).obj S.X₃ ⟶
      ((DerivedCategory.singleFunctor _ 0).obj S.X₁)⟦(1 : ℤ)⟧) : t = 0 := by
    obtain ⟨q, hq⟩ := ((derivedExtendScalarsAdj φ).homEquiv _ _).surjective (t ≫ j.inv)
    rw [← cancel_mono j.inv, zero_comp, ← hq, hq0 q, Adjunction.homEquiv_unit, Functor.map_zero,
      comp_zero]
  obtain ⟨s, hs⟩ := Pretriangulated.Triangle.coyoneda_exact₃ hS.singleTriangle
    hS.singleTriangle_distinguished (𝟙 ((DerivedCategory.singleFunctor _ 0).obj S.X₃))
    ((Category.id_comp _).trans (hz _))
  obtain ⟨s', rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective s
  exact hsplit ⟨s', (DerivedCategory.singleFunctor _ 0).map_injective
    (by rw [Functor.map_comp, CategoryTheory.Functor.map_id]; exact hs.symm)⟩

/-- The maps out of `M ⊗^L_A A'` into a module in degree zero are those out of `M ⊗_A A'`. -/
theorem nonempty_hom_single_equiv (M : ModuleCat.{u} A) (N : ModuleCat.{u} A') :
    Nonempty (((derivedExtendScalars φ).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶
      (DerivedCategory.singleFunctor _ 0).obj N) ≃ ((extendScalars φ.hom).obj M ⟶ N)) :=
  ⟨((derivedExtendScalarsAdj φ).homEquiv _ _).trans
    ((((restrictScalars.{u} φ.hom).mapDerivedCategorySingleFunctor 0).app N).homToEquiv.trans
      ((Functor.FullyFaithful.ofFullyFaithful
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0)).homEquiv.symm.trans
          ((extendRestrictScalarsAdj φ.hom).homEquiv M N).symm))⟩

/-- A flat module in degree zero goes to its tensor product with `A'` in degree zero. -/
theorem nonempty_derivedExtendScalars_flat_iso (M : ModuleCat.{u} A) [Module.Flat A M] :
    Nonempty ((derivedExtendScalars φ).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((extendScalars φ.hom).obj M)) := by
  let := (extendRestrictScalarsAdj φ.hom).left_adjoint_additive
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M
  let L := (((extendScalars.{u} φ.hom).mapHomologicalComplex _).obj K)
  let ψ := (extendRestrictScalarsAdj φ.hom).untransposeComplexHom (𝟙 L)
  have hK (i : ℤ) : Module.Flat A (K.X i) := by
    by_cases hi : i = 0
    · subst hi
      exact Module.Flat.of_linearEquiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv
    · have : Subsingleton (K.X i) := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
      have : Module.Free A (K.X i) := Module.Free.of_subsingleton A _
      exact Module.Flat.of_free
  have hψ : QuasiIso ((extendRestrictScalarsAdj φ.hom).transposeComplexHom ψ) := by
    have : (extendRestrictScalarsAdj φ.hom).transposeComplexHom ψ = 𝟙 L := by
      ext i : 1
      exact Equiv.symm_apply_apply _ _
    rw [this]
    infer_instance
  have := isIso_homEquiv_symm_of_flat φ 0 hK ψ
  exact ⟨(derivedExtendScalars φ).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).app _) ≪≫ @asIso _ _ _ _ _ this ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex _ (ComplexShape.up ℤ) 0).app _) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A') 0).app _).symm⟩

/-- Along an identity, `- ⊗^L_A A` is the identity functor. -/
theorem nonempty_derivedExtendScalars_id_iso :
    Nonempty (derivedExtendScalars (𝟙 A) ≅ 𝟭 (DerivedCategory (ModuleCat.{u} A))) := by
  let G := restrictScalars.{u} (CommRingCat.Hom.hom (𝟙 A))
  let α : G ≅ 𝟭 _ := restrictScalarsId' _ rfl
  let β : G.mapDerivedCategory ≅ 𝟭 (DerivedCategory (ModuleCat.{u} A)) :=
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (G.mapHomologicalComplex _ ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex α _ ≪≫
        Functor.mapHomologicalComplexIdIso _ _) _ ≪≫ Functor.leftUnitor _)
  exact ⟨((derivedExtendScalarsAdj (𝟙 A)).ofNatIsoRight β).leftAdjointUniq Adjunction.id⟩

/-- Derived extension of scalars along a composite is the composite of the two functors. -/
theorem nonempty_derivedExtendScalars_comp_iso {A'' : CommRingCat.{u}} (ψ : A' ⟶ A'')
    [HasDerivedCategory (ModuleCat.{u} A'')] :
    Nonempty (derivedExtendScalars φ ⋙ derivedExtendScalars ψ ≅
      derivedExtendScalars (φ ≫ ψ)) := by
  let G₁ := restrictScalars.{u} φ.hom
  let G₂ := restrictScalars.{u} ψ.hom
  let G := restrictScalars.{u} (φ ≫ ψ).hom
  let α : G₂ ⋙ G₁ ≅ G := (restrictScalarsComp' φ.hom ψ.hom _ rfl).symm
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((G₂ ⋙ G₁).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
      (G₂.mapDerivedCategory ⋙ G₁.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G₂.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G₁.mapDerivedCategoryFactors⟩
  let β : G₂.mapDerivedCategory ⋙ G₁.mapDerivedCategory ≅ G.mapDerivedCategory :=
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((G₂ ⋙ G₁).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
      (G.mapHomologicalComplex _ ⋙ DerivedCategory.Q) _ _
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex α _) _)
  exact ⟨(((derivedExtendScalarsAdj φ).comp (derivedExtendScalarsAdj ψ)).ofNatIsoRight
    β).leftAdjointUniq (derivedExtendScalarsAdj (φ ≫ ψ))⟩

/-- Along the identity of `ℤ`, the module `ℤ` in degree zero is kept. -/
theorem nonempty_derivedExtendScalars_int_iso :
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    Nonempty ((derivedExtendScalars (𝟙 (CommRingCat.of ℤ))).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} (CommRingCat.of ℤ)) 0).obj
          (ModuleCat.of (CommRingCat.of ℤ) ℤ)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} (CommRingCat.of ℤ)) 0).obj
          (ModuleCat.of (CommRingCat.of ℤ) ℤ)) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
  exact nonempty_derivedExtendScalars_self_iso (𝟙 (CommRingCat.of ℤ))

/-- Along the identity of `ℤ`, the module `ℤ` in degree one is kept in degree one. -/
theorem nonempty_derivedExtendScalars_int_single_one_iso :
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    Nonempty ((derivedExtendScalars (𝟙 (CommRingCat.of ℤ))).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} (CommRingCat.of ℤ)) 1).obj
          (ModuleCat.of (CommRingCat.of ℤ) ℤ)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} (CommRingCat.of ℤ)) 1).obj
          (ModuleCat.of (CommRingCat.of ℤ) ℤ)) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
  obtain ⟨e⟩ := nonempty_derivedExtendScalars_id_iso (A := CommRingCat.of ℤ)
  exact ⟨e.app _⟩

section

/-- The reduction homomorphism `ℤ ⟶ ℤ/2`. -/
abbrev reductionTwo : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 2) :=
  CommRingCat.ofHom (Int.castRingHom (ZMod 2))

variable [HasDerivedCategory.{w} (ModuleCat.{0} (CommRingCat.of ℤ))]
  [HasDerivedCategory.{w'} (ModuleCat.{0} (CommRingCat.of (ZMod 2)))]

/-- `ℤ/2 ⊗^L_ℤ ℤ/2` has a nonzero map to `(ℤ/2)[1]`, the extension `ℤ/4`. -/
theorem exists_derivedExtendScalars_zmod_two_hom_ne_zero :
    ∃ q : (derivedExtendScalars reductionTwo).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2))) ⟶
        ((DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (CommRingCat.of (ZMod 2)) (ZMod 2)))⟦(1 : ℤ)⟧, q ≠ 0 := by
  let f : ZMod 2 →ₗ[ℤ] ZMod 4 :=
    (AddMonoidHom.mk' (fun x : ZMod 2 ↦ (2 * x.val : ZMod 4)) (by decide)).toIntLinearMap
  let g : ZMod 4 →ₗ[ℤ] ZMod 2 :=
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap
  let S : ShortComplex (ModuleCat.{0} (CommRingCat.of ℤ)) :=
    ShortComplex.mk (ModuleCat.ofHom (R := CommRingCat.of ℤ) f)
      (ModuleCat.ofHom (R := CommRingCat.of ℤ) g)
      (by ext x; revert x; decide)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 (by
        intro (x : ZMod 4) (hx : g x = 0)
        exact (show ∀ x : ZMod 4, g x = 0 → ∃ y, f y = x by decide) x hx)
      mono_f := (ModuleCat.mono_iff_injective _).2
        (show Function.Injective f by decide)
      epi_g := (ModuleCat.epi_iff_surjective _).2
        (show Function.Surjective g by decide) }
  refine exists_hom_shift_ne_zero reductionTwo hS
    (ModuleCat.of (CommRingCat.of (ZMod 2)) (ZMod 2))
    ((AddEquiv.refl (ZMod 2)).toIntLinearEquiv.toModuleIso) ?_
  rintro ⟨s, hs⟩
  have h2 : (2 : ℤ) • s.hom (1 : ZMod 2) = 0 := by
    rw [← map_smul]
    exact (congrArg s.hom (show (2 : ℤ) • (1 : ZMod 2) = 0 by decide)).trans (map_zero _)
  exact (show ∀ y : ZMod 4, (2 : ℤ) • y = 0 → g y ≠ 1 by decide) _ h2
    (ConcreteCategory.congr_hom hs (1 : ZMod 2))


/-- `ℤ/2 ⊗^L_ℤ ℤ/2` is not a projective module in degree zero, so not `ℤ/2 ⊗_ℤ ℤ/2 = ℤ/2`. -/
theorem not_nonempty_derivedExtendScalars_zmod_two_iso :
    ¬ Nonempty ((derivedExtendScalars reductionTwo).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2))) ≅
        (DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (CommRingCat.of (ZMod 2)) (ZMod 2))) := by
  rintro ⟨i⟩
  obtain ⟨q, hq⟩ := exists_derivedExtendScalars_zmod_two_hom_ne_zero.{w, w'}
  have : Projective (ModuleCat.of (CommRingCat.of (ZMod 2)) (ZMod 2)) :=
    (IsProjective.iff_projective _).1 (inferInstanceAs (Module.Projective (ZMod 2) (ZMod 2)))
  refine hq ?_
  rw [← cancel_epi i.inv, comp_zero]
  exact eq_zero_of_projective_hom _

end

end ModuleCat
