import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Degree zero of a right derived functor

For a left exact functor `F`, the morphism from `(F X)[0]` to the right derived functor at `X[0]`
is an isomorphism on cohomology in degree zero; in negative degrees the cohomology vanishes.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [EnoughInjectives C] [PreservesFiniteLimits F]

omit [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [EnoughInjectives C] in
/-- A left exact functor preserves resolutions in degree zero: it sends a morphism from an object in
degree zero that is a quasi-isomorphism in degree zero to one with the same property. -/
theorem quasiIsoAt_zero_map (X : C) {L : CochainComplex C ℤ} [L.IsStrictlyGE 0]
    (f : (CochainComplex.singleFunctor C 0).obj X ⟶ L) [QuasiIsoAt f 0] :
    QuasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0 := by
  have hz : ∀ i : ℤ, i ≠ 0 → IsZero (((CochainComplex.singleFunctor C 0).obj X).X i) :=
    fun i hi => HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have h₁ : L.d (-1) 0 = 0 := (L.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _
  have hf : QuasiIsoAt f 0 := inferInstance
  rw [quasiIsoAt_iff' f (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros _
    ((hz (-1) (by simp)).eq_of_src _ _) ((hz 1 one_ne_zero).eq_of_tgt _ _) h₁] at hf
  obtain ⟨hex, hmono⟩ := hf
  have : Mono (f.f 0) := hmono
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros _
    ((F.map_isZero (hz (-1) (by simp))).eq_of_src _ _)
    ((F.map_isZero (hz 1 one_ne_zero)).eq_of_tgt _ _)
    (by change F.map (L.d (-1) 0) = 0; rw [h₁, F.map_zero])]
  exact ⟨hex.map_of_mono_of_preservesKernel F inferInstance inferInstance, F.map_mono (f.f 0)⟩

/-- For a left exact functor, `F X` is the cohomology in degree `0` of its derived functor. -/
theorem isIso_homology_map_toRightDerivedPlusSingle (X : C) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map (F.toRightDerivedPlusSingle.app X)) := by
  let K : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩
  have : K.obj.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor C 0).obj X) 0)
  obtain ⟨L, hL, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hM : M.obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C) _).2 hL
  have hfi : QuasiIso f.hom := hf
  have := F.quasiIsoAt_zero_map X f.hom
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let g : (HomotopyCategory.Plus.singleFunctor C 0).obj X ⟶ (HomotopyCategory.Plus.quotient C).obj M :=
    (HomotopyCategory.Plus.quotient C).map f
  have : IsIso (DerivedCategory.Plus.Qh.map g) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    rw [HomotopyCategory.Plus.quasiIso_iff]
    intro i
    exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors C
      (ComplexShape.up ℤ) i) f.hom).2 ((quasiIsoAt_iff_isIso_homologyMap f.hom i).1 inferInstance)
  have h1 : IsIso (H.map ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map g)) := by
    change IsIso ((DerivedCategory.homologyFunctor D 0).map (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom))))
    refine (NatIso.isIso_map_iff (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso D) _ ≪≫
      DerivedCategory.homologyFunctorFactors D 0) _).2 ?_
    exact (quasiIsoAt_iff_isIso_homologyMap _ 0).1 inferInstance
  have : IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj M)) := by
    dsimp [M]; infer_instance
  have h2 : IsIso (H.map (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj X))) := by
    have e := congrArg H.map (F.rightDerivedFunctorPlusUnit.naturality g)
    rw [H.map_comp, H.map_comp] at e
    have : IsIso ((DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).map g) :=
      Functor.map_isIso F.rightDerivedFunctorPlus (DerivedCategory.Plus.Qh.map g)
    have : IsIso (H.map (F.rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj X)) ≫
          H.map ((DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).map g)) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_right _
      (H.map ((DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).map g))
  change IsIso (H.map (DerivedCategory.Plus.Qh.map
    (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app X) ≫
      F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X)))
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' inferInstance h2

omit [PreservesFiniteLimits F] in
/-- The derived functor of an object has no cohomology in negative degrees. -/
theorem isZero_homology_rightDerivedFunctorPlus_single (X : C) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X))) := by
  let K : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩
  have : K.obj.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor C 0).obj X) 0)
  obtain ⟨L, hL, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hM : M.obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C) _).2 hL
  have hfi : QuasiIso f.hom := hf
  have hq : IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map f)) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    rw [HomotopyCategory.Plus.quasiIso_iff]
    intro j
    exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors C
      (ComplexShape.up ℤ) j) f.hom).2 ((quasiIsoAt_iff_isIso_homologyMap f.hom j).1 inferInstance)
  have : IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj M)) := by
    dsimp [M]; infer_instance
  let H := DerivedCategory.Plus.homologyFunctor D i
  let e : DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X) ≅
      DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj M) :=
    @asIso _ _ _ _ (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map f)) hq
  refine IsZero.of_iso ?_ (H.mapIso (F.rightDerivedFunctorPlus.mapIso e) ≪≫
    H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient C).obj M))).symm ≪≫
    (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso D) _ ≪≫
      DerivedCategory.homologyFunctorFactors D i).app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M.obj))
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero
      (CochainComplex.isZero_of_isStrictlyGE M.obj 0 i hi)))

end CategoryTheory.Functor
