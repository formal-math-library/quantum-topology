import Canon.Lemmas.ClassicalLanglands.Coherent.BaseChange.CechIso
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackTerms

/-!
# The Čech complex of a base change

The pullback maps of Čech complexes, indexed by the integers, lift the unit of `g^* ⊣ g_*` along
the Čech resolutions; for a cartesian square over affine bases their adjunct on the complexes of
modules is an isomorphism.

## Main results

* `cechResolution_pullback`: the lifting property.
* `isIso_transposeComplexHom_cechPullbackComplex`: the Čech complex commutes with base change.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (M : X.Modules) {ι : Type} [LinearOrder ι] [Fintype ι]
  (U : ι → X.Opens)

/-- The degree zero component of the Čech resolution. -/
lemma cechResolution_f_zero :
    (cechResolution U M).f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
      cechAugmentation U M ≫
        ((cechComplex U M).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv := by
  have h : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) := rfl
  rw [cechResolution, HomologicalComplex.comp_f]
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.extendSingleIso_inv_f _ _ _ _ h)
    (HomologicalComplex.extendMap_f (cechResolutionHom U M) _ h)).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1

/-- Pullback of sections as a map of integer-indexed Čech complexes of sheaves. -/
def cechPullbackComplex : cechCochainComplex U M ⟶
    ((pushforward g).mapHomologicalComplex _).obj
      (cechCochainComplex (preimageCover g U) ((pullback g).obj M)) :=
  (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map (cechPullback g M U) ≫
    (HomologicalComplex.mapExtendIso (pushforward g)
      (cechComplex (preimageCover g U) ((pullback g).obj M)) ComplexShape.embeddingUpNat).inv

lemma cechPullbackComplex_f {n : ℤ} {k : ℕ} (hk : ComplexShape.embeddingUpNat.f k = n) :
    (cechPullbackComplex g M U).f n =
      ((cechComplex U M).extendXIso ComplexShape.embeddingUpNat hk).hom ≫
        (cechPullback g M U).f k ≫
          (pushforward g).map ((cechComplex (preimageCover g U)
            ((pullback g).obj M)).extendXIso ComplexShape.embeddingUpNat hk).inv := by
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.extendMap_f (cechPullback g M U) _ hk)
    (congrArg Iso.inv (HomologicalComplex.mapExtendXIso_eq (pushforward g)
      (cechComplex (preimageCover g U) ((pullback g).obj M))
      ComplexShape.embeddingUpNat hk))).trans ?_
  simp

/-- The pullback map of Čech complexes lifts the unit along the Čech resolutions. -/
theorem cechResolution_pullback :
    (cechResolution U M).f 0 ≫ (cechPullbackComplex g M U).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
        (pullbackPushforwardAdjunction g).unit.app M ≫
          (pushforward g).map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).inv ≫
            (cechResolution (preimageCover g U) ((pullback g).obj M)).f 0) := by
  rw [cechResolution_f_zero, cechResolution_f_zero, cechPullbackComplex_f g M U (n := 0) (k := 0) rfl,
    Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  rw [← reassoc_of% (cechAugmentation_pullback g M U)]

section Modules

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} (f : X ⟶ Spec A) (f' : X' ⟶ Spec A')

lemma sectionsCechIso_hom_f {n : ℤ} {k : ℕ} (hk : ComplexShape.embeddingUpNat.f k = n) :
    (sectionsCechIso f U M).hom.f n =
      (sectionsFunctor f).map
          ((cechComplex U M).extendXIso ComplexShape.embeddingUpNat hk).hom ≫
        (FinsetComplex.mapIso (cechSystem U M) (sectionsFunctor f)).hom.f k ≫
          ((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
            ComplexShape.embeddingUpNat hk).inv := by
  refine (congrArg₂ (· ≫ ·) (congrArg Iso.hom (HomologicalComplex.mapExtendXIso_eq
    (sectionsFunctor f) (cechComplex U M) ComplexShape.embeddingUpNat hk))
    (HomologicalComplex.extendMap_f
      (FinsetComplex.mapIso (cechSystem U M) (sectionsFunctor f)).hom _ hk)).trans ?_
  simp

lemma cechModuleComplexMap_cechPullbackComplex_f (h : g ≫ f = f' ≫ Spec.map φ) {n : ℤ} {k : ℕ}
    (hk : ComplexShape.embeddingUpNat.f k = n) :
    (cechModuleComplexMap f f' g h (cechPullbackComplex g M U)).f n =
      ((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
          ComplexShape.embeddingUpNat hk).hom ≫
        (cechModulePullback g M U f f' h).f k ≫
          (ModuleCat.restrictScalars.{u} φ.hom).map
            ((FinsetComplex.complex (cechModuleSystem f' (preimageCover g U)
              ((pullback g).obj M))).extendXIso ComplexShape.embeddingUpNat hk).inv := by
  have : IsIso ((sectionsCechIso f U M).hom.f n) := inferInstance
  rw [← cancel_epi ((sectionsCechIso f U M).hom.f n)]
  have hinv : (sectionsCechIso f U M).hom.f n ≫ (sectionsCechIso f U M).inv.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
  simp only [cechModuleComplexMap, HomologicalComplex.comp_f, sectionsComplexMap,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
    reassoc_of% hinv]
  rw [cechPullbackComplex_f g M U hk, sectionsCechIso_hom_f M U f hk,
    sectionsCechIso_hom_f _ _ f' hk]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  let U' := preimageCover g U
  let M' := (pullback g).obj M
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let η := (sectionsPushforwardIso f f' g h).hom
  have hnat := η.naturality
    ((cechComplex U' M').extendXIso ComplexShape.embeddingUpNat hk).inv
  have hcompat : (sectionsFunctor f).map ((cechPullback g M U).f k) ≫
      η.app ((cechComplex U' M').X k) ≫
        R.map ((FinsetComplex.mapIso (cechSystem U' M') (sectionsFunctor f')).hom.f k) =
      (FinsetComplex.mapIso (cechSystem U M) (sectionsFunctor f)).hom.f k ≫
        (cechModulePullback g M U f f' h).f k :=
    congr(($(map_cechPullback_sections g M U f f' h)).f k)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  erw [reassoc_of% hnat, ← reassoc_of% hcompat]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [← R.map_comp_assoc, ← (sectionsFunctor f').map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {f f' g} {U}

/-- The adjunct of the map of complexes of modules is invertible in each degree. -/
theorem isIso_transpose_cechModulePullback_f [X.IsSeparated]
    (H : IsPullback g f' f (Spec.map φ)) [M.IsQuasicoherent] (haff : ∀ i, IsAffineOpen (U i))
    (k : ℕ) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).homEquiv _ _).symm
      ((cechModulePullback g M U f f' H.w).f k)) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom
  let G := cechModuleSystem f U M
  let G' := cechModuleSystem f' (preimageCover g U) ((pullback g).obj M)
  let γ (s : FinsetComplex.Simplex ι k) : (ModuleCat.extendScalars φ.hom).obj (G.obj s.1) ⟶
      G'.obj s.1 :=
    (adj.homEquiv _ _).symm ((cechModulePullbackSystem g M U f f' H.w).app s.1)
  have (s : FinsetComplex.Simplex ι k) : IsIso (γ s) :=
    isIso_transpose_cechModulePullbackSystem H M haff (Finset.card_pos.1 (by omega))
  let e := PreservesProduct.iso (ModuleCat.extendScalars.{u, u, u} φ.hom)
    fun s : FinsetComplex.Simplex ι k ↦ G.obj s.1
  suffices h : (adj.homEquiv _ _).symm ((cechModulePullback g M U f f' H.w).f k) =
      e.hom ≫ Limits.Pi.map γ by
    rw [h]; infer_instance
  refine Pi.hom_ext _ _ fun s ↦ ?_
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc]
  have hπ : e.hom ≫ Pi.π _ s =
      (ModuleCat.extendScalars φ.hom).map (Pi.π (fun s : FinsetComplex.Simplex ι k ↦ G.obj s.1) s) :=
    piComparison_comp_π _ _ _
  rw [hπ]
  refine (adj.homEquiv_naturality_right_symm _ _).symm.trans
    ((congrArg (adj.homEquiv _ _).symm ?_).trans (adj.homEquiv_naturality_left_symm _ _))
  have hp := cechModulePullback_f_proj g M U f f' H.w k s.1
  rw [FinsetComplex.proj, dif_pos s.2, FinsetComplex.proj, dif_pos s.2] at hp
  exact hp

/-- The Čech complex of modules commutes with base change. -/
theorem isIso_transposeComplexHom_cechPullbackComplex [X.IsSeparated]
    (H : IsPullback g f' f (Spec.map φ)) [M.IsQuasicoherent] (haff : ∀ i, IsAffineOpen (U i)) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).transposeComplexHom
      (cechModuleComplexMap f f' g H.w (cechPullbackComplex g M U))) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom
  let ψ := cechModuleComplexMap f f' g H.w (cechPullbackComplex g M U)
  have (n : ℤ) : IsIso ((adj.transposeComplexHom ψ).f n) := by
    by_cases hn : ∃ k, ComplexShape.embeddingUpNat.f k = n
    · obtain ⟨k, hk⟩ := hn
      have := isIso_transpose_cechModulePullback_f M H haff k
      show IsIso ((adj.homEquiv _ _).symm (ψ.f n))
      rw [cechModuleComplexMap_cechPullbackComplex_f g M U f f' H.w hk,
        adj.homEquiv_naturality_left_symm]
      erw [adj.homEquiv_naturality_right_symm]
      infer_instance
    · refine ⟨0, IsZero.eq_of_src ?_ _ _, IsZero.eq_of_src ?_ _ _⟩
      · exact Functor.map_isZero (ModuleCat.extendScalars.{u, u, u} φ.hom) ((FinsetComplex.complex (cechModuleSystem f U M)).isZero_extend_X
          _ n fun k hk ↦ hn ⟨k, hk⟩)
      · exact (FinsetComplex.complex (cechModuleSystem f' (preimageCover g U)
          ((pullback g).obj M))).isZero_extend_X _ n fun k hk ↦ hn ⟨k, hk⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end Modules

end AlgebraicGeometry.Scheme.Modules
