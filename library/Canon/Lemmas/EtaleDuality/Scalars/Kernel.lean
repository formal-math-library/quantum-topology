import Canon.Lemmas.GeometricCanonicalBasis.DerivedTriangle
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Devissage

/-!
# The derived functor of the part that an endomorphism kills

Let `β` be an endomorphism of the identity functor of an abelian category `B` and `F : A ⥤ B` the
inclusion of the objects that `β` kills. Suppose that `β` is surjective on injective objects. The
right adjoint `G` of `F` is the kernel of `β`, so that its right derived functor has cohomology in
the degrees zero and one only. On the objects `F N` this cohomology is `N` in both degrees.

## Main results

* `EtaleDuality.isExactOnInjectives_counit`: the sequences `F (G I) ⟶ I ⟶ I` for injective objects.
* `EtaleDuality.prop_rightDerivedFunctorPlus_obj`: a triangulated subcategory that contains `N`
  contains the right derived functor of `G` at `F N`.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated
open ComparisonTheorems.GeometricCanonicalBasis

namespace EtaleDuality

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {F : A ⥤ B} {G : B ⥤ A}
  [F.Additive] [G.Additive] (adj : F ⊣ G) {β : 𝟭 B ⟶ 𝟭 B} [F.Full] [F.Faithful]

omit [F.Additive] [G.Additive] [F.Full] [F.Faithful] [Abelian A] in
/-- Subobjects of objects that `β` kills are killed by `β`. -/
theorem app_eq_zero_of_mono {X Y : B} (f : X ⟶ Y) [Mono f] (h : f ≫ β.app Y = 0) :
    β.app X = 0 :=
  zero_of_comp_mono f ((β.naturality f).symm.trans h)

omit [G.Additive] [F.Faithful] in
/-- If `F` is the inclusion of the objects that `β` kills and `β` is surjective on injective
objects, then `F (G I)` is the kernel of `β` on injective objects. -/
theorem isExactOnInjectives_counit (h₀ : ∀ N, β.app (F.obj N) = 0)
    (h : ∀ X, β.app X = 0 → F.essImage X) (h' : ∀ (I : B) [Injective I], Epi (β.app I)) :
    IsExactOnInjectives adj.counit β where
  comp_eq_zero := by
    ext X
    exact (β.naturality (adj.counit.app X)).trans ((congrArg (· ≫ _) (h₀ _)).trans zero_comp)
  shortExact I _ := by
    have := h' I
    have : Mono (adj.counit.app I) := by
      refine Abelian.mono_of_kernel_ι_eq_zero _ ?_
      obtain ⟨N, ⟨e⟩⟩ := h _ (app_eq_zero_of_mono (kernel.ι (adj.counit.app I))
        ((congrArg (_ ≫ ·) (h₀ _)).trans comp_zero))
      obtain ⟨b, hb⟩ := F.map_surjective (e.hom ≫ kernel.ι (adj.counit.app I))
      have hb₀ : b = 0 := (adj.homEquiv _ _).symm.injective (by
        rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hb, Category.assoc,
          kernel.condition, comp_zero, F.map_zero, zero_comp])
      rw [hb₀, F.map_zero] at hb
      exact zero_of_epi_comp _ hb.symm
    have hι : kernel.ι (β.app I) ≫ β.app I = 0 := kernel.condition _
    obtain ⟨N, ⟨e⟩⟩ := h _ (app_eq_zero_of_mono (kernel.ι (β.app I)) hι)
    have hl : F.map (adj.homEquiv _ _ (e.hom ≫ kernel.ι (β.app I))) ≫ adj.counit.app I =
        e.hom ≫ kernel.ι (β.app I) :=
      (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    refine { exact := (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ?_ }
    refine zero_of_epi_comp e.hom ?_
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) hl.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (cokernel.condition _)).trans comp_zero))

section Derived

variable [HasDerivedCategory B] [EnoughInjectives B]

attribute [local instance] commShiftRightDerivedFunctorPlus

omit [HasDerivedCategory B] [EnoughInjectives B] in
/-- The endomorphism of complexes is zero on an object that `β` kills. -/
theorem mapHomotopyCategoryPlusMap_app_single {X : B} (h : β.app X = 0) :
    (mapHomotopyCategoryPlusMap β).app ((HomotopyCategory.Plus.singleFunctor B 0).obj X) = 0 := by
  have h' : (NatTrans.mapHomologicalComplex β (.up ℤ)).app
      ((HomologicalComplex.single B (.up ℤ) 0).obj X) = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    refine app_eq_zero_of_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ?_
    rw [h, comp_zero]
  apply ObjectProperty.hom_ext
  exact (congrArg (HomotopyCategory.quotient B (.up ℤ)).map h').trans (Functor.map_zero _ _ _)

/-- The derived endomorphism is zero on an object that `β` kills. -/
theorem rightDerivedFunctorPlusMap_app_single {X : B} (h : β.app X = 0) :
    (rightDerivedFunctorPlusMap β).app ((Plus.singleFunctor B 0).obj X) = 0 := by
  let K := (HomotopyCategory.Plus.singleFunctor B 0).obj X
  have h₁ : (𝟭 B).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedFunctorPlusMap β).app (Plus.Qh.obj K) =
        Plus.Qh.map ((mapHomotopyCategoryPlusMap β).app K) ≫
          (𝟭 B).rightDerivedFunctorPlusUnit.app K :=
    Functor.rightDerivedNatTrans_app _ _ _ _ (HomotopyCategory.Plus.quasiIso B) _ K
  have : IsIso (𝟭 B).rightDerivedFunctorPlusUnit := inferInstance
  have := NatIso.isIso_app_of_isIso (𝟭 B).rightDerivedFunctorPlusUnit K
  rw [mapHomotopyCategoryPlusMap_app_single h, Functor.map_zero, zero_comp] at h₁
  have := IsIso.epi_of_iso ((𝟭 B).rightDerivedFunctorPlusUnit.app K)
  exact (cancel_epi ((𝟭 B).rightDerivedFunctorPlusUnit.app K)).1 (h₁.trans comp_zero.symm)

variable [HasDerivedCategory A] [EnoughInjectives A] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {adj}

omit [F.Full] [F.Faithful] in
/-- The cohomology of the right derived functor of `G` at `F N`, seen in `B`. -/
theorem nonempty_obj_homology_iso (h : IsExactOnInjectives adj.counit β) (N : A) (n : ℤ) :
    Nonempty (F.obj ((Plus.homologyFunctor A n).obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor B 0).obj (F.obj N)))) ≅
        (Plus.homologyFunctor B (n - 1)).obj ((Plus.singleFunctor B 0).obj (F.obj N)) ⊞
          (Plus.homologyFunctor B n).obj ((Plus.singleFunctor B 0).obj (F.obj N))) := by
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have h₀ : β.app (F.obj N) = 0 := by
    have h₁ : F.map (adj.unit.app N) ≫ adj.counit.app (F.obj N) = 𝟙 _ :=
      adj.left_triangle_components N
    have h₂ : adj.counit.app (F.obj N) ≫ β.app (F.obj N) = 0 := congr(($h.comp_eq_zero).app _)
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans comp_zero)))
  let K := (Plus.singleFunctor B 0).obj (F.obj N)
  let M := (𝟭 B).rightDerivedFunctorPlus.obj K
  have hT := inv_rot_of_distTriang _ (derivedTriangle_distinguished h K)
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT
    ((congrArg (· ≫ _) (rightDerivedFunctorPlusMap_app_single h₀)).trans zero_comp)
  let i : M ≅ K := (rightDerivedFunctorPlusId B).app K
  let e' : (G ⋙ F).rightDerivedFunctorPlus.obj K ≅ M⟦(-1 : ℤ)⟧ ⊞ M := e
  have := Limits.preservesBinaryBiproducts_of_preservesBiproducts (Plus.homologyFunctor B n)
  exact ⟨((rightDerivedFunctorPlusHomologyIso F n).app _).symm ≪≫
    (Plus.homologyFunctor B n).mapIso ((rightDerivedFunctorPlusCompIso G F).app K ≪≫ e') ≪≫
      (Plus.homologyFunctor B n).mapBiprod _ _ ≪≫
        biprod.mapIso (homologyShiftIso M (-1) n (n - 1) (by lia) ≪≫
          (Plus.homologyFunctor B _).mapIso i) ((Plus.homologyFunctor B n).mapIso i)⟩

/-- A triangulated subcategory that contains `N` contains the right derived functor of `G` at
`F N`. -/
theorem prop_rightDerivedFunctorPlus_obj (h : IsExactOnInjectives adj.counit β)
    {P : ObjectProperty (Plus A)} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {N : A}
    (hN : P ((Plus.singleFunctor A 0).obj N)) :
    P (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor B 0).obj (F.obj N))) := by
  let K := G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor B 0).obj (F.obj N))
  have hz {i : ℤ} (hi : i ≠ 0) :
      IsZero ((Plus.homologyFunctor B i).obj ((Plus.singleFunctor B 0).obj (F.obj N))) :=
    hi.lt_or_gt.elim (Plus.isZero_homology_of_isGE _ 0 i) (Plus.isZero_homology_of_isLE _ 0 i)
  let s : (Plus.homologyFunctor B 0).obj ((Plus.singleFunctor B 0).obj (F.obj N)) ≅ F.obj N :=
    (singleFunctorCompHomologyFunctorIso B 0).app _
  have hK {n : ℤ} (h₀ : n ≠ 0) (h₁ : n ≠ 1) : IsZero ((Plus.homologyFunctor A n).obj K) := by
    obtain ⟨e⟩ := nonempty_obj_homology_iso h N n
    have := ((biprod_isZero_iff _ _).2 ⟨hz (by lia), hz h₀⟩).of_iso e
    exact (IsZero.iff_id_eq_zero _).2 (F.map_injective (this.eq_of_src _ _))
  refine prop_of_homology P (b := 1) ((plus_isLE_iff _ _).2 fun i hi => hK (by lia) (by lia))
    fun n => ?_
  by_cases hn : n = 0 ∨ n = 1
  · obtain ⟨e⟩ := nonempty_obj_homology_iso h N n
    have i : (Plus.homologyFunctor A n).obj K ≅ N := F.preimageIso <| by
      by_cases h₀ : n = 0
      · subst h₀
        exact e ≪≫ (isoZeroBiprod (hz (by lia))).symm ≪≫ s
      · obtain rfl : n = 1 := hn.resolve_left h₀
        exact e ≪≫ (isoBiprodZero (hz h₀)).symm ≪≫ s
    exact P.prop_of_iso (((Plus.singleFunctors _).shiftIso (-n) n 0 (by lia)).app _ ≪≫
      (Plus.singleFunctor A n).mapIso i.symm) (P.le_shift (-n) _ hN)
  · exact P.prop_of_isZero ((Plus.singleFunctor A n).map_isZero (hK (by tauto) (by tauto)))

end Derived

end EtaleDuality
