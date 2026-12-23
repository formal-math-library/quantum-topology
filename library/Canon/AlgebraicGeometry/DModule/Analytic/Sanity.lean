import Canon.AlgebraicGeometry.DModule.Analytic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

set_option backward.isDefEq.respectTransparency.types false

namespace SheafOfModules

variable {X Y : TopCat.{u}}

section Analytification

variable {𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {𝒪an : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {h : Y ⟶ X}
  (φ : 𝒪 ⟶ ((Opens.map h).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj 𝒪an)

/-- `Opens.map h` is final (each comma category has the terminal object `⊤`). -/
instance opensMap_final (h : Y ⟶ X) : (Opens.map h).Final where
  out V := isConnected_of_isTerminal _
    (IsTerminal.ofUniqueHom
      (Y := StructuredArrow.mk (Y := (⊤ : Opens X)) (homOfLE (by simp) : V ⟶ (Opens.map h).obj ⊤))
      (fun _ => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun _ _ => by ext; exact Subsingleton.elim _ _))

/-- `an` is a left adjoint. -/
instance : (analytification φ).IsLeftAdjoint := (pullbackPushforwardAdjunction.{u} φ).isLeftAdjoint

/-- `an` is additive. -/
instance : (analytification φ).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (analytification φ)
  Functor.additive_of_preservesBinaryBiproducts _

/-- `an` is left adjoint to `h_*`: `Hom(F^an, G) = Hom(F, h_* G)`.
Catalogue: rt-con-analytification-functor. -/
theorem analytification_adjunction : Nonempty (analytification φ ⊣ pushforward.{u} φ) :=
  ⟨pullbackPushforwardAdjunction.{u} φ⟩

/-- `an` sends the free module on `I` to the free module on `I`.
Catalogue: rt-con-analytification-functor. -/
theorem analytification_free (I : Type u) :
    Nonempty ((analytification φ).obj (free (R := 𝒪) I) ≅ free (R := 𝒪an) I) :=
  ⟨pullbackObjFreeIso φ I⟩

/-- On complexes concentrated in degree `0`, the derived `an` is `an`.
Catalogue: rt-con-analytification-functor. -/
theorem derivedAnalytification_single [HasDerivedCategory (SheafOfModules.{u} 𝒪)]
    [HasDerivedCategory (SheafOfModules.{u} 𝒪an)] [PreservesFiniteLimits (analytification φ)] :
    Nonempty (DerivedCategory.singleFunctor _ 0 ⋙ derivedAnalytification φ ≅
      analytification φ ⋙ DerivedCategory.singleFunctor _ 0) :=
  ⟨(analytification φ).mapDerivedCategorySingleFunctor 0⟩

end Analytification

section LocalCohomology

variable (𝒮 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Degenerate case `Z = X`: every section is supported in `X`, `Γ_X(M) ≅ M`.
Catalogue: rt-con-analytic-local-cohomology. -/
theorem localSectionsFunctor_top (M : SheafOfModules.{u} 𝒮) :
    Nonempty ((localSectionsFunctor 𝒮 ⊤).obj M ≅ M) := by
  have : IsEmpty ((Opens.toTopCat X).obj (⊤ : Closeds X).compl) :=
    ⟨fun x => x.2 (by simp)⟩
  have hη : (pullbackPushforwardAdjunction.{u} (TopCat.Sheaf.inverseImageRingUnit
      (Opens.inclusion' (⊤ : Closeds X).compl) 𝒮)).unit.app M = 0 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply (forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u}).map_injective
    exact (TopCat.Sheaf.isTerminalOfEqEmpty (C := AddCommGrpCat.{u})
      (X := (Opens.toTopCat X).obj (⊤ : Closeds X).compl)
      (⟨_, ((pullback.{u} (TopCat.Sheaf.inverseImageRingUnit
        (Opens.inclusion' (⊤ : Closeds X).compl) 𝒮)).obj M).isSheaf⟩ :
          CategoryTheory.Sheaf _ AddCommGrpCat.{u})
      (U := (Opens.map (Opens.inclusion' (⊤ : Closeds X).compl)).obj V.unop)
      (Opens.ext (Set.ext fun x => isEmptyElim x))).hom_ext _ _
  exact ⟨kernelIsoOfEq hη ≪≫ kernelZeroIsoSource⟩

section Support

variable (W : Opens X)

/-- The image functor of the open embedding `W → X` is continuous. -/
instance isContinuous_openFunctor : W.isOpenEmbedding.functor.IsContinuous
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj W)) (Opens.grothendieckTopology X) :=
  W.isOpenEmbedding.functor_isContinuous

/-- The restriction `𝒮|_W` of a sheaf of rings to an open `W`. -/
abbrev openRestrictRing :
    CategoryTheory.Sheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj W)) RingCat.{u} :=
  (W.isOpenEmbedding.functor.sheafPushforwardContinuous RingCat.{u} _ _).obj 𝒮

/-- The restriction map `𝒮 ⟶ j_*(𝒮|_W)`. -/
abbrev openRestrictRingMap :
    𝒮 ⟶ (TopCat.Sheaf.pushforward RingCat.{u} (Opens.inclusion' W)).obj (openRestrictRing 𝒮 W) :=
  (Functor.sheafPushforwardContinuousNatTrans W.isOpenEmbedding.isOpenMap.adjunction.counit
    RingCat.{u} (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).app 𝒮

/-- The ring map `j⁻¹𝒮 ⟶ 𝒮|_W` adjoint to the restriction map. -/
abbrev inverseImageToRestrict :
    (TopCat.Sheaf.pullback RingCat.{u} (Opens.inclusion' W)).obj 𝒮 ⟶ openRestrictRing 𝒮 W :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} (Opens.inclusion' W)).homEquiv
    _ _).symm (openRestrictRingMap 𝒮 W)

/-- `𝒮 ⟶ j_* j⁻¹𝒮 ⟶ j_*(𝒮|_W)` is the restriction map. -/
theorem inverseImageRingUnit_comp_restrict :
    TopCat.Sheaf.inverseImageRingUnit (Opens.inclusion' W) 𝒮 ≫
      (TopCat.Sheaf.pushforward RingCat.{u} (Opens.inclusion' W)).map
        (inverseImageToRestrict 𝒮 W) = openRestrictRingMap 𝒮 W :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} (Opens.inclusion' W)).homEquiv_unit
    _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The restriction `M ⟶ j_*(M|_W)` of sheaves of `𝒮`-modules, `s ↦ s|_{U ∩ W}`. -/
def openRestrictHom (M : SheafOfModules.{u} 𝒮) :
    M ⟶ (pushforward.{u} (TopCat.Sheaf.inverseImageRingUnit (Opens.inclusion' W) 𝒮)).obj
      ((pushforward.{u} (inverseImageToRestrict 𝒮 W)).obj M) :=
  (pushforwardNatTrans (𝟙 𝒮) W.isOpenEmbedding.isOpenMap.adjunction.counit).app M ≫
    (pushforwardCongr (F := Opens.map (Opens.inclusion' W) ⋙ W.isOpenEmbedding.functor)
      (R := 𝒮) (S := 𝒮)
      ((Category.id_comp _).trans (inverseImageRingUnit_comp_restrict 𝒮 W).symm)).hom.app M ≫
    (pushforwardComp _ _).inv.app M

end Support

/-- The kernel of a unit `η_M` is killed by every map `M ⟶ R N`. -/
theorem kernel_ι_unit_comp {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (M : C) [HasKernel (adj.unit.app M)] {N : D}
    (g : M ⟶ R.obj N) : kernel.ι (adj.unit.app M) ≫ g = 0 := by
  have h := adj.homEquiv_unit M N ((adj.homEquiv M N).symm g)
  rw [Equiv.apply_symm_apply] at h
  rw [h, kernel.condition_assoc, zero_comp]

variable {𝒮} in
/-- The unit `η_M : M ⟶ j_* j^* M`, `j : X ∖ Z → X`, whose kernel is `Γ_Z(M)`. -/
abbrev localSectionsUnit (Z : Closeds X) (M : SheafOfModules.{u} 𝒮) :=
  (pullbackPushforwardAdjunction.{u}
    (TopCat.Sheaf.inverseImageRingUnit (Opens.inclusion' Z.compl) 𝒮)).unit.app M

/-- A section of `Γ_Z(M)` over `U` restricts to `0` on `U ∩ (X ∖ Z)`. -/
theorem localSectionsUnit_kernel_restrict (Z : Closeds X) (M : SheafOfModules.{u} 𝒮)
    (U : Opens X) (t : (kernel (localSectionsUnit Z M)).val.obj (op U)) :
    (M.val.map (Z.compl.isOpenEmbedding.isOpenMap.adjunction.counit.app U).op).hom
      (((kernel.ι (localSectionsUnit Z M)).val.app (op U)).hom t) = 0 :=
  congrArg (fun f => (f.val.app (op U)).hom t)
    (kernel_ι_unit_comp _ M (openRestrictHom 𝒮 Z.compl M))

/-- Restriction along an identity is the identity. -/
theorem presheafOfModules_map_id_apply {R : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    (P : PresheafOfModules.{u} R) (V : (Opens X)ᵒᵖ) (x : P.obj V) :
    (P.map (𝟙 V)).hom x = x := by
  simp only [PresheafOfModules.map_id, ModuleCat.restrictScalarsId'_inv_app,
    ModuleCat.restrictScalarsId'App_inv_apply]

/-- Support description: a section `s` of `M` over `U` comes from `Γ_Z(M)` iff its restriction
to `U ∖ Z` is `0`.
Catalogue: rt-con-analytic-local-cohomology. -/
theorem localSectionsFunctor_mem_iff (Z : Closeds X) (M : SheafOfModules.{u} 𝒮) (U : Opens X)
    (s : M.val.obj (op U)) :
    (∃ t : ((localSectionsFunctor 𝒮 Z).obj M).val.obj (op U),
      ((kernel.ι _ : (localSectionsFunctor 𝒮 Z).obj M ⟶ M).val.app (op U)).hom t = s) ↔
      (M.val.map (homOfLE (inf_le_left : U ⊓ Z.compl ≤ U)).op).hom s = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    have hle : U ⊓ Z.compl ≤ Z.compl.isOpenEmbedding.functor.obj
        ((Opens.map (Opens.inclusion' Z.compl)).obj U) :=
      (Opens.functor_map_eq_inf Z.compl U).ge
    rw [PresheafOfModules.congr_map_apply _ (show (homOfLE inf_le_left).op =
      (Z.compl.isOpenEmbedding.isOpenMap.adjunction.counit.app U).op ≫ (homOfLE hle).op from rfl),
      PresheafOfModules.map_comp_apply, localSectionsUnit_kernel_restrict 𝒮 Z M U t]
    exact map_zero (M.val.map (homOfLE hle).op).hom
  · intro hs
    let P := (pullback.{u} (TopCat.Sheaf.inverseImageRingUnit (Opens.inclusion' Z.compl) 𝒮)).obj M
    have hGle : (Opens.map (Opens.inclusion' Z.compl)).obj U ≤
        (Opens.map (Opens.inclusion' Z.compl)).obj (U ⊓ Z.compl) := fun x hx => ⟨hx, x.2⟩
    have h1 : (P.val.map ((Opens.map (Opens.inclusion' Z.compl)).map
        (homOfLE (inf_le_left : U ⊓ Z.compl ≤ U))).op).hom
          (((localSectionsUnit Z M).val.app (op U)).hom s) = 0 :=
      (PresheafOfModules.naturality_apply (localSectionsUnit Z M).val
        (homOfLE (inf_le_left : U ⊓ Z.compl ≤ U)).op s).symm.trans
        ((congrArg ((localSectionsUnit Z M).val.app (op (U ⊓ Z.compl))).hom hs).trans
          (map_zero _))
    have h2 := congrArg (P.val.map (homOfLE hGle).op).hom h1
    rw [← PresheafOfModules.map_comp_apply, PresheafOfModules.congr_map_apply _
      (show ((Opens.map (Opens.inclusion' Z.compl)).map
        (homOfLE (inf_le_left : U ⊓ Z.compl ≤ U))).op ≫ (homOfLE hGle).op = 𝟙 _ from rfl),
      presheafOfModules_map_id_apply] at h2
    have hη : ((localSectionsUnit Z M).val.app (op U)).hom s = 0 := h2.trans (map_zero _)
    let E := evaluation 𝒮 (op U)
    have e1 := congrArg
      (fun f => f.hom ((ModuleCat.kernelIsoKer (E.map (localSectionsUnit Z M))).inv ⟨s, hη⟩))
      (PreservesKernel.iso_inv_ι E (localSectionsUnit Z M))
    refine ⟨(PreservesKernel.iso E (localSectionsUnit Z M)).inv.hom
      ((ModuleCat.kernelIsoKer (E.map (localSectionsUnit Z M))).inv ⟨s, hη⟩), ?_⟩
    exact e1.trans (ModuleCat.kernelIsoKer_inv_kernel_ι_apply _ _)

/-- Degenerate case `Z = ∅`: no nonzero section is supported in `∅`, `Γ_∅(M) = 0`.
Catalogue: rt-con-analytic-local-cohomology. -/
theorem localSectionsFunctor_bot (M : SheafOfModules.{u} 𝒮) :
    IsZero ((localSectionsFunctor 𝒮 ⊥).obj M) := by
  change IsZero (kernel (localSectionsUnit ⊥ M))
  refine IsZero.of_mono_eq_zero (kernel.ι (localSectionsUnit ⊥ M)) ?_
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext t
  have hle : V.unop ≤ V.unop ⊓ (⊥ : Closeds X).compl := fun x hx => ⟨hx, fun h => h⟩
  have h0 := (localSectionsFunctor_mem_iff 𝒮 ⊥ M V.unop _).1 ⟨t, rfl⟩
  have h1 : (M.val.map (homOfLE hle).op).hom ((M.val.map
      (homOfLE (inf_le_left : V.unop ⊓ (⊥ : Closeds X).compl ≤ V.unop)).op).hom
        (((kernel.ι (localSectionsUnit ⊥ M)).val.app V).hom t)) = 0 := by
    rw [h0]; exact map_zero _
  rw [← PresheafOfModules.map_comp_apply, PresheafOfModules.congr_map_apply _
    (show (homOfLE (inf_le_left : V.unop ⊓ (⊥ : Closeds X).compl ≤ V.unop)).op ≫
      (homOfLE hle).op = 𝟙 V from rfl), presheafOfModules_map_id_apply] at h1
  exact h1

variable (Z : Closeds X) [HasDerivedCategory (SheafOfModules.{u} 𝒮)]
  [EnoughInjectives (SheafOfModules.{u} 𝒮)]

/-- `RΓ_Z` is the right derived functor of `Γ_Z` (universal property, unit as comparison).
Catalogue: rt-con-analytic-local-cohomology. -/
theorem analyticLocalCohomology_isRightDerivedFunctor :
    (analyticLocalCohomology 𝒮 Z).IsRightDerivedFunctor
      (localSectionsFunctor 𝒮 Z).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso _) :=
  inferInstanceAs ((localSectionsFunctor 𝒮 Z).rightDerivedFunctorPlus.IsRightDerivedFunctor _ _)

/-- On a bounded below complex of injectives `K`, `RΓ_Z(K) ≅ Γ_Z(K)`.
Catalogue: rt-con-analytic-local-cohomology. -/
theorem analyticLocalCohomology_injective (K : HomotopyCategory.Plus (SheafOfModules.{u} 𝒮))
    [∀ n : ℤ, Injective (K.obj.as.X n)] :
    Nonempty ((analyticLocalCohomology 𝒮 Z).obj (DerivedCategory.Plus.Qh.obj K) ≅
      DerivedCategory.Plus.Qh.obj ((localSectionsFunctor 𝒮 Z).mapHomotopyCategoryPlus.obj K)) :=
  ⟨(asIso ((localSectionsFunctor 𝒮 Z).rightDerivedFunctorPlusUnit.app K)).symm⟩

end LocalCohomology

end SheafOfModules

namespace TopCat.Sheaf

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  (J : ∀ U : (Opens X)ᵒᵖ, Ideal (𝒪.obj.obj U))
  (hJ : ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V), (J U).map (𝒪.obj.map i).hom ≤ J V)

/-- The tower starts at `𝒪/J^0 = 𝒪/𝒪 = 0`.
Catalogue: rt-con-formal-completion-sheaf-along-closed-subspace. -/
theorem powerQuotient_zero (U : (Opens X)ᵒᵖ) : Subsingleton ((powerQuotient 𝒪 J hJ 0).obj U) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J U ^ 0) a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J U ^ 0) b
    exact Ideal.Quotient.eq.2 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)⟩

/-- `𝒪_{X|Y}` projects to every `𝒪/J^k`, compatibly with the transitions `𝒪/J^{k+1} → 𝒪/J^k`.
Catalogue: rt-con-formal-completion-sheaf-along-closed-subspace. -/
theorem formalCompletion_cone : ∃ p : ∀ k : ℕ, formalCompletion 𝒪 J hJ ⟶
    (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).obj (powerQuotient 𝒪 J hJ k),
    ∀ k, p (k + 1) ≫ (presheafToSheaf _ _).map (powerQuotientSucc 𝒪 J hJ k) = p k :=
  ⟨fun k => limit.π _ (op k), fun k => by
    have h := limit.w (Functor.ofOpSequence (powerQuotientSucc 𝒪 J hJ) ⋙
      presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (homOfLE (Nat.le_succ k)).op
    simp only [Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ] at h
    exact h⟩

/-- Degenerate case `Y = ∅` (`J = 𝒪`): the formal completion is the zero sheaf (terminal).
Catalogue: rt-con-formal-completion-sheaf-along-closed-subspace. -/
theorem formalCompletion_top :
    Nonempty (IsTerminal (formalCompletion 𝒪 (fun _ => ⊤) (fun _ => le_top))) := by
  have hR : ∀ (k : ℕ) (U : (Opens X)ᵒᵖ),
      IsTerminal ((powerQuotient 𝒪 (fun _ => ⊤) (fun _ => le_top) k).obj U) := by
    intro k U
    have hs : ∀ a b : (powerQuotient 𝒪 (fun _ => ⊤) (fun _ => le_top) k).obj U, a = b := by
      intro a b
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := (⊤ : Ideal (𝒪.obj.obj U)) ^ k) a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := (⊤ : Ideal (𝒪.obj.obj U)) ^ k) b
      exact Ideal.Quotient.eq.2 (by rw [Ideal.top_pow]; exact Submodule.mem_top)
    exact IsTerminal.ofUniqueHom (fun A => CommRingCat.ofHom
      { toFun := fun _ => 0, map_one' := hs _ _, map_mul' := fun _ _ => hs _ _,
        map_zero' := rfl, map_add' := fun _ _ => hs _ _ })
      (fun _ _ => CommRingCat.hom_ext (RingHom.ext fun _ => hs _ _))
  have hP : ∀ k, IsTerminal (powerQuotient 𝒪 (fun _ => ⊤) (fun _ => le_top) k) := fun k =>
    IsTerminal.ofUniqueHom
      (fun _ =>
        { app := fun U => (hR k U).from _, naturality := fun _ _ _ => (hR k _).hom_ext _ _ })
      (fun _ _ => NatTrans.ext (funext fun U => (hR k U).hom_ext _ _))
  have hS : ∀ k, IsTerminal ((presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).obj
      (powerQuotient 𝒪 (fun _ => ⊤) (fun _ => le_top) k)) := fun k =>
    IsTerminal.isTerminalObj (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}) _
      (hP k)
  exact ⟨IsTerminal.ofUniqueHom
    (fun A => limit.lift
      (Functor.ofOpSequence (powerQuotientSucc 𝒪 (fun _ => ⊤) (fun _ => le_top)) ⋙
        presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u})
        ⟨A, fun k => (hS k.unop).from A, fun _ _ _ => (hS _).hom_ext _ _⟩)
    (fun _ _ => limit.hom_ext fun k => (hS k.unop).hom_ext _ _)⟩

end TopCat.Sheaf
