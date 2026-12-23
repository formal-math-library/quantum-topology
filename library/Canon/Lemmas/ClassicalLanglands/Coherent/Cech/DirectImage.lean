import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support

/-!
# Derived global sections of a direct image

Let `g : Y ⟶ X` be a morphism of separated schemes over `Spec A` and `M` quasi-coherent on `Y`
with a finite affine cover whose Čech complex over the preimage of each open of some affine cover
of `X` is exact in positive degrees. The direct image of the Čech resolution of `M` is then a resolution of
`g_* M` by modules without higher cohomology, so `RΓ(X, g_* M)` is the Čech complex of `M`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedSectionsObjDirectImageIso`.
-/

universe w₁ w₂ u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {ι : Type} [LinearOrder ι] [Fintype ι]
  (V : ι → Y.Opens) (M : Y.Modules)

/-- The Čech complexes over the preimages of the opens of some affine cover of the target are
exact in positive degrees. -/
def IsCechExactLocally : Prop :=
  ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ ∀ n,
    (ShortComplex.mk (FinsetComplex.d (cechSectionsSystem V M (g ⁻¹ᵁ W)) n)
      (FinsetComplex.d (cechSectionsSystem V M (g ⁻¹ᵁ W)) (n + 1))
      (FinsetComplex.d_comp_d (cechSectionsSystem V M (g ⁻¹ᵁ W)) n)).Exact

/-- The direct image of the Čech complex of sheaves. -/
abbrev directImageCechComplex : CochainComplex X.Modules ℕ :=
  ((pushforward g).mapHomologicalComplex _).obj (cechComplex V M)

/-- The direct image of the augmentation. -/
def directImageAugmentation : (pushforward g).obj M ⟶ (directImageCechComplex g V M).X 0 :=
  (pushforward g).map (cechAugmentation V M)

lemma directImageAugmentation_comp_d :
    directImageAugmentation g V M ≫ (directImageCechComplex g V M).d 0 1 = 0 :=
  ((pushforward g).map_comp _ _).symm.trans
    ((congrArg _ (cechAugmentation_comp_d V M)).trans (Functor.map_zero _ _ _))

variable {g V M}

/-- The terms of the direct image of the Čech complex are quasi-coherent. -/
theorem isQuasicoherent_directImageCechComplex [X.IsSeparated] [Y.IsSeparated] [M.IsQuasicoherent]
    (haff : ∀ i, IsAffineOpen (V i)) (n : ℕ) :
    ((directImageCechComplex g V M).X n).IsQuasicoherent := by
  have hs (s : FinsetComplex.Simplex ι n) :
      ((pushforward g).obj ((cechSystem V M).obj s.1)).IsQuasicoherent := by
    let D : Y.Opens := s.1.inf V
    have hD : IsAffineOpen D :=
      isAffineOpen_finsetInf haff (Finset.card_pos.mp (by omega : 0 < s.1.card))
    have : IsAffine D := hD
    have : IsAffineHom (D.ι ≫ g) := MorphismProperty.of_postcomp (W := @IsAffineHom)
      (W' := @IsSeparated) (D.ι ≫ g) (terminal.from X) inferInstance inferInstance
    have := isQuasicoherent_pushforward_obj (M := M.restrict D.ι) (D.ι ≫ g)
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((pushforwardComp D.ι g).app (M.restrict D.ι)).symm this
  let e : FinsetComplex.Simplex ι n ≃ ULift.{u} (FinsetComplex.Simplex ι n) := Equiv.ulift.symm
  let P : ULift.{u} (FinsetComplex.Simplex ι n) → X.Modules :=
    fun s ↦ (pushforward g).obj ((cechSystem V M).obj s.down.1)
  have (s : ULift.{u} (FinsetComplex.Simplex ι n)) : (P s).IsQuasicoherent := hs s.down
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((Pi.reindex e P).symm ≪≫ (PreservesProduct.iso (pushforward g)
      fun s : FinsetComplex.Simplex ι n ↦ (cechSystem V M).obj s.1).symm))
    (isQuasicoherent_pi P)

/-- The direct image of the Čech complex is exact in positive degrees. -/
theorem exact_directImageCechComplex [X.IsSeparated] [Y.IsSeparated] [M.IsQuasicoherent]
    (haff : ∀ i, IsAffineOpen (V i)) (h : IsCechExactLocally g V M) (n : ℕ) :
    ((directImageCechComplex g V M).sc' n (n + 1) (n + 1 + 1)).Exact := by
  let S := (directImageCechComplex g V M).sc' n (n + 1) (n + 1 + 1)
  have : S.X₁.IsQuasicoherent := isQuasicoherent_directImageCechComplex haff n
  have : S.X₂.IsQuasicoherent := isQuasicoherent_directImageCechComplex haff (n + 1)
  have : S.X₃.IsQuasicoherent := isQuasicoherent_directImageCechComplex haff (n + 1 + 1)
  have := isQuasicoherent_kernel S.g
  let l := kernel.lift S.g S.f S.zero
  have := isQuasicoherent_cokernel l
  suffices hz : IsZero (cokernel l) by
    rw [S.exact_iff_epi_kernel_lift]
    exact Preadditive.epi_of_isZero_cokernel l hz
  refine isZero_of_forall_isZeroAt fun x ↦ ?_
  obtain ⟨W, hW, hxW, hex⟩ := h x
  rw [isZeroAt_iff_notMem_support hW hxW, Module.notMem_support_iff']
  refine fun z ↦ ⟨1, fun h ↦ (hW.primeIdealOf ⟨x, hxW⟩).isPrime.one_notMem h, ?_⟩
  rw [one_smul]
  obtain ⟨c, rfl⟩ := app_surjective_of_epi hW (cokernel.π l) z
  let t : Γ((cechComplex V M).X (n + 1), g ⁻¹ᵁ W) := (kernel.ι S.g).app W c
  have ht : ((cechComplex V M).d (n + 1) (n + 1 + 1)).app (g ⁻¹ᵁ W) t = 0 :=
    congr(($(kernel.condition S.g)).app W c)
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (hex n)
    ((cechObjEquiv V M (g ⁻¹ᵁ W) (n + 1)).hom t)
    ((cechObjEquiv_d V M (g ⁻¹ᵁ W) (n + 1) t).symm.trans ((congrArg _ ht).trans (map_zero _)))
  let b : Γ(S.X₁, W) := (cechObjEquiv V M (g ⁻¹ᵁ W) n).inv y
  have hb : S.f.app W b = (kernel.ι S.g).app W c := by
    apply (ConcreteCategory.bijective_of_isIso (cechObjEquiv V M (g ⁻¹ᵁ W) (n + 1)).hom).injective
    refine (cechObjEquiv_d V M (g ⁻¹ᵁ W) n _).trans ?_
    rw [Iso.inv_hom_id_apply]
    exact hy
  have hc : c = l.app W b := app_injective_of_mono (kernel.ι S.g) W (by
    rw [← hb, ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.lift_ι])
  rw [hc, ← ConcreteCategory.comp_apply, ← Hom.comp_app, cokernel.condition]
  rfl

variable (g V M)

/-- The direct image of the Čech resolution, indexed by the natural numbers. -/
def directImageResolutionHom :
    (CochainComplex.single₀ X.Modules).obj ((pushforward g).obj M) ⟶
      directImageCechComplex g V M :=
  ((directImageCechComplex g V M).fromSingle₀Equiv ((pushforward g).obj M)).symm
    ⟨directImageAugmentation g V M, directImageAugmentation_comp_d g V M⟩

variable {g V M}

/-- The direct image of the Čech resolution is a resolution. -/
theorem quasiIso_directImageResolutionHom [X.IsSeparated] [Y.IsSeparated] [M.IsQuasicoherent]
    (hV : ⨆ i, V i = ⊤) (haff : ∀ i, IsAffineOpen (V i)) (h : IsCechExactLocally g V M) : QuasiIso (directImageResolutionHom g V M) := by
  have : PreservesFiniteLimits (pushforward g) :=
    PreservesLimitsOfSize.preservesFiniteLimits.{u, u} _
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · obtain ⟨hex, hmono⟩ := exact_cechAugmentation M hV
      have hex' := hex.map_of_mono_of_preservesKernel (pushforward g) hmono inferInstance
      refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
        ⟨hex', (pushforward g).map_mono (cechAugmentation V M)⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
          simp only [directImageResolutionHom, Iso.refl_hom]
          erw [Category.comp_id, Category.id_comp]
          exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
            (C := directImageCechComplex g V M) (directImageAugmentation g V M)
            (directImageAugmentation_comp_d g V M)).symm)
        (by simp)
    all_goals simp
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
      exact exact_directImageCechComplex haff h n
    · apply CochainComplex.exactAt_succ_single_obj

/-- On a separated scheme, the direct image of the extension of a quasi-coherent module from an
affine open is acyclic. -/
theorem isAcyclicOn_pushforward_extendOpen [X.IsSeparated] [M.IsQuasicoherent] {D : Y.Opens}
    (hD : IsAffineOpen D) : ((pushforward g).obj (extendOpen D M)).IsAcyclicOn ⊤ := by
  have : IsAffine D := hD
  have : IsAffineHom (D.ι ≫ g) := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) (D.ι ≫ g) (terminal.from X) inferInstance inferInstance
  exact (isAcyclicOn_pushforward_of_isAffineOpen (D.ι ≫ g) (M.restrict D.ι)
    (isAffineOpen_top _)).of_iso ((pushforwardComp D.ι g).app (M.restrict D.ι)).symm

/-- The terms of the direct image of the Čech complex are acyclic. -/
theorem isAcyclicOn_directImageCechComplex [X.IsSeparated] [Y.IsSeparated] [M.IsQuasicoherent]
    (haff : ∀ i, IsAffineOpen (V i)) (n : ℤ) :
    (((directImageCechComplex g V M).extend ComplexShape.embeddingUpNat).X n).IsAcyclicOn ⊤ := by
  by_cases hn : ∃ k : ℕ, (k : ℤ) = n
  · obtain ⟨k, hk⟩ := hn
    refine IsAcyclicOn.of_iso
      ((directImageCechComplex g V M).extendXIso ComplexShape.embeddingUpNat hk).symm ?_
    have : ((∏ᶜ fun s : FinsetComplex.Simplex ι k ↦
        (pushforward g).obj ((cechSystem V M).obj s.1)) : X.Modules).IsAcyclicOn ⊤ :=
      isAcyclicOn_pi fun s ↦ isAcyclicOn_pushforward_extendOpen
        (isAffineOpen_finsetInf haff (Finset.card_pos.mp (by omega)))
    exact this.of_iso (PreservesProduct.iso (pushforward g)
      fun s : FinsetComplex.Simplex ι k ↦ (cechSystem V M).obj s.1).symm
  · exact isAcyclicOn_of_isZero ((directImageCechComplex g V M).isZero_extend_X
      ComplexShape.embeddingUpNat n (fun k hk ↦ hn ⟨k, hk⟩)) ⊤

variable {A : CommRingCat.{u}} (f : X ⟶ Spec A) (g V M)

/-- Global sections of a direct image are global sections, with the same scalars. -/
def pushforwardSectionsIso : pushforward g ⋙ sectionsFunctor f ≅ sectionsFunctor (g ≫ f) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pushforwardComp g f) moduleSpecΓFunctor

/-- Global sections of the direct image of the Čech complex form the Čech complex. -/
def sectionsDirectImageIso :
    ((sectionsFunctor f).mapHomologicalComplex _).obj
        ((directImageCechComplex g V M).extend ComplexShape.embeddingUpNat) ≅
      cechModuleComplex (g ≫ f) V M :=
  HomologicalComplex.mapExtendIso (sectionsFunctor f) (directImageCechComplex g V M)
      ComplexShape.embeddingUpNat ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      ((HomologicalComplex.Hom.isoOfComponents
          (C₂ := ((sectionsFunctor (g ≫ f)).mapHomologicalComplex _).obj (cechComplex V M))
          (fun n ↦ (pushforwardSectionsIso g f).app ((cechComplex V M).X n))
          (fun i j _ ↦ ((pushforwardSectionsIso g f).hom.naturality
            ((cechComplex V M).d i j)).symm)) ≪≫
        FinsetComplex.mapIso (cechSystem V M) (sectionsFunctor (g ≫ f)))

/-- The direct image of the Čech complex as a bounded below complex. -/
def directImageComplexPlus : CochainComplex.Plus X.Modules :=
  ⟨(directImageCechComplex g V M).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

/-- The direct image of the Čech resolution as a map of bounded below complexes. -/
def directImageResolutionPlus :
    singleComplexPlus ((pushforward g).obj M) ⟶ directImageComplexPlus g V M :=
  ObjectProperty.homMk ((HomologicalComplex.extendSingleIso _ _ _ _ (by simp)).inv ≫
    (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map (directImageResolutionHom g V M))

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

/-- The direct image of the Čech complex computes derived global sections. -/
theorem isIso_unit_directImageComplexPlus [X.IsSeparated] [Y.IsSeparated] [M.IsQuasicoherent]
    (haff : ∀ i, IsAffineOpen (V i)) :
    IsIso ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient X.Modules).obj (directImageComplexPlus g V M))) :=
  (isAcyclicClass_isAcyclicOn_top f).isIso_rightDerivedFunctorPlusUnit_app
    (directImageComplexPlus g V M) fun n ↦ isAcyclicOn_directImageCechComplex haff n

variable {V M} in
/-- The direct image of the Čech resolution is invertible in the derived category. -/
theorem isIso_Qh_directImageResolutionPlus [X.IsSeparated] [Y.IsSeparated] [M.IsQuasicoherent]
    (hV : ⨆ i, V i = ⊤) (haff : ∀ i, IsAffineOpen (V i)) (h : IsCechExactLocally g V M) :
    IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient X.Modules).map
      (directImageResolutionPlus g V M))) := by
  have := quasiIso_directImageResolutionHom hV haff h
  have : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor X.Modules).map
      (directImageResolutionHom g V M)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 this
  refine Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso X.Modules) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 ?_)
  change QuasiIso ((HomologicalComplex.extendSingleIso _ _ _ _ _).inv ≫
    (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map (directImageResolutionHom g V M))
  infer_instance

variable {V M} in
/-- `RΓ(X, g_* M)` is the Čech complex of `M`. -/
def derivedSectionsObjDirectImageIso [X.IsSeparated] [Y.IsSeparated] [M.IsQuasicoherent]
    (hV : ⨆ i, V i = ⊤) (haff : ∀ i, IsAffineOpen (V i)) (h : IsCechExactLocally g V M) :
    DerivedCategory.Q.obj (cechModuleComplex (g ≫ f) V M) ≅
      derivedSectionsObj f ((pushforward g).obj M) :=
  have := isIso_unit_directImageComplexPlus g V M f haff
  have := isIso_Qh_directImageResolutionPlus g hV haff h
  DerivedCategory.Q.mapIso (sectionsDirectImageIso g V M f).symm ≪≫
    ((DerivedCategory.quotientCompQhIso _).app _).symm ≪≫
    DerivedCategory.Plus.ι.mapIso
      (asIso ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient X.Modules).obj (directImageComplexPlus g V M))) ≪≫
        (derivedSections f).mapIso (asIso (DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient X.Modules).map
            (directImageResolutionPlus g V M)))).symm)

end AlgebraicGeometry.Scheme.Modules
