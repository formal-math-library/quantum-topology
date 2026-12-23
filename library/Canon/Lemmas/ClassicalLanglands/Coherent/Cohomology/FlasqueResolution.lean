import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.DimensionVanishing
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CohomologyFinite
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.FlasqueModules

/-!
# Global sections of a flasque resolution

The global sections of a flasque resolution of a module `M` on a scheme over `Spec A` compute the
cohomology of `M`. So for coherent `M` on a proper scheme they have finitely generated cohomology,
and none above the dimension.

## Main results

* `AlgebraicGeometry.Scheme.Modules.finite_homology_of_flasque_resolution`.
* `AlgebraicGeometry.Scheme.Modules.isZero_homology_of_openCohomology_eq_zero`.
* `AlgebraicGeometry.Scheme.Modules.isZero_homology_of_flasque_resolution`.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {M : X.Modules}
  {K : CochainComplex X.Modules ℕ} (ι : (CochainComplex.single₀ X.Modules).obj M ⟶ K) [QuasiIso ι]
  (hK : ∀ q, (K.X q).IsFlasque) [IsProper f] [IsNoetherianRing A]

include ι hK in
/-- **The global sections of a flasque resolution of a coherent module on a proper scheme have
finitely generated cohomology.** -/
theorem finite_homology_of_flasque_resolution (hM : coherent M) (q : ℕ) :
    Module.Finite A ((((sectionsFunctor f).mapHomologicalComplex _).obj K).homology q) := by
  let := HasDerivedCategory.standard X.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let K' : CochainComplex.Plus X.Modules :=
    ⟨K.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩
  let ι' : singleComplexPlus M ⟶ K' := ObjectProperty.homMk
    ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
      (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map ι)
  have : QuasiIso ι'.hom := by
    change QuasiIso ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
      (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map ι)
    have : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor X.Modules).map ι) :=
      (HomologicalComplex.quasiIso_extendMap_iff ι ComplexShape.embeddingUpNat).2 inferInstance
    infer_instance
  have hflasque : ∀ n, (K'.obj.X n).IsFlasque := fun n => by
    by_cases hn : ∃ k : ℕ, (k : ℤ) = n
    · obtain ⟨k, hk⟩ := hn
      exact (isAcyclicClass_isFlasque f).of_iso
        (K.extendXIso ComplexShape.embeddingUpNat hk).symm (hK k)
    · exact (isAcyclicClass_isFlasque f).of_isZero
        (K.isZero_extend_X ComplexShape.embeddingUpNat n (fun k hk ↦ hn ⟨k, hk⟩))
  have := (isAcyclicClass_isFlasque f).isIso_rightDerivedFunctorPlusUnit_app K' hflasque
  have : IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient X.Modules).map ι')) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso X.Modules) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 ‹_›)
  let e : DerivedCategory.Q.obj (((sectionsFunctor f).mapHomologicalComplex _).obj K'.obj) ≅
      derivedSectionsObj f M :=
    ((DerivedCategory.quotientCompQhIso _).app _).symm ≪≫
      DerivedCategory.Plus.ι.mapIso
        (asIso ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app
            ((HomotopyCategory.Plus.quotient X.Modules).obj K')) ≪≫
          (derivedSections f).mapIso (asIso (DerivedCategory.Plus.Qh.map
            ((HomotopyCategory.Plus.quotient X.Modules).map ι'))).symm)
  have := finite_cohomology_of_coherent f hM (q : ℤ)
  exact Module.Finite.equiv ((HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f q = (q : ℤ))).symm ≪≫
    (HomologicalComplex.homologyMapIso
      (HomologicalComplex.mapExtendIso (sectionsFunctor f) K ComplexShape.embeddingUpNat) _).symm ≪≫
    cohomologyIsoOfIso f e q).symm.toLinearEquiv

omit [IsProper f] [IsNoetherianRing A] in
include ι hK in
/-- The global sections of a flasque resolution have no cohomology in the positive degrees in which
the module has none. -/
theorem isZero_homology_of_openCohomology_eq_zero {n : ℕ}
    (h : ∀ α : openCohomology (⊤ : X.Opens) M (n + 1), α = 0) :
    IsZero ((((sectionsFunctor f).mapHomologicalComplex _).obj K).homology (n + 1)) := by
  have hexact : ∀ j, (K.sc' j (j + 1) (j + 1 + 1)).Exact := fun j => by
    rw [← K.exactAt_iff' j (j + 1) (j + 1 + 1) (by simp) (by simp),
      ← exactAt_iff_of_quasiIsoAt ι (j + 1)]
    exact HomologicalComplex.exactAt_single_obj _ 0 M (j + 1) (by omega)
  let e : kernel (K.d 0 (0 + 1)) ≅ M :=
    (kernelIsKernel (K.d 0 1)).conePointUniqueUpToIso (K.cyclesIsKernel 0 1 (by simp)) ≪≫
      CochainComplex.isoHomologyπ₀ K ≪≫ (isoOfQuasiIsoAt ι 0).symm ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 M
  have h' := (forall_openCohomology_cycles_eq_zero_iff hexact
    (fun j => (hK j).isAcyclicOn ⊤) n 0).1 fun α => by
      rw [← Abelian.Ext.comp_mk₀_id α, ← e.hom_inv_id, ← Abelian.Ext.mk₀_comp_mk₀,
        ← Abelian.Ext.comp_assoc_of_second_deg_zero, h (α.comp _ _), Abelian.Ext.zero_comp]
  rw [show (0 : ℕ) + n = n from zero_add n] at h'
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  exact h'

include ι hK in
/-- **The global sections of a flasque resolution of a quasi-coherent module on a proper scheme
have no cohomology above the dimension.** -/
theorem isZero_homology_of_flasque_resolution [M.IsQuasicoherent] {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) {q : ℕ} (hq : d < q) :
    IsZero ((((sectionsFunctor f).mapHomologicalComplex _).obj K).homology q) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have : X.IsSeparated := isSeparated_of_spec f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  exact isZero_homology_of_openCohomology_eq_zero f ι hK fun α =>
    openCohomology_top_eq_zero_of_topologicalKrullDim_le _ hd (Nat.le_of_lt_succ hq) α

end AlgebraicGeometry.Scheme.Modules
