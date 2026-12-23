import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections
import Canon.Lemmas.ClassicalLanglands.FlasqueModules

/-!
# The Čech complex computes derived global sections

On a separated scheme over `Spec A`, the Čech complex of a quasi-coherent module for a finite
affine cover consists of modules without higher cohomology, so it computes `RΓ(X, -)`.
-/

universe w₁ w₂ u v v' u₁ u₂

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

/-- Being acyclic on an open is inherited by isomorphic modules. -/
lemma IsAcyclicOn.of_iso {M N : X.Modules} {W : X.Opens} (e : M ≅ N) (h : M.IsAcyclicOn W) :
    N.IsAcyclicOn W := by
  intro n α
  rw [← Abelian.Ext.comp_mk₀_id α, ← e.inv_hom_id, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc_of_second_deg_zero, h n (α.comp _ _), Abelian.Ext.zero_comp]

/-- Finite products of modules acyclic on an open are acyclic on it. -/
lemma isAcyclicOn_pi {J : Type} [Finite J] {P : J → X.Modules} {W : X.Opens}
    (h : ∀ j, (P j).IsAcyclicOn W) : (∏ᶜ P).IsAcyclicOn W := by
  intro n α
  classical
  have := Fintype.ofFinite J
  have hsum : 𝟙 (∏ᶜ P) = ∑ j, Pi.π P j ≫ Pi.lift (fun k ↦
      if hk : j = k then eqToHom (congrArg P hk) else 0) := by
    refine Pi.hom_ext _ _ fun k ↦ ?_
    rw [Preadditive.sum_comp, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · simp
  rw [← Abelian.Ext.comp_mk₀_id α, hsum]
  have hzero (j : J) (g : P j ⟶ ∏ᶜ P) :
      α.comp (Abelian.Ext.mk₀ (Pi.π P j ≫ g)) (add_zero (n + 1)) = 0 := by
    rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero, h j n (α.comp _ _),
      Abelian.Ext.zero_comp]
  refine Finset.induction_on (Finset.univ : Finset J) ?_ fun j s hj ih ↦ ?_
  · simp
  · rw [Finset.sum_insert hj, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, hzero, ih, add_zero]

/-- A zero module is acyclic on every open. -/
lemma isAcyclicOn_of_isZero {M : X.Modules} (hM : IsZero M) (W : X.Opens) : M.IsAcyclicOn W :=
  fun n α ↦ by
    rw [← Abelian.Ext.comp_mk₀_id α, hM.eq_of_src (𝟙 M) 0, Abelian.Ext.mk₀_zero,
      Abelian.Ext.comp_zero]

/-- Modules without higher cohomology on `X` form a class adapted to global sections. -/
theorem isAcyclicClass_isAcyclicOn_top :
    (sectionsFunctor f).IsAcyclicClass (fun M : X.Modules ↦ M.IsAcyclicOn ⊤) where
  of_isZero hM := isAcyclicOn_of_isZero hM ⊤
  of_injective M _ := isAcyclicOn_of_injective M ⊤
  of_iso e h := h.of_iso e
  biprod {M N} hM hN n α := by
    rw [← Abelian.Ext.comp_mk₀_id α, ← biprod.total, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add,
      ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
      hM n (α.comp _ _), hN n (α.comp _ _), Abelian.Ext.zero_comp, Abelian.Ext.zero_comp, add_zero]
  epi_map hS h := (ModuleCat.epi_iff_surjective _).2
    (app_surjective_of_openCohomology_eq_zero hS (h 0))
  of_shortExact hS h₁ h₂ := isAcyclicOn_of_shortExact hS h₁ h₂

variable {ι : Type} {U : ι → X.Opens}

/-- The intersections of nonempty subfamilies of an affine cover of a separated scheme are
affine. -/
lemma isAffineOpen_finsetInf [X.IsSeparated] (haff : ∀ i, IsAffineOpen (U i)) {s : Finset ι}
    (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using haff a
  | cons a s ha hs ih =>
    rw [Finset.inf_cons]
    exact (haff a).inf ih

variable [LinearOrder ι] [Fintype ι] {M : X.Modules}

/-- The terms of the Čech complex of a quasi-coherent module are acyclic. -/
theorem isAcyclicOn_cechCochainComplex [X.IsSeparated] [M.IsQuasicoherent]
    (haff : ∀ i, IsAffineOpen (U i)) (n : ℤ) :
    ((cechCochainComplex U M).X n).IsAcyclicOn ⊤ := by
  by_cases hn : ∃ k : ℕ, (k : ℤ) = n
  · obtain ⟨k, hk⟩ := hn
    refine IsAcyclicOn.of_iso ((cechComplex U M).extendXIso ComplexShape.embeddingUpNat hk).symm
      (isAcyclicOn_pi fun s : FinsetComplex.Simplex ι k ↦ ?_)
    have hs : s.1.Nonempty := Finset.card_pos.mp (by omega)
    exact isAcyclicOn_extendOpen (isAffineOpen_finsetInf haff hs) M
      (by simpa using isAffineOpen_finsetInf haff hs)
  · exact isAcyclicOn_of_isZero ((cechComplex U M).isZero_extend_X ComplexShape.embeddingUpNat n
      (fun k hk ↦ hn ⟨k, hk⟩)) ⊤

variable (U M)

/-- Global sections of the Čech complex of sheaves form the Čech complex of modules. -/
def sectionsCechIso : ((sectionsFunctor f).mapHomologicalComplex _).obj (cechCochainComplex U M) ≅
    cechModuleComplex f U M :=
  HomologicalComplex.mapExtendIso (sectionsFunctor f) (cechComplex U M)
      ComplexShape.embeddingUpNat ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      (FinsetComplex.mapIso (cechSystem U M) (sectionsFunctor f))

/-- The Čech complex of sheaves as a bounded below complex. -/
def cechComplexPlus : CochainComplex.Plus X.Modules :=
  ⟨cechCochainComplex U M, 0, inferInstance⟩

/-- A module in degree zero as a bounded below complex. -/
def singleComplexPlus : CochainComplex.Plus X.Modules :=
  ⟨(CochainComplex.singleFunctor X.Modules 0).obj M, 0, inferInstance⟩

/-- The Čech resolution as a map of bounded below complexes. -/
def cechResolutionPlus : singleComplexPlus M ⟶ cechComplexPlus U M :=
  ObjectProperty.homMk (cechResolution U M)

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

variable {U} in
/-- The Čech complex of an affine cover computes `RΓ(X, M)`. -/
theorem isIso_unit_cechComplexPlus [X.IsSeparated] [M.IsQuasicoherent]
    (haff : ∀ i, IsAffineOpen (U i)) :
    IsIso ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient X.Modules).obj (cechComplexPlus U M))) :=
  (isAcyclicClass_isAcyclicOn_top f).isIso_rightDerivedFunctorPlusUnit_app (cechComplexPlus U M)
    fun n ↦ isAcyclicOn_cechCochainComplex haff n

variable {U} in
/-- The Čech resolution is invertible in the derived category. -/
theorem isIso_Qh_cechResolutionPlus (hU : ⨆ i, U i = ⊤) :
    IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient X.Modules).map (cechResolutionPlus U M))) :=
  Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso X.Modules) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 (quasiIso_cechResolution M hU))

/-- The map from the Čech complex to `RΓ(X, M)` in the bounded below derived category. -/
def derivedSectionsCechHom :
    DerivedCategory.Plus.Qh.obj ((sectionsFunctor f).mapHomotopyCategoryPlus.obj
        ((HomotopyCategory.Plus.quotient X.Modules).obj (cechComplexPlus U M))) ⟶
      (derivedSections f).obj (DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.quotient X.Modules).obj (cechComplexPlus U M))) :=
  (sectionsFunctor f).rightDerivedFunctorPlusUnit.app _

variable {U} in
/-- `RΓ(X, M)` is the Čech complex of `A`-modules of an affine cover. -/
def derivedSectionsObjCechIso [X.IsSeparated] [M.IsQuasicoherent] (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) :
    DerivedCategory.Q.obj (cechModuleComplex f U M) ≅ derivedSectionsObj f M :=
  have := isIso_unit_cechComplexPlus f M haff
  have := isIso_Qh_cechResolutionPlus M hU
  DerivedCategory.Q.mapIso (sectionsCechIso f U M).symm ≪≫
    ((DerivedCategory.quotientCompQhIso _).app _).symm ≪≫
    DerivedCategory.Plus.ι.mapIso
      (asIso ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient X.Modules).obj (cechComplexPlus U M))) ≪≫
        (derivedSections f).mapIso (asIso (DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient X.Modules).map (cechResolutionPlus U M)))).symm)

end AlgebraicGeometry.Scheme.Modules
