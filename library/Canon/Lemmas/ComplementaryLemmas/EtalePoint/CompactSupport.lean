import Canon.AlgebraicGeometry.EtaleCohomology.TraceFormula
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Restriction
import Canon.Lemmas.ComplementaryLemmas.EtalePoint.LocalSite
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Cohomology with compact support of a point

For the spectrum of a separably closed field, the global sections of étale sheaves are an exact
functor, and the sheafification does not change the global sections of a presheaf. So the complex of
the cohomology with compact support of a sheaf is quasi-isomorphic to its global sections.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComplementaryLemmas.EtalePoint

variable {U Y : Scheme.{u}} {R : Type u} [Ring R]

/-- The extension by zero along an isomorphism, before the sheafification. -/
instance isIso_lanUnit_app (j : U ⟶ Y) [IsIso j]
    [∀ P : U.Etaleᵒᵖ ⥤ ModuleCat.{u} R, j.etaleCompose.op.HasLeftKanExtension P]
    (F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} R) : IsIso (j.etaleCompose.op.lanUnit.app F) := by
  have h : IsIso (j.etaleCompose.op.lanAdjunction (ModuleCat.{u} R)).unit := inferInstance
  rw [Functor.lanAdjunction_unit] at h
  infer_instance

section LocalSite

variable [Y.smallEtaleTopology.IsLocalSite]

instance : (sections Y R).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology (ModuleCat.{u} R)
    (isTerminal Y))

/-- The sheafification does not change the sections over the final object of a local site. -/
theorem isIso_toSheafify_app (P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} R) {V : Y.Etale} (hV : IsTerminal V) :
    IsIso ((toSheafify Y.smallEtaleTopology P).app (op V)) := by
  let J := Y.smallEtaleTopology
  let η := toSheafify J P
  have h1 : IsIso ((GrothendieckTopology.IsLocalSite.point.{u} J).presheafFiber.map η) :=
    (GrothendieckTopology.IsLocalSite.point.{u} J).W_isInvertedBy_presheafFiber _ (J.W_toSheafify P)
  have h2 := GrothendieckTopology.IsLocalSite.pointPresheafFiberIso_naturality.{u} J η
  have h3 : IsIso (η.app (op (⊤_ Y.Etale))) := by
    rw [← Iso.inv_comp_eq] at h2
    rw [← h2]
    infer_instance
  exact (NatTrans.isIso_app_iff_of_iso η (hV.uniqueUpToIso terminalIsTerminal).op).1 h3

end LocalSite

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The global sections of the extension by zero of a sheaf along an isomorphism. -/
theorem nonempty_sections_iso (e : Spec (.of Ω) ≅ U) (j : U ⟶ Y) [IsIso j]
    [∀ P : U.Etaleᵒᵖ ⥤ ModuleCat.{u} R, j.etaleCompose.op.HasLeftKanExtension P]
    (P : U.Etaleᵒᵖ ⥤ ModuleCat.{u} R) :
    Nonempty (P.obj (op (Scheme.Etale.mk (𝟙 U))) ≅ (sections Y R).obj
      ((j.etaleExtensionByZero _).obj ((presheafToSheaf _ _).obj P))) := by
  have := isLocalSite e
  have := isLocalSite (e ≪≫ asIso j)
  let F := ((presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} R)).obj P).obj
  let Q := j.etaleCompose.op.lan.obj F
  let a := asIso ((j.etaleCompose.op.lanUnit.app F).app (op (Scheme.Etale.mk (𝟙 U))))
  have h : IsTerminal (j.etaleCompose.obj (Scheme.Etale.mk (𝟙 U))) :=
    IsTerminal.isTerminalObj j.etaleCompose _ (isTerminal U)
  exact ⟨@asIso _ _ _ _ _ (isIso_toSheafify_app P (isTerminal U)) ≪≫ a ≪≫
    Q.mapIso (h.uniqueUpToIso (isTerminal Y)).symm.op ≪≫
    @asIso _ _ _ _ _ (isIso_toSheafify_app Q (isTerminal Y))⟩

/-- The cohomology with compact support of a point. -/
theorem exists_quasiIso_compactSupport (e : Spec (.of Ω) ≅ U) (j : U ⟶ Y) [IsIso j]
    (f : Y ⟶ Spec (.of k)) [IsCompletion j f]
    [∀ P : U.Etaleᵒᵖ ⥤ ModuleCat.{u} R, j.etaleCompose.op.HasLeftKanExtension P]
    (P : U.Etaleᵒᵖ ⥤ ModuleCat.{u} R)
    (I : InjectiveResolution ((j.etaleExtensionByZero _).obj ((presheafToSheaf _ _).obj P))) :
    ∃ h : (HomologicalComplex.single _ (.up ℤ) 0).obj (P.obj (op (Scheme.Etale.mk (𝟙 U)))) ⟶
      j.compactSupportSectionsComplex f I, QuasiIso h := by
  have := isLocalSite (e ≪≫ asIso j)
  obtain ⟨a⟩ := nonempty_sections_iso e j P
  let S := (sections Y R).mapHomologicalComplex (.up ℤ)
  let b : (HomologicalComplex.single _ (.up ℤ) 0).obj (P.obj (op (Scheme.Etale.mk (𝟙 U)))) ≅
      S.obj ((CochainComplex.singleFunctor _ 0).obj _) :=
    (HomologicalComplex.single _ (.up ℤ) 0).mapIso a ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (sections Y R) (.up ℤ) 0).app _).symm
  let c : S.obj ((CochainComplex.singleFunctor _ 0).obj _) ⟶ S.obj I.cochainComplex := S.map I.ι'
  exact ⟨b.hom ≫ c, quasiIso_comp b.hom c⟩

end ComplementaryLemmas.EtalePoint
