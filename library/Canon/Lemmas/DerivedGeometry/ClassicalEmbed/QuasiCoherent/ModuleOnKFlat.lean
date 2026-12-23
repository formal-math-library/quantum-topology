import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineModule
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# K-flat complexes of modules on an affine open give K-flat complexes of sheaves

On a separated scheme, for affine opens `W` and `V` the sections over `V` of the module of a
module `P` over the functions on `W` are the base change of `P` to `W ⊓ V`, seen over the
functions on `V`. So the complex of modules of a K-flat complex over the functions on `W` is a
K-flat complex of quasi-coherent sheaves, and this preserves quasi-isomorphisms of such complexes.

## Main results

* `AlgebraicGeometry.IsAffineOpen.moduleOnSectionsIso`: the sections of these modules;
* `AlgebraicGeometry.IsAffineOpen.isKFlatQuasicoherent_moduleOn`: K-flatness;
* `AlgebraicGeometry.IsAffineOpen.quasiIso_moduleOn_sections`: quasi-isomorphisms.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

/-- The sections functor over an open, with values in modules over the functions. -/
abbrev Scheme.Modules.openModuleSections {Y : Scheme.{u}} (U : Y.Opens) :
    Y.Modules ⥤ ModuleCat.{u} Γ(Y, U) :=
  toPresheafOfModules Y ⋙ PresheafOfModules.evaluation _ (op U)

instance Scheme.Modules.additive_moduleSections {Y : Scheme.{u}} (U : Y.Opens) :
    (openModuleSections U).Additive where
  map_add := rfl

variable {R : CommRingCat.{u}} (U : (Spec R).Opens)

/-- The map from the ring to the functions on an open of its spectrum. -/
abbrev specToOpen : R ⟶ Γ(Spec R, U) :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map U.leTop.op

/-- The sections over an open of the modules of modules, as semilinear maps from them. -/
def tildeToOpenNatTrans :
    𝟭 (ModuleCat.{u} R) ⟶
      (tilde.functor R ⋙ openModuleSections U) ⋙ ModuleCat.restrictScalars (specToOpen U).hom where
  app P := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (specToOpen U).hom).obj
      ((openModuleSections U).obj (tilde P)))
    { toFun := fun p ↦ tilde.toOpen P U p
      map_add' := fun p q ↦ map_add _ p q
      map_smul' := fun r p ↦ (tilde.toOpen P U).hom.map_smul r p }
  naturality P Q g := by
    ext p
    exact (congr($(tilde.toOpen_map_app g U) p)).symm

/-- The comparison from the base change to the sections over an open. -/
def tildeSectionsComparison :
    ModuleCat.extendScalars (specToOpen U).hom ⟶ tilde.functor R ⋙ openModuleSections U :=
  Functor.whiskerRight (tildeToOpenNatTrans U) (ModuleCat.extendScalars (specToOpen U).hom) ≫
    Functor.whiskerLeft (tilde.functor R ⋙ openModuleSections U)
      (ModuleCat.extendRestrictScalarsAdj (specToOpen U).hom).counit

/-- The sections over an affine open of `P^~` are the base change of `P`. -/
lemma isBaseChangeMap_toOpen (hU : IsAffineOpen U) (P : ModuleCat.{u} R) :
    (specToOpen U).hom.IsBaseChangeMap (M := P) (N := Γ(tilde P, U))
      (tilde.toOpen P U).hom.toAddMonoidHom := by
  refine (isBaseChangeMap_res (tilde P) (isAffineOpen_top (Spec R)) hU le_top).of_addEquiv
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv (RingEquiv.refl _) (fun r ↦ ?_)
    (tilde.isoTop P).toLinearEquiv.symm.toAddEquiv (AddEquiv.refl _) (fun r x ↦ ?_)
    (fun _ _ ↦ rfl) fun x ↦ ?_
  · change (Spec R).presheaf.map U.leTop.op
      ((Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom r)) = _
    rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso R).hom, Iso.hom_inv_id]
    rfl
  · refine Eq.trans (congrArg (tilde.isoTop P).toLinearEquiv.symm ?_)
      ((tilde.isoTop P).toLinearEquiv.symm.map_smul ((Scheme.ΓSpecIso R).hom r) x)
    rw [smul_Spec_def, ← CommRingCat.comp_apply (Scheme.ΓSpecIso R).hom, Iso.hom_inv_id]
    exact (congrArg (· • _) (ConcreteCategory.congr_hom ((Spec R).presheaf.map_id (op ⊤)) r)).symm
  · obtain ⟨p, rfl⟩ := (tilde.isoTop P).toLinearEquiv.surjective x
    refine (congrArg (tilde.toOpen P U)
      ((tilde.isoTop P).toLinearEquiv.symm_apply_apply p)).trans ?_
    exact (congr($(tilde.toOpen_res P ⊤ U (homOfLE le_top)) p)).symm

instance isIso_tildeSectionsComparison [hU : Fact (IsAffineOpen U)] :
    IsIso (tildeSectionsComparison U) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun P ↦ (ConcreteCategory.isIso_iff_bijective _).2 ?_
  refine (ModuleCat.isBaseChangeMap_tmul (specToOpen U).hom P).bijective_of_comp
    (isBaseChangeMap_toOpen U hU.out P) ((tildeSectionsComparison U).app P).hom fun p ↦ ?_
  exact congr($(((ModuleCat.extendRestrictScalarsAdj (specToOpen U).hom).homEquiv P
    _).apply_symm_apply ((tildeToOpenNatTrans U).app P)) p)

namespace IsAffineOpen

variable {X : Scheme.{u}} {W V : X.Opens} (hW : IsAffineOpen W)

/-- The functions on `W` to those on the part of its chart over `V`. -/
abbrev chartRing (V : X.Opens) : Γ(X, W) ⟶ Γ(Spec Γ(X, W), hW.fromSpec ⁻¹ᵁ V) :=
  specToOpen (hW.fromSpec ⁻¹ᵁ V)

/-- The part of the chart of an affine open over another one is affine, on a separated scheme. -/
lemma isAffineOpen_fromSpec_preimage [X.IsSeparated] (hV : IsAffineOpen V) :
    IsAffineOpen (hW.fromSpec ⁻¹ᵁ V) := by
  rw [← hW.fromSpec.isAffineOpen_iff_of_isOpenImmersion,
    hW.fromSpec.image_preimage_eq_opensRange_inf, hW.opensRange_fromSpec]
  exact hW.inf hV

/-- The sections over `V` of the module of `P` are those of `P^~` over the part of the chart,
with scalars restricted. -/
def moduleOnCompSectionsIso (V : X.Opens) :
    hW.moduleOn ⋙ openModuleSections V ≅
      (tilde.functor Γ(X, W) ⋙ openModuleSections (hW.fromSpec ⁻¹ᵁ V)) ⋙
        ModuleCat.restrictScalars (hW.fromSpec.app V).hom :=
  NatIso.ofComponents (fun P ↦
    LinearEquiv.toModuleIso
      (X₁ := (openModuleSections V).obj (hW.moduleOn.obj P))
      (X₂ := (ModuleCat.restrictScalars (hW.fromSpec.app V).hom).obj
        ((openModuleSections (hW.fromSpec ⁻¹ᵁ V)).obj (tilde P)))
      { AddEquiv.refl _ with map_smul' := fun _ _ ↦ rfl }) fun _ ↦ rfl

/-- The sections over an affine open `V` of the module of a module over the functions on `W`. -/
def moduleOnSectionsIso [X.IsSeparated] (hV : IsAffineOpen V) :
    ModuleCat.extendScalars (hW.chartRing V).hom ⋙
        ModuleCat.restrictScalars (hW.fromSpec.app V).hom ≅
      hW.moduleOn ⋙ openModuleSections V :=
  have : Fact (IsAffineOpen (hW.fromSpec ⁻¹ᵁ V)) := ⟨hW.isAffineOpen_fromSpec_preimage hV⟩
  Functor.isoWhiskerRight (asIso (tildeSectionsComparison (hW.fromSpec ⁻¹ᵁ V))) _ ≪≫
    (hW.moduleOnCompSectionsIso V).symm

/-- The functor to modules on the scheme is additive. -/
instance : hW.moduleOn.Additive := by
  rw [moduleOn, Functor.byValue_eq]
  infer_instance

/-- The complex of modules of a K-flat complex is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_moduleOn [X.IsSeparated]
    {K : CochainComplex (ModuleCat.{u} Γ(X, W)) ℤ} (hK : K.IsKFlat) :
    Scheme.isKFlatQuasicoherent X ((hW.moduleOn.mapHomologicalComplex _).obj K) := by
  refine ⟨fun n ↦ hW.isQuasicoherent_moduleOn (K.X n), fun V hV ↦ ?_⟩
  refine ((hK.extendScalars (hW.chartRing V).hom).restrictScalars
    (φ := (hW.fromSpec.app V).hom) ?_).of_iso
      ((NatIso.mapHomologicalComplex (hW.moduleOnSectionsIso hV) _).app K)
  rw [Scheme.Hom.app_eq_appLE]
  exact hW.fromSpec.flat_appLE hV (hW.isAffineOpen_fromSpec_preimage hV) le_rfl

/-- Isomorphic functors take the same maps of complexes to quasi-isomorphisms. -/
private theorem quasiIso_mapHomologicalComplex_of_iso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [CategoryWithHomology D] {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (e : F ≅ G) {K L : CochainComplex C ℤ}
    {f : K ⟶ L} (h : QuasiIso ((F.mapHomologicalComplex _).map f)) :
    QuasiIso ((G.mapHomologicalComplex _).map f) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk ((NatIso.mapHomologicalComplex e _).app K)
    ((NatIso.mapHomologicalComplex e _).app L)
    ((NatIso.mapHomologicalComplex e _).hom.naturality f).symm)).1 h

/-- The modules of a quasi-isomorphism of K-flat complexes form a quasi-isomorphism on sections
over every affine open. -/
theorem quasiIso_moduleOn_sections [X.IsSeparated]
    {K L : CochainComplex (ModuleCat.{u} Γ(X, W)) ℤ} (hK : K.IsKFlat) (hL : L.IsKFlat)
    (f : K ⟶ L) [QuasiIso f] (hV : IsAffineOpen V) :
    QuasiIso (((hW.moduleOn ⋙ openModuleSections V).mapHomologicalComplex _).map f) := by
  have := hK.quasiIso_extendScalars (hW.chartRing V).hom hL f
  let F := ModuleCat.restrictScalars.{u} (hW.fromSpec.app V).hom
  let E := ModuleCat.extendScalars.{u, u, u} (hW.chartRing V).hom
  exact quasiIso_mapHomologicalComplex_of_iso (hW.moduleOnSectionsIso hV) (F := E ⋙ F)
    (inferInstanceAs (QuasiIso ((F.mapHomologicalComplex _).map
      ((E.mapHomologicalComplex _).map f))))

end IsAffineOpen

end AlgebraicGeometry
