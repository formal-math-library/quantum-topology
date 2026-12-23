import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.CharacterBundle
import Canon.Lemmas.ClassicalLanglands.Mukai.LineComplex
import Canon.Lemmas.StatementNotions.AmpleGenerator.AmplePullback

/-!
# Sections of line bundles as maps of K-flat complexes

A global section of a line bundle is a map from the structure sheaf, so a map of K-flat complexes.
Its inverse image along a morphism is an isomorphism exactly when the morphism lands where the
section has no zero; to an affine scheme it is one when it is so on global sections.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.multiples`: the map of a section;
* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_multiples_iff`;
* `AlgebraicGeometry.Scheme.lineComplexMap`: maps of line bundles, as maps of complexes;
* `AlgebraicGeometry.Scheme.exists_eq_lineComplexMap_multiples`: those out of the structure sheaf;
* `AlgebraicGeometry.Scheme.isIso_pullback_map_of_quasiIso_sections`.
-/

universe u

open CategoryTheory AlgebraicGeometry HomologicalComplex ComplexShape StatementNotions

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {M : X.Modules}

/-- The multiples of a global section, as a map from the structure sheaf. -/
def multiples (s : Γ(M, ⊤)) : structureModule X ⟶ M :=
  homOfSections (M := structureModule X)
    (fun U => AddMonoidHom.mk' (fun r : Γ(X, U) => r • M.res le_top s) fun (r t : Γ(X, U)) =>
      add_smul r t _)
    (fun {W V} h r => by
      change (X.presheaf.map (homOfLE h).op r : Γ(X, V)) • M.res le_top s =
        M.res h ((show Γ(X, W) from r) • M.res le_top s)
      rw [res_smul, res_res])
    (fun W r t => mul_smul r (show Γ(X, W) from t) _)

theorem multiples_app (s : Γ(M, ⊤)) {U : X.Opens} (r : Γ(X, U)) :
    (multiples s).app U r = r • M.res le_top s :=
  rfl

/-- The multiples of a section take one to it. -/
theorem multiples_app_one (s : Γ(M, ⊤)) : (multiples s).app ⊤ (1 : Γ(X, ⊤)) = s :=
  (one_smul Γ(X, ⊤) (M.res le_top s)).trans (res_self s)

/-- A map from the structure sheaf gives the multiples of its value at one. -/
theorem eq_multiples (φ : structureModule X ⟶ M) : φ = multiples (φ.app ⊤ (1 : Γ(X, ⊤))) := by
  refine hom_ext _ _ fun U => ?_
  ext (r : Γ(X, U))
  have h₁ : M.res le_top (φ.app ⊤ (1 : Γ(X, ⊤))) = φ.app U (1 : Γ(X, U)) :=
    (res_app φ (le_top : U ≤ ⊤) (1 : Γ(X, ⊤))).trans
      (congrArg (φ.app U) (map_one (X.presheaf.map (homOfLE le_top).op).hom))
  refine Eq.trans ?_ (congrArg (r • ·) h₁).symm
  exact (congrArg (φ.app U) (mul_one r)).symm.trans (φ.app_smul r (1 : Γ(X, U)))

/-- A section of a line bundle without zeros generates it. -/
theorem isGenerator_of_nonvanishingLocus_eq_top (hM : M.IsInvertible) {s : Γ(M, ⊤)}
    (h : nonvanishingLocus M s = ⊤) : IsGenerator M s :=
  isGenerator_of_forall_mem fun x _ => by
    obtain ⟨U, hx, e, he⟩ := hM.exists_isGenerator x
    obtain ⟨f, hf⟩ := (he U le_rfl).2 (M.res le_top s)
    rw [res_self] at hf
    exact ⟨U, le_top, hx, hf ▸ he.smul (X.toRingedSpace.isUnit_of_isUnit_germ U f fun y hy =>
      (X.mem_basicOpen f y hy).1 ((mem_nonvanishingLocus_iff he hf.symm hy).1 (h ▸ trivial)))⟩

/-- The multiples of a section of a line bundle are all of it exactly when it has no zero. -/
theorem isIso_multiples_iff (hM : M.IsInvertible) (s : Γ(M, ⊤)) :
    IsIso (multiples s) ↔ nonvanishingLocus M s = ⊤ := by
  rw [Hom.isIso_iff_isIso_app]
  refine ⟨fun h => top_le_iff.1 (le_sSup fun W _ t => ?_), fun h U =>
    (ConcreteCategory.isIso_iff_bijective _).2 ?_⟩
  · obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective ((multiples s).app W)).1 (h W)).2 t
    exact ⟨a, ha.symm⟩
  · exact isGenerator_of_nonvanishingLocus_eq_top hM h U le_top

/-- The inverse image of the multiples of a section are the multiples of its inverse image. -/
theorem pullbackUnitIso_inv_comp_map_multiples (f : Y ⟶ X) (s : Γ(M, ⊤)) :
    (pullbackUnitIso f).inv ≫ (pullback f).map (multiples s) =
      multiples (pullbackSectionHom f M (V := ⊤) le_rfl s) := by
  refine (eq_multiples _).trans (congrArg multiples ?_)
  have h₁ : (pullbackUnitIso f).inv.app ⊤ (1 : Γ(Y, ⊤)) =
      pullbackSectionHom f (structureModule X) (V := ⊤) le_rfl (1 : Γ(X, ⊤)) := by
    have h := (pullbackUnitIso_app_pullbackSection f (U := ⊤) (V := ⊤) le_rfl
      (1 : Γ(X, ⊤))).trans (map_one (f.appLE ⊤ ⊤ le_rfl).hom)
    refine (congrArg ((pullbackUnitIso f).inv.app ⊤) h).symm.trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun t => Hom.app t ⊤)
      (pullbackUnitIso f).hom_inv_id) _
  exact (congrArg (((pullback f).map (multiples s)).app ⊤) h₁).trans
    ((pullbackSection_naturality _ _ _).trans
      (congrArg (pullbackSectionHom f M _) (multiples_app_one s)))

/-- **The inverse image of a section is an isomorphism where it has no zero.** -/
theorem isIso_pullback_map_multiples_iff (f : Y ⟶ X) (hM : M.IsInvertible) (s : Γ(M, ⊤)) :
    IsIso ((pullback f).map (multiples s)) ↔ f ⁻¹ᵁ nonvanishingLocus M s = ⊤ := by
  rw [← nonvanishingLocus_pullback f hM, ← isIso_multiples_iff (hM.pullback f),
    ← pullbackUnitIso_inv_comp_map_multiples, isIso_comp_left_iff]

/-- If a section generates a module freely, so does its inverse image. -/
theorem bijective_smul_pullbackSection (f : Y ⟶ X) (s : Γ(M, ⊤)) [IsIso (multiples s)] :
    Function.Bijective fun a : Γ(Y, ⊤) => a • pullbackSectionHom f M (V := ⊤) le_rfl s := by
  have : IsIso (multiples (pullbackSectionHom f M (V := ⊤) le_rfl s)) := by
    rw [← pullbackUnitIso_inv_comp_map_multiples]
    infer_instance
  have h := (ConcreteCategory.isIso_iff_bijective ((multiples
    (pullbackSectionHom f M (V := ⊤) le_rfl s)).app ⊤)).1 inferInstance
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp h
  exact (multiples_app _ a).trans (congrArg (a • ·) (res_self _))

end Modules

open Modules

variable {X Y : Scheme.{u}} {M N : X.Modules}

/-- A map of quasi-coherent modules on an affine scheme that is bijective on global sections is an
isomorphism. -/
theorem Modules.isIso_of_isIso_sections [X.IsSeparated] (hX : IsAffineOpen (⊤ : X.Opens))
    [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N)
    [IsIso ((openModuleSections ⊤).map g)] : IsIso g := by
  refine isIso_of_bijective_app_affine _ IsAffineOpen (fun x U hx => ?_) fun V hV => ?_
  · obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨V, hV, hxV, hVU⟩
  · exact bijective_app_of_le g hX hV le_top ((ConcreteCategory.isIso_iff_bijective
      ((openModuleSections ⊤).map g)).1 inferInstance)

/-- A map of line bundles, as a map of complexes. -/
def lineComplexMap {hM : M.IsInvertible} {hN : N.IsInvertible} (g : M ⟶ N) :
    lineComplex M hM ⟶ lineComplex N hN :=
  ObjectProperty.homMk ((single X.Modules (up ℤ) 0).map g)

/-- A map of line bundles as complexes is that of a section if its source is trivial. -/
theorem exists_eq_lineComplexMap_multiples {hN : N.IsInvertible}
    {hO : (structureModule X).IsInvertible} (φ : lineComplex _ hO ⟶ lineComplex N hN) :
    ∃ s : Γ(N, ⊤), φ = lineComplexMap (multiples s) := by
  let g := (single X.Modules (up ℤ) 0).preimage φ.hom
  refine ⟨g.app ⊤ (1 : Γ(X, ⊤)), ObjectProperty.hom_ext _ ?_⟩
  exact ((single X.Modules (up ℤ) 0).map_preimage φ.hom).symm.trans (congrArg _ (eq_multiples g))

variable (f : Y ⟶ X) {hM : M.IsInvertible} {hN : N.IsInvertible}

/-- The inverse image of a map of line bundles is an isomorphism of complexes when it is one of
bundles. -/
theorem isIso_kFlatPullback_map_lineComplexMap_iff (g : M ⟶ N) :
    IsIso ((kFlatPullback f).map (lineComplexMap (hM := hM) (hN := hN) g)) ↔
      IsIso ((Modules.pullback f).map g) := by
  rw [← isIso_iff_of_reflects_iso _ (isKFlatQuasicoherent Y).ι,
    ← isIso_iff_of_reflects_iso _ (single Y.Modules (up ℤ) 0)]
  exact NatIso.isIso_map_iff (singleMapHomologicalComplex (Modules.pullback f) (up ℤ) 0) g

/-- A map of line bundles is an isomorphism at an affine point where it is a quasi-isomorphism on
global sections. -/
theorem isIso_pullback_map_of_quasiIso_sections [Y.IsSeparated] (hY : IsAffineOpen (⊤ : Y.Opens))
    (g : M ⟶ N) [QuasiIso (((openModuleSections ⊤).mapHomologicalComplex (up ℤ)).map
      ((kFlatPullback f).map (lineComplexMap (hM := hM) (hN := hN) g)).hom)] :
    IsIso ((Modules.pullback f).map g) := by
  let S := openModuleSections (⊤ : Y.Opens)
  let H := homologyFunctor (ModuleCat.{u} Γ(Y, ⊤)) (up ℤ) 0
  let α : single X.Modules (up ℤ) 0 ⋙ (Modules.pullback f).mapHomologicalComplex (up ℤ) ⋙
      S.mapHomologicalComplex (up ℤ) ⋙ H ≅ Modules.pullback f ⋙ S :=
    Functor.isoWhiskerRight (singleMapHomologicalComplex (Modules.pullback f) (up ℤ) 0)
        (S.mapHomologicalComplex (up ℤ) ⋙ H) ≪≫
      Functor.isoWhiskerLeft (Modules.pullback f)
        (Functor.isoWhiskerRight (singleMapHomologicalComplex S (up ℤ) 0) H ≪≫
          Functor.isoWhiskerLeft S (homologyFunctorSingleIso _ _ _))
  have := (hM.pullback f).isQuasicoherent
  have := (hN.pullback f).isQuasicoherent
  have : IsIso (S.map ((Modules.pullback f).map g)) := (NatIso.isIso_map_iff α g).1
    (inferInstanceAs (IsIso (homologyMap ((S.mapHomologicalComplex (up ℤ)).map
      ((kFlatPullback f).map (lineComplexMap (hM := hM) (hN := hN) g)).hom) 0)))
  exact isIso_of_isIso_sections hY _

end AlgebraicGeometry.Scheme
