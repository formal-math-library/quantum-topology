import Canon.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.ComposableArrows.Basic

universe u

open CategoryTheory AlgebraicGeometry

namespace HT.Witnesses.AlgebraicGeometry.Sites.Fpqc

/-- `Opens.map f.base` is final: `⊤` receives a map from every open, and opens form a poset. -/
instance opensMap_final {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f.base).Final :=
  Functor.final_of_exists_of_isFiltered _ (fun _ => ⟨⊤, ⟨homOfLE le_top⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

/-- The pullback of the rank-one free module `O_Y` along `f : X ⟶ Y` is `O_X`. -/
noncomputable def pullbackFreePUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free PUnit.{u+1}) ≅
      SheafOfModules.free PUnit.{u+1} :=
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  SheafOfModules.pullbackObjFreeIso _ _

open Scheme.Modules in
/-- The cocycle condition at two identity arrows, for `θ_𝟙` the canonical isomorphism. -/
theorem pullbackId_cocycle {Y : Scheme.{u}} (F : Y.Modules) (h : 𝟙 Y = 𝟙 Y ≫ 𝟙 Y) :
    (pullbackId Y).hom.app F = (pullbackCongr h).hom.app F ≫
      (pullbackComp (𝟙 Y) (𝟙 Y)).inv.app F ≫ (pullback (𝟙 Y)).map ((pullbackId Y).hom.app F) ≫
        (pullbackId Y).hom.app F := by
  have hl := NatTrans.congr_app (pseudofunctor_left_unitality (𝟙 Y)) F
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at hl
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [reassoc_of% hl]
  simp

open Scheme.Modules in
/-- The cocycle condition at `(𝟙, φ)`, for `θ_𝟙` the canonical isomorphism. -/
theorem cocycle_id_left {A B : Scheme.{u}} (φ : A ⟶ B) {FA : A.Modules} {FB : B.Modules}
    (e : (pullback φ).obj FB ≅ FA) (h : φ = 𝟙 A ≫ φ) :
    e.hom = (pullbackCongr h).hom.app FB ≫ (pullbackComp (𝟙 A) φ).inv.app FB ≫
      (pullback (𝟙 A)).map e.hom ≫ (pullbackId A).hom.app FA := by
  have hr := NatTrans.congr_app (pseudofunctor_right_unitality φ) FB
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at hr
  have hn := (pullbackId A).hom.naturality e.hom
  simp only [Functor.id_map] at hn
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [hn, reassoc_of% hr]
  simp

open Scheme.Modules in
/-- The cocycle condition at `(φ, 𝟙)`, for `θ_𝟙` the canonical isomorphism. -/
theorem cocycle_id_right {A B : Scheme.{u}} (φ : A ⟶ B) {FA : A.Modules} {FB : B.Modules}
    (e : (pullback φ).obj FB ≅ FA) (h : φ = φ ≫ 𝟙 B) :
    e.hom = (pullbackCongr h).hom.app FB ≫ (pullbackComp φ (𝟙 B)).inv.app FB ≫
      (pullback φ).map ((pullbackId B).hom.app FB) ≫ e.hom := by
  have hl := NatTrans.congr_app (pseudofunctor_left_unitality φ) FB
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at hl
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [reassoc_of% hl]
  simp

open Scheme.Modules in
/-- A cartesian module on the one-arrow diagram `φ : A ⟶ B`: modules `F_A`, `F_B` and an
isomorphism `φ^* F_B ≅ F_A`; `θ` on identities is the canonical isomorphism. -/
noncomputable def arrowCartesianModule {A B : Scheme.{u}} (φ : A ⟶ B) (FA : A.Modules)
    (FB : B.Modules) [FA.IsQuasicoherent] [FB.IsQuasicoherent]
    (e : (pullback φ).obj FB ≅ FA) : Scheme.CartesianModule (ComposableArrows.mk₁ φ) where
  obj
    | ⟨0, _⟩ => FA
    | ⟨1, _⟩ => FB
  isQuasicoherent
    | ⟨0, _⟩ => ‹_›
    | ⟨1, _⟩ => ‹_›
  iso {i j} f := match i, j, f with
    | ⟨0, _⟩, ⟨0, _⟩, _ => (pullbackId A).app FA
    | ⟨0, _⟩, ⟨1, _⟩, _ => e
    | ⟨1, _⟩, ⟨1, _⟩, _ => (pullbackId B).app FB
    | ⟨1, _⟩, ⟨0, _⟩, f => absurd (leOfHom f) (by simp)
  iso_comp {i j k} f g := by
    match i, j, k, f, g with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact pullbackId_cocycle FA _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact pullbackId_cocycle FB _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => exact cocycle_id_left φ e _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact cocycle_id_right φ e _
    | ⟨1, _⟩, ⟨0, _⟩, _, f, _ => exact absurd (leOfHom f) (by simp)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, g => exact absurd (leOfHom g) (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, g => exact absurd (leOfHom g) (by simp)

/-- The structure sheaf as a cartesian module on the diagram `Spec ℚ ⟶ Spec ℤ`: on each scheme
the free module of rank one `O`, and `θ` for the arrow the canonical isomorphism
`(Spec ℚ ⟶ Spec ℤ)^* O_{Spec ℤ} ≅ O_{Spec ℚ}`.
Definition: Goerss, Definition 1.13, pp. 17–18. -/
noncomputable def ratIntSheaf :
    Scheme.CartesianModule
      (ComposableArrows.mk₁ (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))) :=
  arrowCartesianModule _ (SheafOfModules.free PUnit) (SheafOfModules.free PUnit)
    (pullbackFreePUnitIso _)

end HT.Witnesses.AlgebraicGeometry.Sites.Fpqc
