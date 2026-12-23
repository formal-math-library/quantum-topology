import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearResolution

/-!
# The semifree resolution over one algebra

The resolution of dg modules over varying algebras, read over one algebra, is a functor to the
semifree modules with a natural acyclic surjection to the identity.  In particular it respects
quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.DGModule.resolutionFunctor A`, with `resolutionCounit A`;
* `DerivedGeometry.DGModule.quasiIsomorphisms_resolutionFunctor_map`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A}

/-- A map over one algebra, as a map of pairs over the identity of the algebra. -/
def toOverHom (f : M ⟶ N) : (⟨A, M⟩ : DGModuleOver.{u} k) ⟶ ⟨A, N⟩ :=
  ⟨𝟙 A,
    { toLinearMap :=
        { toFun := fun x => f.toLinearMap x
          map_add' := f.toLinearMap.map_add
          map_smul' := f.toLinearMap.map_smul }
      map_mem := f.map_mem
      map_d := f.map_d }⟩

/-- A map into the restriction along the identity, as a map over the algebra. -/
def ofRestrictId (f : M ⟶ N.restrictScalars (𝟙 A)) : M ⟶ N where
  toLinearMap :=
    { toFun := fun x => f.toLinearMap x
      map_add' := f.toLinearMap.map_add
      map_smul' := f.toLinearMap.map_smul }
  map_mem := f.map_mem
  map_d := f.map_d

variable (A) in
/-- The semifree resolution over `A`, as a functor. -/
noncomputable def resolutionFunctor : DGModule A ⥤ SemifreeModuleCat A where
  obj M := Resolution.total M
  map f := InducedCategory.homMk (ofRestrictId (DGModuleOver.resolutionHom (toOverHom f)).map)
  map_id M := by
    refine InducedCategory.hom_ext (DGModule.hom_ext fun x => ?_)
    exact congrArg (fun g => DGModuleOver.Hom.apply g x)
      ((DGModuleOver.resolution k).map_id ⟨A, M⟩)
  map_comp {M N P} f g := by
    refine InducedCategory.hom_ext (DGModule.hom_ext fun x => ?_)
    exact congrArg (fun e => DGModuleOver.Hom.apply e x)
      ((DGModuleOver.resolution k).map_comp (toOverHom f) (toOverHom g))

variable (A) in
/-- The resolution map, natural in the module. -/
noncomputable def resolutionCounit : resolutionFunctor A ⋙ inducedFunctor _ ⟶ 𝟭 (DGModule A) where
  app M := Resolution.totalMap M
  naturality M N f := (Resolution.total M).hom_ext fun t => by
    have h₁ : ((resolutionFunctor A).map f).hom.toLinearMap ((Resolution.total M).gen t).val =
        ((Resolution.total N).gen (DGModuleOver.totalBasisMap (toOverHom f) t)).val :=
      DGModuleOver.resolutionHom_gen (toOverHom f) t
    have h₂ : ∀ (P : DGModule A) (i : Resolution.Total P),
        (Resolution.totalMap P).toLinearMap ((Resolution.total P).gen i).val =
          Resolution.totalValue P i := fun P i => by
      unfold Resolution.totalMap
      exact SemifreeModule.lift_gen (M := Resolution.total P) _ _ _ i
    exact (congrArg (Resolution.totalMap N).toLinearMap h₁).trans ((h₂ N _).trans
      ((DGModuleOver.totalValue_map (toOverHom f) t).trans
        (congrArg f.toLinearMap (h₂ M t)).symm))

/-- The resolution map is a quasi-isomorphism. -/
theorem quasiIsomorphisms_resolutionCounit_app (M : DGModule A) :
    quasiIsomorphisms A ((resolutionCounit A).app M) :=
  (Resolution.isAcyclicSurjection_totalMap M).quasiIsomorphisms

/-- The resolution respects quasi-isomorphisms. -/
theorem quasiIsomorphisms_resolutionFunctor_map {f : M ⟶ N} (hf : quasiIsomorphisms A f) :
    SemifreeModuleCat.quasiIsomorphisms A ((resolutionFunctor A).map f) := by
  refine (quasiIsomorphisms A).of_postcomp _ _ (quasiIsomorphisms_resolutionCounit_app N) ?_
  have h : ((resolutionFunctor A).map f).hom ≫ (resolutionCounit A).app N =
      (resolutionCounit A).app M ≫ f := (resolutionCounit A).naturality f
  exact h ▸ (quasiIsomorphisms A).comp_mem _ _ (quasiIsomorphisms_resolutionCounit_app M) hf

end DerivedGeometry.DGModule
