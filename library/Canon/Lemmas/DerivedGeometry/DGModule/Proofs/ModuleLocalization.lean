import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModulePowers
import Canon.Lemmas.DerivedGeometry.DGModule.ModulePathObjects
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.ConstantForms
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.HomotopicRestriction
import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Canon.Lemmas.InfinityCat.PathObjects.Proofs.Localization

/-!
# Modules over a semifree algebra as a localisation

Over a ring that contains the rational numbers the modules over a semifree algebra are the
localisation of the category of semifree modules at the quasi-isomorphisms: the resolved forms with
coefficients are functorial path objects.

## Main results

* `DerivedGeometry.isLocalizationAt_moduleFunctor`
-/

universe u

open CategoryTheory Opposite Simplicial SSet SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The constant forms with coefficients are a quasi-isomorphism. -/
theorem quasiIsomorphisms_constantsMap (N : SemifreeModule R.1.obj) (d : SimplexCategoryᵒᵖ) :
    DGModule.quasiIsomorphisms R.1.obj (constantsMap N d) :=
  DGModule.quasiIsomorphisms_toBaseChangeHom_of_isHomologyBijective
    (f := (constIncl R.1).app d) (isHomologyBijective_constants R.1 d.unop.len) N

/-- The restrictions of forms with coefficients are quasi-isomorphisms. -/
theorem quasiIsomorphisms_levelModuleMap (N : SemifreeModule R.1.obj) {d e : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) : DGModule.quasiIsomorphisms R.1.obj (levelModuleMap N f) :=
  (DGModule.quasiIsomorphisms R.1.obj).of_precomp (constantsMap N d) _
    (quasiIsomorphisms_constantsMap N d)
    ((constantsMap_levelModuleMap N f).symm ▸ quasiIsomorphisms_constantsMap N e)

/-- The projections of the path objects are quasi-isomorphisms. -/
theorem moduleQuasiIsos_modulePathObjects (Y : (semifreeModules R).Obj) (m : SimplexCategory)
    (t : Fin (m.len + 1)) : moduleQuasiIsos R ((modulePathObjects R).proj Y m t) := by
  obtain ⟨h, hh⟩ := (moduleHom_bijective _ _).2 ((modulePathObjects R).proj Y m t)
  have e : h ≫ constantsMap Y (op ⦋0⦌) = (resolutionCounit R.1.obj).app (levelModule Y (op m)) ≫
      levelModuleMap Y (SimplexCategory.const ⦋0⦌ m t).op := by
    refine (mapAdjoint_homEquiv' h).symm.trans ((congrArg (fun f => mapAdjoint (homEquiv' _ _ f))
      hh).trans ((congrArg mapAdjoint ((homEquiv' _ _).apply_symm_apply _)).trans
        ((mapAdjoint_map _ _).trans ?_)))
    exact congrArg (· ≫ levelModuleMap Y _) (mapAdjoint_formsEval Y (op m))
  rw [← hh]
  refine (moduleQuasiIsos_moduleHom_iff _).2 ((DGModule.quasiIsomorphisms R.1.obj).of_postcomp _ _
    (quasiIsomorphisms_constantsMap Y (op ⦋0⦌)) (e ▸ ?_))
  exact (DGModule.quasiIsomorphisms R.1.obj).comp_mem _ _
    (quasiIsomorphisms_resolutionCounit_app _) (quasiIsomorphisms_levelModuleMap _ _)

variable (R) in
/-- The coherent nerve of the semifree modules is the localisation at the quasi-isomorphisms. -/
theorem isLocalizationAt_ofNerve_semifreeModules :
    IsLocalizationAt (nerveEdges (moduleQuasiIsos R)) (ofNerve (semifreeModules R).Obj) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    quasicategory_of_iso (moduleNerveIso R).symm
  exact (modulePathObjects R).isLocalizationAt_ofNerve _ moduleQuasiIsos_modulePathObjects
    fun _ _ _ hf => (invertsEdge_iff _ _).1 (invertsEdge_of_moduleQuasiIsos hf)

omit [Algebra ℚ k] in
theorem exists_moduleFunctor_map_eq {M N : SemifreeModuleCat R.1.obj}
    (f : (moduleFunctor R).obj M ⟶ (moduleFunctor R).obj N) :
    ∃ g : M ⟶ N, (moduleFunctor R).map g = f :=
  ((moduleHom_bijective _ _).2 f).imp' InducedCategory.homMk fun _ h => h

omit [Algebra ℚ k] in
theorem moduleFunctor_map_injective {M N : SemifreeModuleCat R.1.obj} {f g : M ⟶ N}
    (h : (moduleFunctor R).map f = (moduleFunctor R).map g) : f = g :=
  InducedCategory.hom_ext ((moduleHom_bijective _ _).1 h)

variable (R) in
/-- The functor from the simplicial category of semifree modules back to modules. -/
noncomputable def moduleFunctorInverse : (semifreeModules R).Obj ⥤ SemifreeModuleCat R.1.obj where
  obj M := M
  map f := (exists_moduleFunctor_map_eq f).choose
  map_id M := moduleFunctor_map_injective ((exists_moduleFunctor_map_eq _).choose_spec.trans
    ((moduleFunctor R).map_id M).symm)
  map_comp f g := moduleFunctor_map_injective ((exists_moduleFunctor_map_eq _).choose_spec.trans
    ((congrArg₂ (· ≫ ·) (exists_moduleFunctor_map_eq f).choose_spec
      (exists_moduleFunctor_map_eq g).choose_spec).symm.trans ((moduleFunctor R).map_comp _ _).symm))

variable (R) in
/-- The simplicial category of semifree modules has the nerve of the category of modules. -/
noncomputable def moduleFunctorNerveIso :
    nerve (SemifreeModuleCat R.1.obj) ≅ nerve (semifreeModules R).Obj where
  hom := nerveMap (moduleFunctor R)
  inv := nerveMap (moduleFunctorInverse R)
  hom_inv_id := congrArg nerveMap (CategoryTheory.Functor.hext
    (F := moduleFunctor R ⋙ moduleFunctorInverse R) (G := 𝟭 _) (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (moduleFunctor_map_injective (exists_moduleFunctor_map_eq _).choose_spec))
  inv_hom_id := congrArg nerveMap (CategoryTheory.Functor.hext
    (F := moduleFunctorInverse R ⋙ moduleFunctor R) (G := 𝟭 _) (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (exists_moduleFunctor_map_eq _).choose_spec)

variable (R) in
/-- **Modules as a localisation.**  Over a ring that contains the rational numbers the coherent
nerve of the semifree modules over a semifree algebra is the localisation of the category of
semifree modules at the quasi-isomorphisms. -/
theorem isLocalizationAt_moduleFunctor :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.1.obj))
      (nerveMap (moduleFunctor R) ≫ ofNerve (semifreeModules R).Obj) :=
  isLocalizationAt_iso_comp (moduleFunctorNerveIso R)
    (fun _ => moduleQuasiIsos_moduleHom_iff _) (isLocalizationAt_ofNerve_semifreeModules R)

end DerivedGeometry
