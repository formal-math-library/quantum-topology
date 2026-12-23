import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# Strict maps of modules in the family of modules

A map of semifree modules over one algebra is a map of one-module tuples that fixes the algebra
and the position, and every such map of tuples is of that form.  Extending it to the forms gives
the morphism of the simplicial category of semifree modules given by the strict map.

## Main definitions and results

* `DerivedGeometry.SemifreeTuples.oneHom g`, with `exists_eq_oneHom`;
* `DerivedGeometry.underlying_semifreeModulesIncl_moduleHom`: the comparison.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

open DGModule (levelHom levelAdjoint levelAdjoint_levelHom)

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N : SemifreeModule R.1.obj}

/-- A map of modules, as a map of one-module tuples. -/
noncomputable def SemifreeTuples.oneHom (g : M.toDGModule ⟶ N.toDGModule) :
    @Quiver.Hom (SemifreeTuples k) _ (oneTuple R M) (oneTuple R N) :=
  InducedCategory.homMk (ModuleTuple.unaryHom (X := (oneTuple R M).toModuleTuple)
    (Y := (oneTuple R N).toModuleTuple) (𝟙 R.1) (𝟙 (FinPtd.of.{u} 1)) id
    (fun j => ModuleTuple.fibre_id j) fun _ => ModuleTuple.toRestrictId g)

theorem SemifreeTuples.oneHom_maps (g : M.toDGModule ⟶ N.toDGModule) (a : Fin 1)
    (x : ∀ b, ((oneTuple R M).toModuleTuple.obj b).Homog) :
    ((SemifreeTuples.oneHom g).hom.maps a).toFun x = g.toLinearMap (x a).val :=
  rfl

/-- A map of one-module tuples that fixes the algebra and the position is a map of modules. -/
theorem SemifreeTuples.exists_eq_oneHom
    (F : @Quiver.Hom (SemifreeTuples k) _ (oneTuple R M) (oneTuple R N))
    (hA : F.hom.algHom = 𝟙 R.1) (hI : F.hom.indexHom = 𝟙 (FinPtd.of.{u} 1)) :
    ∃ g : M.toDGModule ⟶ N.toDGModule, F = SemifreeTuples.oneHom g := by
  obtain ⟨⟨φ, α, maps⟩⟩ := F
  cases hA
  cases hI
  obtain ⟨g, hg⟩ := MultilinearMap.exists_hom_eq (maps (0 : Fin 1)) (ModuleTuple.fibre_id _)
  refine ⟨g, InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_)⟩
  obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
  exact hg x

/-- A composite of maps of modules gives the composite map of tuples. -/
theorem SemifreeTuples.oneHom_comp {P : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) (h : N.toDGModule ⟶ P.toDGModule) :
    SemifreeTuples.oneHom g ≫ SemifreeTuples.oneHom h = SemifreeTuples.oneHom (g ≫ h) :=
  InducedCategory.hom_ext (ModuleTuple.Hom.ext (Category.id_comp _) (Category.id_comp _)
    fun a x => ModuleTuple.comp_unaryHom_maps (X := (oneTuple R N).toModuleTuple)
      (Y := (oneTuple R P).toModuleTuple) _ _ id (fun j => ModuleTuple.fibre_id j) _
      (SemifreeTuples.oneHom g).hom a x)

/-- A map of modules is determined by its map of tuples. -/
theorem SemifreeTuples.oneHom_injective {g h : M.toDGModule ⟶ N.toDGModule}
    (e : SemifreeTuples.oneHom g = SemifreeTuples.oneHom h) : g = h := by
  refine DGModule.hom_ext fun x => ?_
  induction x using DGModule.induction_on (M := M.toDGModule) with
  | h₀ => rw [map_zero, map_zero]
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  | hmem n u hu =>
    exact congrArg (fun F : @Quiver.Hom (SemifreeTuples k) _ (oneTuple R M) (oneTuple R N) =>
      (F.hom.maps (0 : Fin 1)).toFun fun _ => (⟨n, u, hu⟩ : M.toDGModule.Homog)) e

/-- The extension to the forms at one level is the level map. -/
theorem tupleExtension_oneHom (g : M.toDGModule ⟶ N.toDGModule) (d : SimplexCategoryᵒᵖ) :
    tupleExtension (SemifreeTuples.oneHom g).hom d = ofLevelHom (levelHom g d) := by
  refine SemifreeTuple.hom_ext_constants ?_ (tupleExtension_indexHom _ d) ?_
  · exact (tupleExtension_algHom _ d).trans (formsMap_id R d)
  refine (constants_tupleExtension _ d).trans ?_
  have hkey : ∀ z, (levelHom g d).toLinearMap (M.toBaseChange ((constIncl R.1).app d).hom z) =
      N.toBaseChange ((constIncl R.1).app d).hom (g.toLinearMap z) := fun z =>
    congrArg (fun t => t.toLinearMap z) (levelAdjoint_levelHom (d := d) g)
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
    fun a x => ?_
  have hr := SemifreeTuple.constants_comp_maps (X := oneTuple R M) (ofLevelHom (levelHom g d)) a x
  refine Eq.trans ?_ (hr.trans (ofLevelHom_apply (levelHom g d) a _)).symm
  refine Eq.trans ?_ (hkey (x a).val).symm
  change ((crossing (SemifreeTuples.oneHom g).hom.indexHom _ _).negOnePow : ℤ) • _ = _
  rw [show crossing (SemifreeTuples.oneHom g).hom.indexHom _ _ = 0 from crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

/-- The strict map in the family of modules is the extension of the map of one-module tuples. -/
theorem underlying_semifreeModulesIncl_moduleHom {M N : (semifreeModules R).Obj}
    (g : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)) :
    (CoherentNerve.underlying (semifreeModulesIncl R)).map (moduleHom g) =
      (tupleConstantForms k).map (SemifreeTuples.oneHom g) := by
  refine (CoherentNerve.underlying_map _ _).trans ((Equiv.symm_apply_eq _).2 ?_)
  refine Subtype.ext (tupleSimplex_ext (X := oneTuple R M) (Y := oneTuple R N) ?_ ?_)
  · refine Functor.functorHom_ext fun n θ => ?_
    refine ((homEquiv' (C := (semifreeModules R).Obj) M N (moduleHom g)).2 n θ).1.trans ?_
    exact ((tupleExtension_algHom (SemifreeTuples.oneHom g).hom n).trans (formsMap_id R n)).symm
  · refine (ofLevelHom_toMapSimplex (M := M) (N := N)
      (homEquiv' (C := (semifreeModules R).Obj) M N (moduleHom g))).symm.trans ?_
    rw [moduleHom, Equiv.apply_symm_apply, (exists_vertex g).choose_spec]
    exact (tupleExtension_oneHom g _).symm

end DerivedGeometry
