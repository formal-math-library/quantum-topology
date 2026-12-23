import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationPathObject
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory

/-!
# Maps of semifree modules as maps into forms with coefficients

A simplex of maps from `M` to `N` is the same as a map of modules over `R` from `M` into the forms
on the simplex with coefficients in `N`; restriction, constant simplices and precomposition go
over to composites.  Consequently the maps of semifree modules are all the morphisms of the
simplicial category of semifree modules.

## Main definitions and results

* `DerivedGeometry.DGModule.levelAdjoint g`: the map into forms, bijective by
  `DerivedGeometry.DGModule.levelAdjoint_bijective`.
* `DerivedGeometry.mapAdjoint F`: the same for a simplex of the simplicial category.
* `DerivedGeometry.moduleFunctor R`: the functor from modules and maps, bijective on morphisms by
  `DerivedGeometry.moduleHom_bijective`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat

namespace DerivedGeometry

namespace DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M N P : SemifreeModule R.obj}
  {d e : SimplexCategoryᵒᵖ}

/-- A simplex of maps, as a map into the forms with coefficients. -/
noncomputable def levelAdjoint (g : LevelHom M N d) : M.toDGModule ⟶ levelModule N d where
  toLinearMap :=
    { toFun := fun x => g.toLinearMap (M.toBaseChange ((constIncl R).app d).hom x)
      map_add' := fun x y => (congrArg g.toLinearMap
        (map_add (M.toBaseChange ((constIncl R).app d).hom) x y)).trans (map_add _ _ _)
      map_smul' := fun r x => (congrArg g.toLinearMap
        (M.toBaseChange_smul ((constIncl R).app d).hom r x)).trans (g.toLinearMap.map_smul _ _) }
  map_mem hx := g.map_mem (M.toBaseChange_mem _ hx)
  map_d x := (congrArg g.toLinearMap (M.toBaseChange_d _ x)).trans (g.map_d _)

theorem levelAdjoint_apply (g : LevelHom M N d) (x : M.basis →₀ R.obj.carrier) :
    (levelAdjoint g).toLinearMap x =
      g.toLinearMap (M.toBaseChange ((constIncl R).app d).hom x) :=
  rfl

/-- The value at a generator. -/
theorem levelAdjoint_gen (g : LevelHom M N d) (i : M.basis) :
    (levelAdjoint g).toLinearMap (M.gen i).val = g.toLinearMap ((levelMod M d).gen i).val :=
  congrArg g.toLinearMap (SemifreeModule.toBaseChange_gen ((constIncl R).app d).hom i)

/-- Simplices of maps are the maps into the forms with coefficients. -/
theorem levelAdjoint_bijective :
    Function.Bijective (levelAdjoint : LevelHom M N d → (M.toDGModule ⟶ levelModule N d)) := by
  refine ⟨fun g g' h => (levelMod M d).hom_ext fun i => ?_, fun F => ?_⟩
  · rw [← levelAdjoint_gen g i, ← levelAdjoint_gen g' i, h]
  · refine ⟨(levelMod M d).lift (fun i => F.toLinearMap (M.gen i).val)
      (fun i => F.map_mem (M.gen_mem i)) (fun i => ?_), M.hom_ext fun i => ?_⟩
    · exact (F.map_d _).symm.trans ((congrArg F.toLinearMap (M.d_apply_gen (𝟙 M.toDGModule) i)).trans
        (M.map_extend ((constIncl R).app d).hom (P := M.toDGModule)
          (Q := (levelMod N d).toDGModule) F.toLinearMap.toAddMonoidHom
          F.toLinearMap.map_smul (fun j => (M.gen j).val) (M.differential i)))
    · exact (levelAdjoint_gen _ i).trans ((levelMod M d).lift_gen _ _ _ i)

/-- Restriction of simplices is restriction of forms. -/
theorem levelAdjoint_pullbackMap (f : d ⟶ e) (g : LevelHom M N d) :
    levelAdjoint (pullbackMap f g) = levelAdjoint g ≫ levelModuleMap N f := by
  refine M.hom_ext fun i => ?_
  exact (levelAdjoint_gen _ i).trans ((pullbackMap_gen f g i).trans
    (congrArg (restrictLevel f N) (levelAdjoint_gen g i)).symm)

/-- A constant simplex followed by a simplex is a composite. -/
theorem levelAdjoint_levelHom_comp (h : M.toDGModule ⟶ N.toDGModule) (g : LevelHom N P d) :
    levelAdjoint (levelHom h d ≫ g) = h ≫ levelAdjoint g := by
  refine M.hom_ext fun i => ?_
  exact (levelAdjoint_gen _ i).trans ((congrArg g.toLinearMap (levelHom_gen h i)).trans
    (levelAdjoint_apply g (h.toLinearMap (M.gen i).val)).symm)

/-- A constant simplex is a map into the constant forms. -/
theorem levelAdjoint_levelHom (h : M.toDGModule ⟶ N.toDGModule) :
    levelAdjoint (levelHom h d) = h ≫ constantsMap N d := by
  refine M.hom_ext fun i => ?_
  exact (levelAdjoint_gen _ i).trans ((levelHom_gen h i).trans rfl)

end DGModule

open DGModule

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N P : (semifreeModules R).Obj} {d e : SimplexCategoryᵒᵖ}

/-- A simplex of the simplicial category of modules, as a map into forms with coefficients. -/
noncomputable def mapAdjoint (F : (sHom M N).obj d) :
    SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶ levelModule N d :=
  levelAdjoint (toMapSimplex F)

theorem mapAdjoint_bijective :
    Function.Bijective (mapAdjoint : (sHom M N).obj d → _) :=
  levelAdjoint_bijective.comp ⟨toMapSimplex_injective, toMapSimplex_surjective⟩

theorem mapAdjoint_map (f : d ⟶ e) (F : (sHom M N).obj d) :
    mapAdjoint ((sHom M N).map f F) = mapAdjoint F ≫ levelModuleMap N f :=
  (congrArg levelAdjoint (toMapSimplex_map f F)).trans (levelAdjoint_pullbackMap f _)

theorem mapAdjoint_constSimplex_moduleHom (h : SemifreeModule.toDGModule
    (M : SemifreeModule R.1.obj) ⟶ SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)) :
    mapAdjoint (CoherentNerve.constSimplex (moduleHom h) d) = h ≫ constantsMap N d :=
  (congrArg levelAdjoint (toMapSimplex_constSimplex_moduleHom h)).trans (levelAdjoint_levelHom h)

theorem mapAdjoint_sComp_moduleHom (h : SemifreeModule.toDGModule
    (M : SemifreeModule R.1.obj) ⟶ SemifreeModule.toDGModule (N : SemifreeModule R.1.obj))
    (F : (sHom N P).obj d) :
    mapAdjoint (CoherentNerve.sComp (CoherentNerve.constSimplex (moduleHom h) d) F) =
      h ≫ mapAdjoint F :=
  ((congrArg levelAdjoint (toMapSimplex_sComp _ F)).trans (congrArg
    (fun G => levelAdjoint (G ≫ toMapSimplex F)) (toMapSimplex_constSimplex_moduleHom h))).trans
      (levelAdjoint_levelHom_comp h (toMapSimplex F))

theorem mapAdjoint_homEquiv' (h : SemifreeModule.toDGModule
    (M : SemifreeModule R.1.obj) ⟶ SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)) :
    mapAdjoint (homEquiv' M N (moduleHom h)) = h ≫ constantsMap N (op ⦋0⦌) := by
  rw [← CoherentNerve.constSimplex_zero]
  exact mapAdjoint_constSimplex_moduleHom h

/-- The maps of semifree modules are all the morphisms of the simplicial category. -/
theorem moduleHom_bijective (M N : (semifreeModules R).Obj) :
    Function.Bijective (moduleHom (M := M) (N := N)) := by
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · have h' := (mapAdjoint_homEquiv' g).symm.trans
      ((congrArg (fun f => mapAdjoint (homEquiv' M N f)) h).trans (mapAdjoint_homEquiv' g'))
    have e := congrArg (· ≫ pointInverse N) h'
    simp only [Category.assoc] at e
    exact ((Category.comp_id g).symm.trans (congrArg (g ≫ ·) (constantsMap_pointInverse N).symm)).trans
      (e.trans ((congrArg (g' ≫ ·) (constantsMap_pointInverse N)).trans (Category.comp_id g')))
  · refine ⟨mapAdjoint (homEquiv' M N f) ≫ pointInverse N, (homEquiv' M N).injective
      (mapAdjoint_bijective.1 ((mapAdjoint_homEquiv' _).trans ?_))⟩
    exact (Category.assoc _ _ _).trans ((congrArg (mapAdjoint (homEquiv' M N f) ≫ ·)
      (pointInverse_constantsMap N)).trans (Category.comp_id _))

theorem moduleHom_id (M : (semifreeModules R).Obj) :
    moduleHom (𝟙 (SemifreeModule.toDGModule (M : SemifreeModule R.1.obj))) = 𝟙 M := by
  refine (homEquiv' M M).injective (mapAdjoint_bijective.1 ((mapAdjoint_homEquiv' _).trans ?_))
  refine (levelAdjoint_levelHom _).symm.trans ((congrArg levelAdjoint levelHom_id).trans ?_)
  rw [← CoherentNerve.constSimplex_zero, CoherentNerve.constSimplex_id]
  exact congrArg levelAdjoint toMapSimplex_sId.symm

theorem moduleHom_comp (g : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj))
    (h : SemifreeModule.toDGModule (N : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)) :
    moduleHom (g ≫ h) = moduleHom g ≫ moduleHom h := by
  refine (homEquiv' M P).injective (mapAdjoint_bijective.1 ((mapAdjoint_homEquiv' _).trans ?_))
  rw [← CoherentNerve.constSimplex_zero, ← CoherentNerve.sComp_constSimplex]
  exact ((mapAdjoint_sComp_moduleHom g _).trans
    ((congrArg (g ≫ ·) (mapAdjoint_constSimplex_moduleHom h)).trans
      (Category.assoc g h _).symm)).symm

variable (R) in
/-- Semifree modules and their maps, in the simplicial category of semifree modules. -/
noncomputable def moduleFunctor : SemifreeModuleCat R.1.obj ⥤ (semifreeModules R).Obj where
  obj M := M
  map g := moduleHom g.hom
  map_id M := moduleHom_id M
  map_comp g h := moduleHom_comp g.hom h.hom

end DerivedGeometry
