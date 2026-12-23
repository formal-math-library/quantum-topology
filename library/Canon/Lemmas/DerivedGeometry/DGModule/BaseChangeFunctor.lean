import Canon.Lemmas.DerivedGeometry.ClosedSupport.Duality
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Levels
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Base change of modules as a simplicial functor

Along a map `φ : R → S` of semifree algebras the base change of modules acts on all simplices of
mapping objects, by applying the map to the values on generators.  The maps `m ↦ 1 ⊗ m` are
natural for these simplices.

## Main definitions and results

* `DerivedGeometry.baseChangeLevelHom i g`: the base change of a simplex of maps;
* `DerivedGeometry.moduleBaseChange φ`: the simplicial functor;
* `DerivedGeometry.isNatural_baseChangeHom`: the maps `m ↦ 1 ⊗ m` are natural.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelAlg levelAlgMap pullbackMap restrictLevel)
open IsOddCell (levelCellMap)

variable {k : Type u} [CommRing k]

section Level

variable {P C : CommDGAlgCat.{u} k} (i : P ⟶ C) {M N Q : SemifreeModule P.obj}
  {d e : SimplexCategoryᵒᵖ}

/-- The differential of a level of a base change is that of the level, mapped. -/
theorem levelMod_baseChange_differential (M : SemifreeModule P.obj) (j : M.basis) :
    (levelMod (M.baseChange i.hom) d).differential j =
      ((levelMod M d).differential j).mapRange (levelCellMap i d).toAlgHom (map_zero _) :=
  Finsupp.ext fun l => congrArg (fun g : P.obj ⟶ levelAlg C d => g.toAlgHom (M.differential j l))
    (IsOddCell.constIncl_levelCellMap (φ := i) d)

/-- The base change of a simplex of maps: its values on generators, mapped. -/
def baseChangeLevelHom (g : LevelHom M N d) :
    LevelHom (M.baseChange i.hom) (N.baseChange i.hom) d :=
  (levelMod (M.baseChange i.hom) d).lift (N := (levelMod (N.baseChange i.hom) d).toDGModule)
    (fun j => (show N.basis →₀ (levelAlg P d).carrier from
      g.toLinearMap ((levelMod M d).gen j).val).mapRange (levelCellMap i d).toAlgHom (map_zero _))
    (fun j l => (levelCellMap i d).map_mem (g.map_mem ((levelMod M d).gen_mem j) l))
    fun j => by
      refine (congrArg (fun δ => SemifreeModule.extendD _ δ _)
        (funext (levelMod_baseChange_differential i N))).trans
          ((SemifreeModule.extendD_mapRange _ _ _).trans ?_)
      refine (congrArg (Finsupp.mapRange _ (map_zero _))
        ((levelMod M d).d_apply_gen g j)).trans ?_
      refine (SemifreeModule.mapRange_linearCombination _ _ _).trans ?_
      exact congrArg (Finsupp.linearCombination _ _) (levelMod_baseChange_differential i M j).symm

theorem baseChangeLevelHom_gen (g : LevelHom M N d) (j : M.basis) :
    (baseChangeLevelHom i g).toLinearMap ((levelMod (M.baseChange i.hom) d).gen j).val =
      (show N.basis →₀ (levelAlg P d).carrier from
        g.toLinearMap ((levelMod M d).gen j).val).mapRange (levelCellMap i d).toAlgHom (map_zero _) :=
  (levelMod (M.baseChange i.hom) d).lift_gen
    (N := (levelMod (N.baseChange i.hom) d).toDGModule) _ _ _ j

/-- The base change of a simplex commutes with applying the map to coefficients. -/
theorem baseChangeLevelHom_mapRange (g : LevelHom M N d)
    (x : M.basis →₀ (levelAlg P d).carrier) :
    (baseChangeLevelHom i g).toLinearMap
        (x.mapRange (levelCellMap i d).toAlgHom (map_zero _)) =
      (show N.basis →₀ (levelAlg P d).carrier from g.toLinearMap x).mapRange
        (levelCellMap i d).toAlgHom (map_zero _) := by
  refine ((levelMod (M.baseChange i.hom) d).apply_eq_extend (baseChangeLevelHom i g) _).trans ?_
  refine Eq.trans ?_ (congrArg (Finsupp.mapRange _ (map_zero _))
    ((levelMod M d).apply_eq_extend g x)).symm
  refine Eq.trans ?_ (SemifreeModule.mapRange_linearCombination _ _ _).symm
  exact congrArg (fun w => Finsupp.linearCombination (levelAlg C d).carrier w _)
    (funext (baseChangeLevelHom_gen i g))

theorem baseChangeLevelHom_id (d : SimplexCategoryᵒᵖ) :
    baseChangeLevelHom i (𝟙 (levelMod M d).toDGModule : LevelHom M M d) = 𝟙 _ :=
  (levelMod (M.baseChange i.hom) d).hom_ext fun j =>
    (baseChangeLevelHom_gen i _ j).trans
      ((Finsupp.mapRange_single (hf := map_zero _)).trans
        (congrArg (Finsupp.single j) (map_one (levelCellMap i d).toAlgHom)))

theorem baseChangeLevelHom_comp (g : LevelHom M N d) (h : LevelHom N Q d) :
    baseChangeLevelHom i (g ≫ h : LevelHom M Q d) =
      (baseChangeLevelHom i g ≫ baseChangeLevelHom i h :
        LevelHom (M.baseChange i.hom) (Q.baseChange i.hom) d) :=
  (levelMod (M.baseChange i.hom) d).hom_ext fun j =>
    (baseChangeLevelHom_gen i _ j).trans
      (Eq.trans (baseChangeLevelHom_mapRange i h _).symm
        (congrArg (baseChangeLevelHom i h).toLinearMap (baseChangeLevelHom_gen i g j)).symm)

/-- The base change of simplices is simplicial. -/
theorem baseChangeLevelHom_pullbackMap (θ : d ⟶ e) (g : LevelHom M N d) :
    baseChangeLevelHom i (pullbackMap θ g) = pullbackMap θ (baseChangeLevelHom i g) := by
  refine (levelMod (M.baseChange i.hom) e).hom_ext fun j => ?_
  refine (baseChangeLevelHom_gen i _ j).trans (Eq.trans ?_
    ((DGModule.pullbackMap_gen θ _ j).trans (congrArg (restrictLevel θ _)
      (baseChangeLevelHom_gen i g j))).symm)
  refine (congrArg (Finsupp.mapRange _ (map_zero _)) (DGModule.pullbackMap_gen θ g j)).trans ?_
  refine Finsupp.ext fun l => ?_
  exact congrArg (fun t : levelAlg P d ⟶ levelAlg C e => t.toAlgHom
    ((show N.basis →₀ (levelAlg P d).carrier from g.toLinearMap ((levelMod M d).gen j).val) l))
      (IsOddCell.levelAlgMap_levelCellMap (φ := i) θ)

end Level

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

/-- The base change of a simplex of a mapping object. -/
def baseChangeSimplex {M N : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom M N).obj d) :
    (sHom (show (semifreeModules S).Obj from
        (show SemifreeModule R.1.obj from M).baseChange φ.hom)
      (show (semifreeModules S).Obj from
        (show SemifreeModule R.1.obj from N).baseChange φ.hom)).obj d :=
  Classical.choose (toMapSimplex_surjective (baseChangeLevelHom φ (toMapSimplex F)))

theorem toMapSimplex_baseChangeSimplex {M N : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom M N).obj d) :
    toMapSimplex (baseChangeSimplex φ F) = baseChangeLevelHom φ (toMapSimplex F) :=
  Classical.choose_spec (toMapSimplex_surjective (baseChangeLevelHom φ (toMapSimplex F)))

/-- **Base change of modules, as a simplicial functor.** -/
def moduleBaseChange :
    EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules S).Obj where
  obj M := (show SemifreeModule R.1.obj from M).baseChange φ.hom
  map M N :=
    { app := fun d => ↾fun F => baseChangeSimplex φ F
      naturality := fun d d' θ => by
        ext F
        refine toMapSimplex_injective ?_
        refine (toMapSimplex_baseChangeSimplex φ _).trans ?_
        refine (congrArg (baseChangeLevelHom φ) (toMapSimplex_map θ F)).trans
          ((baseChangeLevelHom_pullbackMap φ θ _).trans ?_)
        exact ((toMapSimplex_map θ _).trans
          (congrArg (pullbackMap θ) (toMapSimplex_baseChangeSimplex φ F))).symm }
  map_id M := by
    ext d ⟨⟩
    exact toMapSimplex_injective ((toMapSimplex_baseChangeSimplex φ _).trans
      ((congrArg (baseChangeLevelHom φ) toMapSimplex_sId).trans
        ((baseChangeLevelHom_id φ d).trans toMapSimplex_sId.symm)))
  map_comp M N Q := by
    ext d ⟨F, G⟩
    exact toMapSimplex_injective ((toMapSimplex_baseChangeSimplex φ _).trans
      ((congrArg (baseChangeLevelHom φ) (toMapSimplex_sComp F G)).trans
        ((baseChangeLevelHom_comp φ _ _).trans
          ((congrArg₂ (· ≫ ·) (toMapSimplex_baseChangeSimplex φ F)
            (toMapSimplex_baseChangeSimplex φ G)).symm.trans (toMapSimplex_sComp _ _).symm))))

theorem toMapSimplex_moduleBaseChange {M N : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom M N).obj d) :
    toMapSimplex (((moduleBaseChange φ).map M N).app d F) =
      baseChangeLevelHom φ (toMapSimplex F) :=
  toMapSimplex_baseChangeSimplex φ F

/-- Base change edges are natural for simplices of maps of modules. -/
theorem isNatural_baseChangeHom :
    CoherentNerve.IsNatural (F₀ := semifreeModulesIncl R)
      (F₁ := (moduleBaseChange φ).comp SSet (semifreeModulesIncl S))
      fun M => baseChangeHom φ 1 fun _ => (show SemifreeModule R.1.obj from M) := by
  intro M N d F
  let G : (sHom _ _).obj d := ((moduleBaseChange φ).map M N).app d F
  have hb : ∀ (K : SemifreeModule R.1.obj),
      (CoherentNerve.constSimplex (baseChangeHom φ 1 fun _ => K) d).1.app d (𝟙 d) =
        baseChangeLevel φ 1 (fun _ => K) d := fun K => rfl
  refine Subtype.ext (tupleSimplex_ext ?_ ?_)
  · refine Functor.functorHom_ext fun n θ => ?_
    show formsMap φ n ≫ (G.1.app n θ).algHom = (F.1.app n θ).algHom ≫ formsMap φ n
    rw [(G.2 n θ).1, (F.2 n θ).1]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · show baseChangeLevel φ 1 (fun _ => (show SemifreeModule R.1.obj from M)) d ≫
      G.1.app d (𝟙 d) = F.1.app d (𝟙 d) ≫
        baseChangeLevel φ 1 (fun _ => (show SemifreeModule R.1.obj from N)) d
    rw [← ofLevelHom_toMapSimplex F, ← ofLevelHom_toMapSimplex G,
      toMapSimplex_moduleBaseChange]
    refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      rfl fun a x => ?_
    obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
    change ((crossing _ _ _).negOnePow : ℤ) • _ = ((crossing _ _ _).negOnePow : ℤ) • _
    refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
    exact baseChangeLevelHom_mapRange φ (toMapSimplex F) (x (0 : Fin 1)).val

end DerivedGeometry
