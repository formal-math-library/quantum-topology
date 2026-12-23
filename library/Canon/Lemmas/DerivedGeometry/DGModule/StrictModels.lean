import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsPush
import Canon.Lemmas.InfinityCat.RelativeNerveArrows

/-!
# Strict models of two modules along a family of algebras under the ground

Let `A` be a family of semifree algebras under `R`, indexed by a category `J`, and let `M` be a
semifree `R`-module.  The base changes of `M` are a functor to semifree tuples, so they give a
map from the nerve of `J` to the family of modules.  For two modules the simplicial sets of maps
between the base changes form a diagram on `J`, and they are strict arrows between the two
functors.

## Main definitions

* `DerivedGeometry.StrictModels.strictFamily M φ`: the base changes, as semifree tuples.
* `DerivedGeometry.StrictModels.strictSection M φ`: the map to the family of modules.
* `DerivedGeometry.StrictModels.valueSpaces M N φ`, `valueDiagram M N φ`: the maps between them.
* `DerivedGeometry.StrictModels.valueArrows M N φ`: the strict arrows.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.StrictModels

open DGModule (LevelHom levelMod mapSpace)

variable {k : Type u} [CommRing k]

section Levels

variable {R : CommDGAlgCat.{u} k} {S T : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {φ : R ⟶ S.1} {ψ : R ⟶ T.1} (f : S.1 ⟶ T.1) (hf : φ ≫ f = ψ)
  (M N : SemifreeModule R.obj)

/-- The map of one-module tuples between the base changes along a map of algebras under `R`. -/
def changeTupleHom :
    @Quiver.Hom (SemifreeTuples k) _ (oneTuple S (M.baseChange φ.hom))
      (oneTuple T (M.baseChange ψ.hom)) :=
  InducedCategory.homMk
    { algHom := f
      indexHom := 𝟙 _
      maps := fun a => MultilinearMap.ofSemilinear f.hom
        (fun _ : Fin 1 => (M.baseChange φ.hom).toDGModule) a (ModuleTuple.fibre_id a)
        (M.baseChange ψ.hom).toDGModule (M.baseChangeMap φ.hom ψ.hom f.hom)
        (fun h => M.baseChangeMap_mem f.hom h) (fun r v => M.baseChangeMap_smul f.hom r v)
        (fun v => M.baseChangeMap_d f.hom (congrArg InducedCategory.Hom.hom hf) v) }

/-- The same map at one level of the forms. -/
def changeLevelHom (d : SimplexCategoryᵒᵖ) :
    (oneTuple S (M.baseChange φ.hom)).level d ⟶ (oneTuple T (M.baseChange ψ.hom)).level d where
  algHom := formsMap f d
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear (formsMap f d).hom
    ((oneTuple S (M.baseChange φ.hom)).level d).obj a (ModuleTuple.fibre_id a)
    (((oneTuple T (M.baseChange ψ.hom)).level d).obj a) (levelPush M φ ψ f d)
    (fun h => levelPush_mem f h) (fun r v => levelPush_smul f r v) (fun v => levelPush_d f hf v)

/-- The extension to the levels is pushing. -/
theorem tupleExtension_changeTupleHom (d : SimplexCategoryᵒᵖ) :
    tupleExtension (changeTupleHom f hf M).hom d = changeLevelHom f hf M d := by
  refine SemifreeTuple.hom_ext_constants (tupleExtension_algHom _ d)
    (tupleExtension_indexHom _ d) ?_
  refine (constants_tupleExtension _ d).trans (ModuleTuple.Hom.ext ?_ rfl fun a x => ?_)
  · exact (constIncl_formsMap f d).symm
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps
    (X := oneTuple S (M.baseChange φ.hom)) (changeLevelHom f hf M d) a x).symm
  show ((crossing _ _ _).negOnePow : ℤ) •
      (M.baseChange ψ.hom).toBaseChange ((constIncl T.1).app d).hom
        (M.baseChangeMap φ.hom ψ.hom f.hom (x a).val) =
    levelPush M φ ψ f d
      ((M.baseChange φ.hom).toBaseChange ((constIncl S.1).app d).hom (x a).val)
  rw [show crossing (changeTupleHom f hf M).hom.indexHom _ _ = 0 from
    Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  refine Finsupp.ext fun i => ?_
  exact (congrArg (fun χ : S.1 ⟶ (tensorForms T.1).obj d =>
    χ.hom.toAlgHom ((show M.basis →₀ _ from (x a).val) i)) (constIncl_formsMap f d)).symm

variable {M N} in
/-- Pushed maps commute with the maps of tuples. -/
theorem changeLevelHom_ofLevelHom {d : SimplexCategoryᵒᵖ}
    (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d) :
    changeLevelHom f hf M d ≫ ofLevelHom (pushLevelHom f hf g) =
      ofLevelHom g ≫ changeLevelHom f hf N d := by
  refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    rfl fun a z => ?_
  show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
    (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _
  refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
  exact pushLevelHom_levelPush f hf g (z a).val

end Levels

section Simplices

variable (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) (M N : SemifreeModule R.1.obj)

/-- The maps between two modules over one algebra, among the maps of tuples. -/
def moduleSimplices :
    (mapSpace M N ⋙ forget AddCommGrpCat.{u} : SSet.{u}) ⟶
      sHom (C := (moduleTuples k).Obj) (oneTuple R M) (oneTuple R N) :=
  (mapSpaceIso (R := R) M N).inv ≫ (semifreeModulesIncl R).map M N

/-- The algebra part of such a simplex is constant at the identity. -/
theorem moduleSimplices_algHom {d : SimplexCategoryᵒᵖ} (g : LevelHom M N d)
    (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) :
    (((moduleSimplices R M N).app d g).1.app n θ).algHom = 𝟙 _ :=
  ((((mapSpaceIso (R := R) M N).inv.app d g)).2 n θ).1

/-- The value of such a simplex. -/
theorem moduleSimplices_value {d : SimplexCategoryᵒᵖ} (g : LevelHom M N d) :
    ((moduleSimplices R M N).app d g).1.app d (𝟙 d) = ofLevelHom g :=
  (ofLevelHom_toMapSimplex _).symm.trans (congrArg ofLevelHom
    (congr($((mapSpaceIso (R := R) M N).inv_hom_id_app d) g)))

end Simplices

variable {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  (φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _)
  (M N : SemifreeModule R.obj)

/-- The structure maps commute with the maps of the family. -/
theorem app_comp_map {i j : J} (g : i ⟶ j) : φ.app i ≫ (A.map g).hom = φ.app j :=
  (φ.naturality g).symm.trans (Category.id_comp _)

/-- The base change of a module to the algebra at an object. -/
abbrev moduleAt (j : J) : SemifreeModule (A.obj j).1.obj :=
  M.baseChange (φ.app j).hom

/-- The base changes of a module along the family. -/
def strictFamily : J ⥤ SemifreeTuples k where
  obj j := oneTuple (A.obj j) (moduleAt φ M j)
  map g := changeTupleHom (A.map g).hom (app_comp_map φ g) M
  map_id j := by
    have h : (A.map (𝟙 j)).hom = 𝟙 (A.obj j).1 := congrArg InducedCategory.Hom.hom (A.map_id j)
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext h rfl fun a x => Finsupp.ext fun i => ?_)
    exact congrArg (fun f : (A.obj j).1 ⟶ (A.obj j).1 =>
      f.hom.toAlgHom ((show M.basis →₀ _ from (x a).val) i)) h
  map_comp {i j l} g g' := by
    have h : (A.map (g ≫ g')).hom = (A.map g).hom ≫ (A.map g').hom :=
      congrArg InducedCategory.Hom.hom (A.map_comp g g')
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext h (Category.comp_id _).symm fun a x => ?_)
    refine Eq.symm ?_
    change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ = _
    rw [Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    · exact Finsupp.ext fun m => (congrArg (fun f : (A.obj i).1 ⟶ (A.obj l).1 =>
        f.hom.toAlgHom ((show M.basis →₀ _ from (x a).val) m)) h).symm
    · rintro b - c - ⟨hbc, s, s', hs, hs', h⟩
      obtain rfl : b = s := Option.some_injective _ hs
      obtain rfl : c = s' := Option.some_injective _ hs'
      exact lt_asymm hbc h

/-- The base changes, as a map to the family of modules. -/
def strictSection : nerve J ⟶ moduleFamily k :=
  CoherentNerve.nerveToCoherent (strictFamily φ M ⋙ tupleConstantForms k)

/-- The simplicial groups of maps between the base changes. -/
def valueSpaces : J ⥤ SimplicialObject AddCommGrpCat.{u} where
  obj j := mapSpace (moduleAt φ M j) (moduleAt φ N j)
  map g := pushMapSpace M N (A.map g).hom (app_comp_map φ g)
  map_id j := by
    ext d x : 4
    refine Eq.trans ?_ (pushLevelHom_id x)
    show pushLevelHom (A.map (𝟙 j)).hom (app_comp_map φ (𝟙 j)) x = _
    congr 1
    exact congrArg InducedCategory.Hom.hom (A.map_id j)
  map_comp {i j l} g g' := by
    ext d x : 4
    refine Eq.trans ?_ (pushLevelHom_comp (A.map g).hom (A.map g').hom (app_comp_map φ g')
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (A.map g').hom) (app_comp_map φ g)).trans
        (app_comp_map φ g'))) (app_comp_map φ g) x)
    show pushLevelHom (A.map (g ≫ g')).hom (app_comp_map φ (g ≫ g')) x = _
    congr 1
    exact congrArg InducedCategory.Hom.hom (A.map_comp g g')

/-- The simplicial sets of maps, one universe up. -/
def valueDiagram : J ⥤ SSet.{u + 1} :=
  valueSpaces φ M N ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget AddCommGrpCat.{u}) ⋙
      SSet.uliftFunctor.{u + 1, u}

/-- **The maps between the base changes are strict arrows between the two functors.** -/
def valueArrows : CoherentNerve.StrictArrows (strictFamily φ M ⋙ tupleConstantForms k)
    (strictFamily φ N ⋙ tupleConstantForms k) (valueDiagram φ M N) where
  app i := SSet.uliftFunctor.{u + 1, u}.map
    (moduleSimplices (A.obj i) (moduleAt φ M i) (moduleAt φ N i))
  natural {i j} g d x := by
    let f := (A.map g).hom
    let y : LevelHom (moduleAt φ M i) (moduleAt φ N i) d := x.down
    refine Subtype.ext (tupleSimplex_ext (Functor.functorHom_ext fun n θ => ?_) ?_)
    · show (tupleExtension ((strictFamily φ M).map g).hom n).algHom ≫
          (((moduleSimplices (A.obj j) _ _).app d (pushLevelHom f (app_comp_map φ g) y)).1.app
            n θ).algHom =
        (((moduleSimplices (A.obj i) _ _).app d y).1.app n θ).algHom ≫
          (tupleExtension ((strictFamily φ N).map g).hom n).algHom
      exact ((congrArg ((tupleExtension ((strictFamily φ M).map g).hom n).algHom ≫ ·)
        (moduleSimplices_algHom (A.obj j) _ _ (pushLevelHom f (app_comp_map φ g) y) n θ)).trans
          ((Category.comp_id _).trans ((tupleExtension_algHom _ n).trans
            (tupleExtension_algHom ((strictFamily φ N).map g).hom n).symm))).trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ (tupleExtension ((strictFamily φ N).map g).hom n).algHom)
              (moduleSimplices_algHom (A.obj i) _ _ y n θ)).symm)
    · show tupleExtension (changeTupleHom f (app_comp_map φ g) M).hom d ≫
          ((moduleSimplices (A.obj j) _ _).app d (pushLevelHom f (app_comp_map φ g) y)).1.app d
            (𝟙 d) =
        ((moduleSimplices (A.obj i) _ _).app d y).1.app d (𝟙 d) ≫
          tupleExtension (changeTupleHom f (app_comp_map φ g) N).hom d
      rw [tupleExtension_changeTupleHom, tupleExtension_changeTupleHom]
      refine (congrArg (changeLevelHom f _ M d ≫ ·) (moduleSimplices_value _ _ _ _)).trans ?_
      exact (changeLevelHom_ofLevelHom f (app_comp_map φ g) y).trans
        (congrArg (· ≫ changeLevelHom f _ N d) (moduleSimplices_value _ _ _ _)).symm

end DerivedGeometry.StrictModels
