import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.ModulePairs.Basic

/-!
# Polynomial forms with values in a pair

The polynomial forms on the simplices with values in a semifree algebra with a semifree module are a
simplicial object of commutative dg algebras with a module, functorial in the pair.  A map out of
the forms on a simplex is known on constants and on the algebra.

## Main definitions

* `DerivedGeometry.SemifreePair.formsFunctor k`: the forms, with the constants
  `DerivedGeometry.SemifreePair.toForms k`;
* `DerivedGeometry.SemifreePair.extendLevel`: the extension of a map of pairs to the forms.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] (X : SemifreePair k) {m m' : SimplexCategoryᵒᵖ}

/-- The forms on a simplex with values in a pair. -/
noncomputable def level (m : SimplexCategoryᵒᵖ) : ModulePair k :=
  ⟨(tensorForms X.alg.1).obj m, (DGModule.levelMod X.module m).toDGModule⟩

/-- The constants in the forms on a simplex with values in a pair. -/
noncomputable def toLevel (m : SimplexCategoryᵒᵖ) : (ModulePair.ofSemifree k).obj X ⟶ X.level m :=
  DGModuleOver.homMk (X := ⟨X.alg.1.obj, X.module.toDGModule⟩) (Y := (X.level m).toOver)
    ((constIncl X.alg.1).app m).hom (X.module.toBaseChange ((constIncl X.alg.1).app m).hom)
    (fun r u => X.module.toBaseChange_smul _ r u) (fun h => X.module.toBaseChange_mem _ h)
    (fun u => X.module.toBaseChange_d _ u)

variable {X}

/-- Maps out of the forms on a simplex with the same map of algebras that agree on constants are
equal. -/
theorem level_hom_ext {P : ModulePair k} {F G : X.level m ⟶ P}
    (h : ModulePair.algMap F = ModulePair.algMap G) (h' : X.toLevel m ≫ F = X.toLevel m ≫ G) :
    F = G := by
  let c := ((constIncl X.alg.1).app m).hom
  have key (i : X.module.basis) :
      DGModuleOver.Hom.apply F (X.module.toBaseChange c (X.module.gen i).val) =
        DGModuleOver.Hom.apply G (X.module.toBaseChange c (X.module.gen i).val) :=
    congrArg (fun f : (ModulePair.ofSemifree k).obj X ⟶ P =>
      DGModuleOver.Hom.apply f (X.module.gen i).val) h'
  refine DGModuleOver.hom_ext_gen (M := DGModule.levelMod X.module m) (Y := P.toOver)
    (congrArg (fun f => f.hom) h) fun i => ?_
  have e := X.module.toBaseChange_gen c i
  exact (congrArg (DGModuleOver.Hom.apply F) e).symm.trans
    ((key i).trans (congrArg (DGModuleOver.Hom.apply G) e))

section Extend

variable {P : ModulePair k} (φ : (tensorForms X.alg.1).obj m ⟶ P.alg)
  (v : (ModulePair.ofSemifree k).obj X ⟶ P)
  (h : (constIncl X.alg.1).app m ≫ φ = ModulePair.algMap v)

/-- A map of pairs, as a map to the module over the forms. -/
noncomputable def toRestricted : X.module.toDGModule ⟶
    (P.module.restrictScalars φ.hom).restrictScalars ((constIncl X.alg.1).app m).hom where
  toLinearMap :=
    { toFun := fun x => DGModuleOver.Hom.apply v x
      map_add' := DGModuleOver.Hom.apply_add v
      map_smul' := fun a x => (DGModuleOver.Hom.apply_smul v a x).trans
        (congrArg (fun f : X.alg.1 ⟶ P.alg => f.hom.toAlgHom a •
          (show P.module.carrier from DGModuleOver.Hom.apply v x)) h.symm) }
  map_mem := fun h => DGModuleOver.Hom.apply_mem v h
  map_d := DGModuleOver.Hom.apply_d v

/-- A map of pairs extends to the forms along an extension of its map of algebras. -/
noncomputable def extendLevel : X.level m ⟶ P :=
  show DGModuleOver.Hom (X.level m).toOver P.toOver from
  ⟨φ.hom, DGModule.baseChangeLift ((constIncl X.alg.1).app m).hom (toRestricted φ v h)⟩

@[reassoc]
theorem toLevel_extendLevel : X.toLevel m ≫ extendLevel φ v h = v :=
  DGModuleOver.hom_ext (congrArg (fun f => f.hom) h) fun x =>
    congrArg (fun f => f.toLinearMap x)
      (DGModule.toBaseChangeHom_baseChangeLift _ (toRestricted φ v h))

end Extend

variable (X)

/-- The restriction of the forms with values in a pair along a map of simplices. -/
noncomputable def levelMap (θ : m ⟶ m') : X.level m ⟶ X.level m' :=
  DGModuleOver.homMk (X := (X.level m).toOver) (Y := (X.level m').toOver)
    (DGModule.levelAlgMap X.alg.1 θ) (DGModule.restrictLevel θ X.module)
    (fun r u => SemifreeModule.baseChangeMap_smul _ _ r u)
    (fun h => SemifreeModule.baseChangeMap_mem _ _ h)
    (fun u => SemifreeModule.baseChangeMap_d _ _ (DGModule.constIncl_levelAlgMap θ) u)

@[reassoc]
theorem toLevel_levelMap (θ : m ⟶ m') : X.toLevel m ≫ X.levelMap θ = X.toLevel m' := by
  refine DGModuleOver.hom_ext (DGModule.constIncl_levelAlgMap θ) fun x => ?_
  exact DGModule.restrictLevel_toBaseChange θ x

/-- The forms with values in a pair, on all simplices. -/
noncomputable def forms : SimplicialObject (ModulePair k) where
  obj := X.level
  map := X.levelMap
  map_id m := level_hom_ext ((tensorForms X.alg.1).map_id m)
    ((X.toLevel_levelMap (𝟙 m)).trans (Category.comp_id _).symm)
  map_comp θ θ' := level_hom_ext ((tensorForms X.alg.1).map_comp θ θ') (by
    rw [toLevel_levelMap, toLevel_levelMap_assoc, toLevel_levelMap])

variable {X} {Y Z : SemifreePair k}

/-- The map of forms on a simplex given by a map of pairs. -/
noncomputable def levelHom (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) : X.level m ⟶ Y.level m :=
  extendLevel (formsMap (algMap f) m) ((ModulePair.ofSemifree k).map f ≫ Y.toLevel m)
    (constIncl_formsMap (algMap f) m)

@[reassoc]
theorem toLevel_levelHom (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) :
    X.toLevel m ≫ levelHom f m = (ModulePair.ofSemifree k).map f ≫ Y.toLevel m :=
  toLevel_extendLevel _ _ _

variable (k) in
/-- The forms with values in pairs, as a functor. -/
noncomputable def formsFunctor : SemifreePair k ⥤ SimplicialObject (ModulePair k) where
  obj X := X.forms
  map {X Y} f :=
    { app := levelHom f
      naturality := fun m m' θ => level_hom_ext (formsMap_naturality (algMap f) θ) (by
        refine (X.toLevel_levelMap_assoc θ _).trans ((toLevel_levelHom f m').trans ?_)
        refine Eq.trans ?_ (toLevel_levelHom_assoc f m _).symm
        exact congrArg (_ ≫ ·) (Y.toLevel_levelMap θ).symm) }
  map_id X := NatTrans.ext (funext fun m => level_hom_ext (formsMap_id X.alg m)
    ((toLevel_levelHom (𝟙 X) m).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))
  map_comp f g := NatTrans.ext (funext fun m =>
    level_hom_ext (formsMap_comp (algMap f) (algMap g) m) (by
      refine (toLevel_levelHom (f ≫ g) m).trans (Eq.trans ?_ (toLevel_levelHom_assoc f m _).symm)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (toLevel_levelHom g m).symm)))

variable (k) in
/-- The constants in the forms with values in pairs. -/
noncomputable def toForms :
    ModulePair.ofSemifree k ⋙ SimplicialObject.const (ModulePair k) ⟶ formsFunctor k where
  app X :=
    { app := X.toLevel
      naturality := fun _ _ θ => (Category.id_comp _).trans (X.toLevel_levelMap θ).symm }
  naturality _ _ f := NatTrans.ext (funext fun m => (toLevel_levelHom f m).symm)

end DerivedGeometry.SemifreePair
