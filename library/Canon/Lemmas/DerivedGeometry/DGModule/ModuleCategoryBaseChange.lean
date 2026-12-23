import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeTransport
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.InfinityCat.CoherentAdjunction

/-!
# Base change between infinity-categories of modules

Along a map `φ : R → S` of semifree algebras base change carries the infinity-category of modules
over `R` to that over `S`.  On semifree modules and chain maps it is the base change of modules and
maps.

## Main definitions and results

* `DerivedGeometry.moduleCategoryBaseChange φ`: the map, with its homotopy to the inclusions
  `moduleCategoryIncl_baseChangeHomotopy`;
* `DerivedGeometry.moduleCategoryBaseChange_moduleObject`,
  `DerivedGeometry.mapHomotopyCategory_baseChange_moduleClass`: the values.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

open DGModule (levelHom homCycleOfHom)

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- Base change of modules, between the infinity-categories of modules. -/
def moduleCategoryBaseChange : moduleCategory R ⟶ moduleCategory S :=
  (moduleNerveIso R).inv ≫ CoherentNerve.mapOfEnriched (moduleBaseChange φ) ≫
    (moduleNerveIso S).hom

theorem toModuleCategory_comp_baseChange :
    toModuleCategory R ≫ moduleCategoryBaseChange φ =
      CoherentNerve.mapOfEnriched (moduleBaseChange φ) ≫ toModuleCategory S :=
  (moduleNerveIso R).hom_inv_id_assoc _

/-- The base change of a module. -/
theorem moduleCategoryBaseChange_moduleObject (M : SemifreeModule R.1.obj) :
    (moduleCategoryBaseChange φ).app (op ⦋0⦌) (moduleObject R M) =
      moduleObject S (M.baseChange φ.hom) := by
  rw [← toModuleCategory_vertexOf, ← toModuleCategory_vertexOf]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toModuleCategory_comp_baseChange φ) (op ⦋0⦌)) _).trans ?_
  exact congrArg ((toModuleCategory S).app _) (CoherentNerve.eq_vertexOf_obj _)

/-- The base change of a constant simplex of maps. -/
theorem baseChangeLevelHom_levelHom {M N : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) (d : SimplexCategoryᵒᵖ) :
    baseChangeLevelHom φ (levelHom g d) = levelHom (SemifreeModule.baseChangeHom φ.hom g) d := by
  refine (DGModule.levelMod (M.baseChange φ.hom) d).hom_ext fun j => ?_
  refine (baseChangeLevelHom_gen φ (levelHom g d) j).trans ?_
  have hL := SemifreeModule.baseChangeHom_gen ((constIncl R.1).app d).hom g j
  have hR := SemifreeModule.baseChangeHom_gen ((constIncl S.1).app d).hom
    (SemifreeModule.baseChangeHom φ.hom g) j
  have hB := SemifreeModule.baseChangeHom_gen φ.hom g j
  refine (congrArg (Finsupp.mapRange _ (map_zero _)) hL).trans (Eq.trans ?_
    (hR.trans (congrArg ((N.baseChange φ.hom).toBaseChange ((constIncl S.1).app d).hom) hB)).symm)
  refine Finsupp.ext fun l => ?_
  exact congrArg (fun t : R.1.obj ⟶ DGModule.levelAlg S.1 d =>
      t.toAlgHom ((show N.basis →₀ R.1.obj.carrier from g.toLinearMap (M.gen j).val) l))
    (IsOddCell.constIncl_levelCellMap (φ := φ) d).symm

/-- The base change of a strict map, as a morphism of the simplicial category. -/
theorem underlying_moduleBaseChange_map_moduleHom {M N : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) :
    (CoherentNerve.underlying (moduleBaseChange φ)).map
        (moduleHom (M := (M : (semifreeModules R).Obj)) (N := N) g) =
      moduleHom (M := ((M.baseChange φ.hom : SemifreeModule S.1.obj) : (semifreeModules S).Obj))
        (N := N.baseChange φ.hom) (SemifreeModule.baseChangeHom φ.hom g) := by
  refine (homEquiv' _ _).injective (toMapSimplex_injective ?_)
  refine (congrArg toMapSimplex ((congrArg (homEquiv' _ _)
    (CoherentNerve.underlying_map _ _)).trans (Equiv.apply_symm_apply _ _))).trans ?_
  refine (toMapSimplex_moduleBaseChange φ _).trans ?_
  refine Eq.trans ?_ ((congrArg toMapSimplex (Equiv.apply_symm_apply _ _)).trans
    (exists_vertex (SemifreeModule.baseChangeHom φ.hom g)).choose_spec).symm
  refine (congrArg (baseChangeLevelHom φ) ((congrArg toMapSimplex (Equiv.apply_symm_apply _ _)).trans
    (exists_vertex g).choose_spec)).trans ?_
  exact baseChangeLevelHom_levelHom φ g (op ⦋0⦌)

/-- The base change of the edge of a chain map. -/
theorem moduleCategoryBaseChange_chainMapEdge {M N : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) :
    (moduleCategoryBaseChange φ).app (op ⦋1⦌) (chainMapEdge (homCycleOfHom g)).edge =
      (chainMapEdge (homCycleOfHom (SemifreeModule.baseChangeHom φ.hom g))).edge := by
  rw [← toModuleCategory_edge, ← toModuleCategory_edge]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toModuleCategory_comp_baseChange φ) (op ⦋1⦌)) _).trans ?_
  refine congrArg ((toModuleCategory S).app _) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched (G := moduleBaseChange φ)) (op ⦋1⦌)) _).trans ?_
  exact congrArg ((CoherentNerve.ofNerve _).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((underlying_moduleBaseChange_map_moduleHom φ g).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The base change of the class of a map is the class of its base change. -/
theorem mapHomotopyCategory_baseChange_moduleClass {M N : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) :
    (Truncated.mapHomotopyCategory ((SSet.truncation 2).map (moduleCategoryBaseChange φ))).map
        (moduleClass g) =
      eqToHom (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M)) ≫
        moduleClass (SemifreeModule.baseChangeHom φ.hom g) ≫
          eqToHom (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ N)).symm := by
  have key : ∀ {X Y X' Y' : (moduleCategory S) _⦋0⦌} (e : SSet.Edge X Y) (e' : SSet.Edge X' Y')
      (hX : X = X') (hY : Y = Y'), e.edge = e'.edge →
      Truncated.HomotopyCategory.homMk e.toTruncated =
        eqToHom (congrArg SSet.hoObj hX) ≫ Truncated.HomotopyCategory.homMk e'.toTruncated ≫
          eqToHom (congrArg SSet.hoObj hY).symm := by
    rintro X Y _ _ e e' rfl rfl h
    obtain rfl : e = e' := SSet.Edge.ext h
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
  exact key ((chainMapEdge (homCycleOfHom g)).map (moduleCategoryBaseChange φ))
    (chainMapEdge (homCycleOfHom (SemifreeModule.baseChangeHom φ.hom g)))
    (moduleCategoryBaseChange_moduleObject φ M) (moduleCategoryBaseChange_moduleObject φ N)
    (moduleCategoryBaseChange_chainMapEdge φ g)

/-- The homotopy from modules to their base changes, on the infinity-category of modules. -/
theorem moduleCategoryIncl_baseChangeHomotopy :
    ι₀ ≫ (moduleNerveIso R).inv ▷ Δ[1] ≫ baseChangeHomotopy φ = moduleCategoryIncl R ∧
      ι₁ ≫ (moduleNerveIso R).inv ▷ Δ[1] ≫ baseChangeHomotopy φ =
        moduleCategoryBaseChange φ ≫ moduleCategoryIncl S := by
  refine ⟨?_, ?_⟩
  · rw [ι₀_comp_assoc]
    exact ((congrArg ((moduleNerveIso R).inv ≫ ·)
      (CoherentNerve.ι₀_comp_transformation _ (isNatural_baseChangeHom φ))).trans
        ((Iso.inv_comp_eq _).2 (toModuleCategory_incl R).symm))
  · rw [ι₁_comp_assoc, moduleCategoryBaseChange, Category.assoc, Category.assoc]
    refine congrArg ((moduleNerveIso R).inv ≫ ·) ?_
    exact (CoherentNerve.ι₁_comp_transformation _ (isNatural_baseChangeHom φ)).trans
      ((CoherentNerve.mapOfEnriched_comp _ _).trans
        (congrArg (CoherentNerve.mapOfEnriched (moduleBaseChange φ) ≫ ·)
          (toModuleCategory_incl S).symm))

end DerivedGeometry
