import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Homology in degree zero of the infinity-category of modules

A simplex of maps between semifree modules over `R` has the same action on `H₀` at both ends, so
`H₀` is a map of simplicial sets from the modules over `R` to the nerve of the category of modules
over `H₀(R)`.

## Main definitions and results

* `DerivedGeometry.moduleHomologyFunctor R` and `DerivedGeometry.moduleHomology R`;
* `DerivedGeometry.moduleHomology_chainMapEdge`: the value at the edge of a chain map.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The map of modules at a vertex of a mapping object. -/
noncomputable def strictHom {M N : (semifreeModules R).Obj} (F : (sHom M N) _⦋0⦌) :
    SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj) :=
  (Equiv.ofBijective _ levelHom_bijective_zero).symm (toMapSimplex F)

theorem levelHom_strictHom {M N : (semifreeModules R).Obj} (F : (sHom M N) _⦋0⦌) :
    levelHom (strictHom F) (op ⦋0⦌) = toMapSimplex F :=
  (Equiv.ofBijective _ levelHom_bijective_zero).apply_symm_apply _

theorem strictHom_eq {M N : (semifreeModules R).Obj} {F : (sHom M N) _⦋0⦌}
    {g : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)}
    (h : toMapSimplex F = levelHom g (op ⦋0⦌)) : strictHom F = g :=
  levelHom_bijective_zero.1 ((levelHom_strictHom F).trans h)

variable (R)

/-- `H₀`, on the semifree modules and their maps. -/
noncomputable def moduleHomologyFunctor :
    (semifreeModules R).Obj ⥤ ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) where
  obj M := ModuleCat.of _ ((SemifreeModule.toDGModule (M : SemifreeModule R.1.obj)).homology 0)
  map {M N} f := ModuleCat.ofHom (homologyMap (strictHom (homEquiv' M N f)))
  map_id M := by
    refine ModuleCat.hom_ext ?_
    refine (congrArg homologyMap (strictHom_eq (g := 𝟙 _) ?_)).trans homologyMap_id
    rw [CoherentNerve.homEquiv'_id]
    exact toMapSimplex_sId.trans levelHom_id.symm
  map_comp {M N P} f g := by
    refine ModuleCat.hom_ext ?_
    refine (congrArg homologyMap
      (strictHom_eq (g := strictHom (homEquiv' M N f) ≫ strictHom (homEquiv' N P g)) ?_)).trans
        (homologyMap_comp _ _)
    rw [CoherentNerve.homEquiv'_comp]
    exact (toMapSimplex_sComp (homEquiv' M N f) (homEquiv' N P g)).trans
      ((congrArg₂ (· ≫ ·) (levelHom_strictHom _).symm (levelHom_strictHom _).symm).trans
        (levelHom_comp _ _).symm)

variable [Algebra ℚ k]

/-- Maps joined by an edge of the mapping object act alike on `H₀`. -/
theorem isConstantOnEdges_moduleHomologyFunctor :
    CoherentNerve.IsConstantOnEdges (moduleHomologyFunctor R) := fun M N e => by
  refine ModuleCat.hom_ext ?_
  refine homologyMap_eq_of_edge (toMapSimplex e) ?_ ?_
  · rw [levelHom_strictHom, Equiv.apply_symm_apply]
    exact (toMapSimplex_map (SimplexCategory.δ (1 : Fin 2)).op e).symm
  · rw [levelHom_strictHom, Equiv.apply_symm_apply]
    exact (toMapSimplex_map (SimplexCategory.δ (0 : Fin 2)).op e).symm

/-- `H₀`, on the infinity-category of modules over `R`. -/
noncomputable def moduleHomology :
    moduleCategory R ⟶ nerve (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) :=
  (moduleNerveIso R).inv ≫
    { app := fun d => ↾fun S => CoherentNerve.toNerveApp
        (isConstantOnEdges_moduleHomologyFunctor R) d.unop.len S
      naturality := fun d d' g => by
        ext S
        exact CoherentNerve.toNerveApp_naturality _ g.unop S }

variable {R} {P Q : SemifreeModule R.1.obj}

/-- A cycle of maps of degree zero, as a map of modules. -/
noncomputable def homOfCycle (g : homCycles P.toDGModule Q.toDGModule 0) :
    P.toDGModule ⟶ Q.toDGModule where
  toLinearMap :=
    { g.1 with map_smul' := gradedHom_zero_smul g.2.1 }
  map_mem h := by simpa using g.2.1.1 h
  map_d x := (d_apply_of_mem_homCycles g.2 x).symm

omit [Algebra ℚ k] in
/-- The action on `H₀` of a cycle of maps is that of its map of modules. -/
theorem homologyMap_homOfCycle (g : homCycles P.toDGModule Q.toDGModule 0) :
    homologyMap (homOfCycle g) = cycleHomologyMap g :=
  rfl

/-- The vertex of the mapping object that the extensions of a chain map give. -/
noncomputable def chainMapVertex (g : homCycles P.toDGModule Q.toDGModule 0) :
    (@sHom (semifreeModules R).Obj _ _ P Q) _⦋0⦌ :=
  ⟨(homEquiv' _ _ ((constantFormsFunctor R).map (chainMapHom g))).1, fun n _ =>
    ⟨levelExtension_algHom (chainMapHom g) n, levelExtension_indexHom (chainMapHom g) n⟩⟩

omit [Algebra ℚ k] in
theorem toMapSimplex_chainMapVertex (g : homCycles P.toDGModule Q.toDGModule 0) :
    toMapSimplex (chainMapVertex g) = levelHom (homOfCycle g) (op ⦋0⦌) := by
  refine ofLevelHom_injective ((ofLevelHom_toMapSimplex _).trans ?_)
  refine SemifreeTuple.hom_ext_constants (levelExtension_algHom (chainMapHom g) _)
    (levelExtension_indexHom (chainMapHom g) _) ?_
  refine (constants_levelExtension (chainMapHom g) (op ⦋0⦌)).trans ?_
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
    fun a x => ?_
  obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps (ofLevelHom _) (0 : Fin 1) x).symm
  change ((Koszul.crossing (𝟙 (FinPtd.of.{u} 1)) _ _).negOnePow : ℤ) •
    Q.toBaseChange ((constIncl R.1).app (op ⦋0⦌)).hom (g.1 (x (0 : Fin 1)).val) = _
  refine (congrArg (fun c : ℤ => ((c.negOnePow : ℤˣ) : ℤ) • _)
    (Koszul.crossing_id_eq_zero _ _)).trans ?_
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  exact (SemifreeModule.baseChangeHom_toBaseChange ((constIncl R.1).app (op ⦋0⦌)).hom
    (homOfCycle g) (x (0 : Fin 1)).val).symm

/-- The value of `H₀` at the edge of a chain map is its action on `H₀`. -/
theorem moduleHomology_chainMapEdge (g : homCycles P.toDGModule Q.toDGModule 0) :
    (moduleHomology R).app (op ⦋1⦌) (chainMapEdge g).edge =
      ComposableArrows.mk₁ (ModuleCat.ofHom (cycleHomologyMap g) :
        (moduleHomologyFunctor R).obj P ⟶ (moduleHomologyFunctor R).obj Q) := by
  let f : @Quiver.Hom (semifreeModules R).Obj _ P Q := (homEquiv' _ _).symm (chainMapVertex g)
  have h : (chainMapEdge g).edge = (toModuleCategory R).app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (semifreeModules R).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (C := (semifreeModules R).Obj) f)) := by
    refine Subtype.ext (Subtype.ext ?_)
    show _ = (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙
      ComposableArrows.mk₁ (C := (semifreeModules R).Obj) f)).comp SSet (semifreeModulesIncl R)
    rw [CoherentNerve.ofOrderFunctor_comp_enriched]
    refine congrArg CoherentNerve.ofOrderFunctor ?_
    refine congrArg (fun z : ComposableArrows (moduleTuples k).Obj 1 => CoherentNerve.down.{u} 1 ⋙ z)
      (?_ : ComposableArrows.mk₁ (chainMapHom g) ⋙ constantFormsFunctor R =
        ComposableArrows.mk₁ (C := (semifreeModules R).Obj) f ⋙
          CoherentNerve.underlying (C := (moduleTuples k).Obj) (semifreeModulesIncl R))
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans
      (Category.comp_id _)).symm)
    show (constantFormsFunctor R).map (chainMapHom g) =
      (CoherentNerve.underlying (C := (moduleTuples k).Obj) (semifreeModulesIncl R)).map f
    refine Eq.trans ?_ (CoherentNerve.underlying_map (semifreeModulesIncl R) f).symm
    refine ((homEquiv' _ _).symm_apply_apply _).symm.trans (congrArg _ (Subtype.ext ?_))
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]
  show CoherentNerve.toNerveApp (isConstantOnEdges_moduleHomologyFunctor R) 1
    ((inv (toModuleCategory R)).app (op ⦋1⦌) ((toModuleCategory R).app (op ⦋1⦌) _)) = _
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id]
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 (ComposableArrows.mk₁ (C := (semifreeModules R).Obj) f)).trans ?_
  refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans
    (Category.comp_id _)).symm)
  refine ModuleCat.hom_ext ?_
  show homologyMap (strictHom (homEquiv' _ _ f)) = _
  rw [Equiv.apply_symm_apply, strictHom_eq (toMapSimplex_chainMapVertex g)]
  rfl

end DerivedGeometry
