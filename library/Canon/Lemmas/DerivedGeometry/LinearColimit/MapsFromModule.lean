import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramEquivalence
import Canon.Lemmas.DerivedGeometry.LinearColimit.ModuleDiagram
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv

/-!
# Maps out of a module in degree zero

For a module `U` with basis indexed by `ι`, the simplices of maps out of its complex to `N` are
the families over `ι` of cycles of degree zero of the forms with values in `N`. For `N` the
complex of a module these are, up to weak equivalence, the families of elements.

* `DerivedGeometry.moduleValue` and `DerivedGeometry.mapsOfValues`: the values at the basis.
* `DerivedGeometry.moduleConstants X`, with `DerivedGeometry.isMooreEquivalence_moduleConstants`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject SimplicialCategory

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelHom toLevel levelModule)

variable {k : Type u} [Field k]

/-- The elements of a module, as cycles of degree zero of the forms with values in its complex. -/
def moduleConstants (X : ModuleCat.{u} k) :
    (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of X) ⟶
      levelCyclesGroup (moduleComplex X) where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun v : X => (⟨toLevel (moduleComplex X) d (moduleToCoords X v),
      DGModule.toLevel_mem (mem_moduleComplex_zero X _),
      (DGModule.toLevel_d _).symm.trans ((congrArg _ (moduleComplex_d X _)).trans (map_zero _))⟩ :
        (levelModule (moduleComplex X) d).cycles 0))
    fun v w => Subtype.ext ((congrArg _ (map_add (moduleToCoords X) v w)).trans (map_add _ _ _)))
  naturality _ _ θ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ => Subtype.ext
    (DGModule.restrictLevel_toLevel θ _).symm

/-- In the complex of a module only the elements have classes. -/
theorem isMooreEquivalence_moduleConstants [Algebra ℚ k] (X : ModuleCat.{u} k) :
    IsMooreEquivalence (moduleConstants X) where
  injective n a ha h := by
    cases n with
    | succ m =>
      obtain rfl : a = 0 := ha 0
      exact IsMooreNull.zero
    | zero =>
      let a' : X := a
      obtain ⟨v, hv, hvf, hdv⟩ := exists_faceless_of_isMooreNull (moduleComplex X) h
      obtain ⟨w, -, hw⟩ := exists_primitive_of_topWhitney (moduleComplex X) 0 (l := 0)
        (z := moduleToCoords X a') (mem_moduleComplex_zero X _) (moduleComplex_d X _)
        (v := v) (by simpa using hv) hvf
        (hdv.trans (by rw [topWhitney_zero]; exact (formTimes_one (moduleComplex X) _).symm))
      have e : a' = 0 := (moduleOfCoords_toCoords X a').symm.trans
        ((congrArg (moduleOfCoords X) (hw.symm.trans (moduleComplex_d X w))).trans (map_zero _))
      exact (show a = 0 from e) ▸ IsMooreNull.zero
  surjective n g hg := by
    let g' : (levelModule (moduleComplex X) (op ⦋n⦌)).cycles 0 := g
    obtain ⟨z, hz, -, v, hv, hvf, e⟩ := exists_topWhitney_add_boundary (moduleComplex X) n
      ((hasNoFaces_levelCyclesGroup_iff _ g').1 hg) g'.2.1 g'.2.2
    cases n with
    | zero =>
      refine ⟨moduleOfCoords X z, trivial,
        isMooreNull_of_eq_d (moduleComplex X) (by simpa using hv) hvf ?_⟩
      show g'.1 - ((moduleConstants X).app (op ⦋0⦌) (moduleOfCoords X z)).1 = _
      refine sub_eq_iff_eq_add'.2 (e.trans (congrArg (· + _) ?_))
      refine Eq.trans ?_ (congrArg (toLevel (moduleComplex X) (op ⦋0⦌))
        (moduleToCoords_ofCoords X z)).symm
      rw [topWhitney_zero]
      exact formTimes_one (moduleComplex X) z
    | succ m =>
      obtain rfl : z = 0 := eq_zero_of_mem_moduleComplex (n := (0 : ℤ) + (m + 1 : ℕ))
        (by omega) hz
      refine ⟨0, fun _ => rfl, isMooreNull_of_eq_d (moduleComplex X) (by simpa using hv) hvf ?_⟩
      show g'.1 - ((moduleConstants X).app _ 0).1 = _
      rw [map_zero]
      exact (sub_zero g'.1).trans (e.trans ((congrArg (· + _) (map_zero _)).trans (zero_add _)))

variable {U : ModuleCat.{u} k} {ι : Type} (e : Module.Free.ChooseBasisIndex k U ≃ ι)
  (N : (semifreeModules (groundSemifree k)).Obj)

/-- The complex of a module, in the simplicial category of semifree modules. -/
abbrev moduleSource (U : ModuleCat.{u} k) : (semifreeModules (groundSemifree k)).Obj :=
  (discreteModuleObjects k).obj U

/-- The value of a simplex of maps at a member of the basis. -/
def moduleValue {d : SimplexCategoryᵒᵖ} (F : (sHom (moduleSource U) N).obj d) (i : ι) :
    (levelModule (show SemifreeModule (groundAlgebra k).obj from N) d).cycles 0 :=
  ⟨(toMapSimplex F).toLinearMap ((levelMod (moduleComplex U) d).gen (e.symm i)).val,
    (toMapSimplex F).map_mem ((levelMod (moduleComplex U) d).gen_mem (e.symm i)),
    ((toMapSimplex F).map_d _).symm.trans ((congrArg _ ((congrArg _
      (DGModule.toLevel_gen (M := moduleComplex U) (d := d) (e.symm i)).symm).trans
        ((DGModule.toLevel_d _).symm.trans
          ((congrArg _ (moduleComplex_d U _)).trans (map_zero _))))).trans (map_zero _))⟩

/-- The values restrict with the simplices of maps. -/
theorem moduleValue_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (F : (sHom (moduleSource U) N).obj d) (i : ι) :
    (moduleValue e N ((sHom (moduleSource U) N).map θ F) i).1 =
      DGModule.restrictLevel θ (show SemifreeModule (groundAlgebra k).obj from N)
        (moduleValue e N F i).1 :=
  (congrArg (fun g : LevelHom (moduleComplex U) N d' => g.toLinearMap
      ((levelMod (moduleComplex U) d').gen (e.symm i)).val) (toMapSimplex_map θ F)).trans
    (DGModule.pullbackMap_gen θ (toMapSimplex F) (e.symm i))

/-- The simplex of maps with given values at the basis. -/
def mapOfValues {d : SimplexCategoryᵒᵖ}
    (v : ι → (levelModule (show SemifreeModule (groundAlgebra k).obj from N) d).cycles 0) :
    (sHom (moduleSource U) N).obj d :=
  simplexOfLevelHom (M := moduleSource U)
    ((levelMod (moduleComplex U) d).lift (fun b => (v (e b)).1) (fun b => (v (e b)).2.1)
      fun b => (v (e b)).2.2.trans (Eq.symm ((congrArg _ (Finsupp.ext fun _ =>
        map_zero ((constIncl (groundAlgebra k)).app d).hom.toAlgHom)).trans (map_zero _))))

theorem moduleValue_mapOfValues {d : SimplexCategoryᵒᵖ}
    (v : ι → (levelModule (show SemifreeModule (groundAlgebra k).obj from N) d).cycles 0) (i : ι) :
    moduleValue e N (mapOfValues e N v) i = v i := by
  refine Subtype.ext ?_
  refine (congrArg (fun g : LevelHom (moduleComplex U) N d => g.toLinearMap
    ((levelMod (moduleComplex U) d).gen (e.symm i)).val)
    (toMapSimplex_simplexOfLevelHom _)).trans ?_
  refine ((levelMod (moduleComplex U) d).lift_gen _ _ _ (e.symm i)).trans ?_
  exact congrArg (fun j => (v j).1) (e.apply_symm_apply i)

theorem moduleValue_injective {d : SimplexCategoryᵒᵖ} {F G : (sHom (moduleSource U) N).obj d}
    (h : ∀ i, moduleValue e N F i = moduleValue e N G i) : F = G :=
  toMapSimplex_injective ((levelMod (moduleComplex U) d).hom_ext fun b => by
    obtain ⟨i, rfl⟩ := e.symm.surjective b
    exact congrArg Subtype.val (h i))

/-- The simplices of maps with given values, as a map of simplicial sets. -/
def mapsOfValues :
    (powerGroup (levelCyclesGroup (show SemifreeModule (groundAlgebra k).obj from N)) ι ⋙
      forget AddCommGrpCat.{u} : SSet.{u}) ⟶ sHom (moduleSource U) N where
  app _ := ↾fun v => mapOfValues e N v
  naturality d d' θ := by
    ext v
    refine moduleValue_injective e N fun i => (moduleValue_mapOfValues e N _ i).trans ?_
    refine Subtype.ext (Eq.trans ?_ (moduleValue_map e N θ (mapOfValues e N v) i).symm)
    exact congrArg (fun y : (levelModule (show SemifreeModule (groundAlgebra k).obj from N) d
      ).cycles 0 => DGModule.restrictLevel θ (show SemifreeModule (groundAlgebra k).obj from N) y.1)
      (moduleValue_mapOfValues e N v i).symm

theorem moduleValue_mapsOfValues {d : SimplexCategoryᵒᵖ}
    (v : ι → (levelModule (show SemifreeModule (groundAlgebra k).obj from N) d).cycles 0) (i : ι) :
    moduleValue e N ((mapsOfValues e N).app d v) i = v i :=
  moduleValue_mapOfValues e N v i

/-- Simplices of maps are the families of cycles at the basis. -/
instance isIso_mapsOfValues : IsIso (mapsOfValues e N) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  exact Function.bijective_iff_has_inverse.2 ⟨fun F => moduleValue e N F,
    fun v => funext fun i => moduleValue_mapsOfValues e N v i,
    fun F => moduleValue_injective e N fun i => moduleValue_mapsOfValues e N _ i⟩

variable {N}

/-- The values of a composite. -/
theorem moduleValue_sComp {P : (semifreeModules (groundSemifree k)).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom (moduleSource U) N).obj d) (G : (sHom N P).obj d) (i : ι) :
    (moduleValue e P (CoherentNerve.sComp F G) i).1 =
      (toMapSimplex G).toLinearMap (moduleValue e N F i).1 :=
  congrArg (fun g : LevelHom (moduleComplex U) P d => g.toLinearMap
    ((levelMod (moduleComplex U) d).gen (e.symm i)).val) (toMapSimplex_sComp F G)

end DerivedGeometry
