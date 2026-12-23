import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexes
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramCycle
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramPush
import Canon.Lemmas.InfinityCat.CoherentPointsCocone

/-!
# The cocone of the complex of a diagram of modules

Modules are semifree modules in degree zero. For a diagram of modules, the cycles of the elements
over a simplex are a simplex of maps from the module at the first vertex to the normalised
complex, naturally in the simplex, so give a strict cocone under the diagram.

* `DerivedGeometry.discreteModuleObjects k`: the modules in the simplicial category of semifree
  modules.
* `DerivedGeometry.cycleLabelling p W`: the labelling by the cycles, with its strict cocone
  `DerivedGeometry.diagramComplexCocone p W`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelAlg levelHom toLevel)

variable {k : Type u} [Field k]

section Modules

/-- A linear map, as a map of the complexes in degree zero. -/
def moduleCoordsHom {V V' : ModuleCat.{u} k} (f : V ⟶ V') :
    (moduleComplex V).toDGModule ⟶ (moduleComplex V').toDGModule :=
  (moduleComplex V).lift
    (fun b => moduleToCoords V' (f.hom (Module.Free.chooseBasis k V b)))
    (fun _ => mem_moduleComplex_zero V' _)
    (fun _ => (moduleComplex_d V' _).trans (map_zero _).symm)

theorem moduleCoordsHom_gen {V V' : ModuleCat.{u} k} (f : V ⟶ V')
    (b : Module.Free.ChooseBasisIndex k V) :
    (moduleCoordsHom f).toLinearMap ((moduleComplex V).gen b).val =
      moduleToCoords V' (f.hom (Module.Free.chooseBasis k V b)) :=
  (moduleComplex V).lift_gen _ _ _ b

theorem moduleCoordsHom_apply {V V' : ModuleCat.{u} k} (f : V ⟶ V')
    (x : (moduleComplex V).toDGModule.carrier) :
    (moduleCoordsHom f).toLinearMap x = moduleCoordsMap f x := by
  suffices h : (moduleCoordsHom f).toLinearMap.toAddMonoidHom = moduleCoordsMap f from
    DFunLike.congr_fun h x
  refine Finsupp.addHom_ext fun b c => ?_
  refine ((moduleComplex V).extend_single_apply (moduleComplex V').toDGModule _ b c).trans ?_
  refine Eq.trans ?_ (congrArg (fun v => moduleToCoords V' (f.hom v))
    ((Module.Free.chooseBasis k V).repr_symm_single (i := b) (c := c))).symm
  exact ((congrArg (Module.Free.chooseBasis k V').repr (map_smul f.hom (show k from c) _)).trans
    (map_smul (Module.Free.chooseBasis k V').repr (show k from c) _)).symm

variable (k)

/-- The complexes of modules, in degree zero. -/
def moduleInclusion : ModuleCat.{u} k ⥤ SemifreeModuleCat (groundAlgebra k).obj where
  obj V := moduleComplex V
  map f := InducedCategory.homMk (moduleCoordsHom f)
  map_id V := InducedCategory.hom_ext (SemifreeModule.hom_ext (M := moduleComplex V) fun b =>
    (moduleCoordsHom_apply _ _).trans (moduleToCoords_ofCoords V _))
  map_comp {U V V'} f g := InducedCategory.hom_ext (SemifreeModule.hom_ext (M := moduleComplex U)
    fun b => by
      refine (moduleCoordsHom_apply _ _).trans ?_
      refine Eq.trans ?_ ((moduleCoordsHom_apply g _).trans
        (congrArg (moduleCoordsMap g) (moduleCoordsHom_apply f _))).symm
      exact congrArg (fun v => moduleToCoords V' (g.hom v))
        (moduleOfCoords_toCoords V (f.hom (moduleOfCoords U _))).symm)

/-- The modules, in the simplicial category of semifree modules. -/
def discreteModuleObjects : ModuleCat.{u} k ⥤ (semifreeModules (groundSemifree k)).Obj :=
  moduleInclusion k ⋙ moduleFunctor (groundSemifree k)

end Modules

variable {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}} (p : K ⟶ nerve 𝔄)
  (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- A form times a multiple of an element. -/
theorem formTimes_smul {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (N : SemifreeModule R.obj) {d : SimplexCategoryᵒᵖ} (w : PolynomialForm k d.unop.len) (c : k)
    (x : N.basis →₀ R.obj.carrier) :
    formTimes N w (algebraMap k R.obj.carrier c • x) =
      (show (levelMod N d).toDGModule.carrier from algebraMap k (levelAlg R d).carrier c •
        (show (levelMod N d).toDGModule.carrier from formTimes N w x)) := by
  show formScalar R d w • toLevel N d
      (algebraMap k R.obj.carrier c • (show N.toDGModule.carrier from x)) =
    algebraMap k (levelAlg R d).carrier c • (formScalar R d w • toLevel N d x)
  rw [DGModule.toLevel_smul]
  refine (smul_smul _ _ _).trans (Eq.trans ?_ (smul_smul _ _ _).symm)
  refine congrArg (· • toLevel N d x) ?_
  exact (congrArg (formScalar R d w * ·) (((constIncl R).app d).hom.toAlgHom.commutes c)).trans
    (Algebra.commutes c (formScalar R d w)).symm

/-- A multiple of a generator, in the forms. -/
theorem toLevel_single {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (M : SemifreeModule R.obj) (d : SimplexCategoryᵒᵖ) (i : M.basis) (c : k) :
    toLevel M d (Finsupp.single i (algebraMap k R.obj.carrier c)) =
      algebraMap k (levelAlg R d).carrier c • ((levelMod M d).gen i).val := by
  have h : (Finsupp.single i (algebraMap k R.obj.carrier c) : M.toDGModule.carrier) =
      algebraMap k R.obj.carrier c • (M.gen i).val :=
    ((Finsupp.smul_single _ i _).trans (congrArg (Finsupp.single i) (mul_one _))).symm
  refine (congrArg (toLevel M d) h).trans ((DGModule.toLevel_smul _ _).trans ?_)
  exact congrArg₂ (· • ·) (((constIncl R).app d).hom.toAlgHom.commutes c)
    (DGModule.toLevel_gen (M := M) i)

/-- The cycle of a multiple of an element. -/
theorem diagramCycle_smul (d : SimplexCategoryᵒᵖ) (c : k) (a : DiagramBasis p W d →₀ k) :
    diagramCycle p W d (c • a) =
      (show (levelMod (diagramComplex p W) d).toDGModule.carrier from
        algebraMap k (levelAlg (groundAlgebra k) d).carrier c •
          (show (levelMod (diagramComplex p W) d).toDGModule.carrier from
            diagramCycle p W d a)) := by
  let S := DistribSMul.toAddMonoidHom (levelMod (diagramComplex p W) d).toDGModule.carrier
    (algebraMap k (levelAlg (groundAlgebra k) d).carrier c)
  rw [diagramCycle_eq_sum p W (Nat.lt_succ_self _), diagramCycle_eq_sum p W (Nat.lt_succ_self _)]
  refine Eq.trans ?_ (map_sum S _ _).symm
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cyclePart_apply, cyclePart_apply]
  refine Eq.trans ?_ (map_zsmul S _ _).symm
  refine congrArg (chainSign l • ·) ?_
  refine Eq.trans ?_ (map_sum S _ _).symm
  refine Finset.sum_congr rfl fun I _ => ?_
  refine Eq.trans (congrArg (formTimes (diagramComplex p W) _) ?_)
    (formTimes_smul (diagramComplex p W) _ c _)
  refine (congrArg (diagramComplexIncl p W l) ?_).trans (Finsupp.mapDomain_smul c _)
  exact map_smul (diagramProj p W l ∘ₗ diagramModuleMap p W _) c a

section Point

variable {d : SimplexCategoryᵒᵖ} (σ : K.obj d)

/-- The maps from the module at the first vertex by the cycles of the elements. -/
def cyclePointHom :
    LevelHom (moduleComplex ((firstModules p W).obj (K.elementsMk d σ))) (diagramComplex p W) d :=
  (levelMod (moduleComplex ((firstModules p W).obj (K.elementsMk d σ))) d).lift
    (fun b => diagramCycle p W d (Finsupp.single ⟨σ, b⟩ 1))
    (fun _ => diagramCycle_mem p W d _)
    (fun _ => (d_diagramCycle p W d _).trans <| Eq.symm <| (congrArg _ <| Finsupp.ext fun _ =>
      map_zero ((constIncl (groundAlgebra k)).app d).hom.toAlgHom).trans (map_zero _))

theorem cyclePointHom_gen
    (b : (levelMod (moduleComplex ((firstModules p W).obj (K.elementsMk d σ))) d).basis) :
    (cyclePointHom p W σ).toLinearMap
        ((levelMod (moduleComplex ((firstModules p W).obj (K.elementsMk d σ))) d).gen b).val =
      diagramCycle p W d (Finsupp.single ⟨σ, b⟩ 1) :=
  (levelMod (moduleComplex ((firstModules p W).obj (K.elementsMk d σ))) d).lift_gen _ _ _ b

theorem cyclePointHom_toLevel
    (v : ((firstModules p W).obj (K.elementsMk d σ) : ModuleCat.{u} k)) :
    (cyclePointHom p W σ).toLinearMap (toLevel (moduleComplex _) d (moduleToCoords _ v)) =
      diagramCycle p W d (diagramModuleIncl p W (K.elementsMk d σ) v) := by
  let E := (cyclePointHom p W σ).toLinearMap.toAddMonoidHom.comp
    (toLevel (moduleComplex ((firstModules p W).obj (K.elementsMk d σ))) d)
  let g : Module.Free.ChooseBasisIndex k ((firstModules p W).obj (K.elementsMk d σ)) →
      DiagramBasis p W d := fun b => ⟨σ, b⟩
  let F : (Module.Free.ChooseBasisIndex k ((firstModules p W).obj (K.elementsMk d σ)) →₀ k) →+ _ :=
    (diagramCycle p W d).comp (Finsupp.mapDomain.addMonoidHom g)
  suffices h : E = F from DFunLike.congr_fun h ((Module.Free.chooseBasis k _).repr v)
  refine Finsupp.addHom_ext fun b c => ?_
  refine (congrArg (fun y => (cyclePointHom p W σ).toLinearMap y)
    (toLevel_single (moduleComplex _) d b c)).trans ?_
  refine ((cyclePointHom p W σ).toLinearMap.map_smul _ _).trans ?_
  refine (congrArg (_ • ·) (cyclePointHom_gen p W σ b)).trans ?_
  refine (diagramCycle_smul p W d c _).symm.trans ?_
  refine congrArg (diagramCycle p W d) ?_
  exact ((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one _))).trans
    Finsupp.mapDomain_single.symm

end Point

/-- The point of a simplex pulls back to the point of its face after the map of modules. -/
theorem pullbackMap_cyclePointHom {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (σ : K.obj d) :
    DGModule.pullbackMap θ (cyclePointHom p W σ) =
      levelHom (moduleCoordsHom ((firstModules p W).map (CategoryOfElements.homMk
        (K.elementsMk d σ) (K.elementsMk e (K.map θ σ)) θ rfl))) e ≫
        cyclePointHom p W (K.map θ σ) := by
  refine (levelMod (moduleComplex _) e).hom_ext fun b => ?_
  rw [DGModule.pullbackMap_gen, DGModule.comp_apply]
  refine ((congrArg (DGModule.restrictLevel θ _) (cyclePointHom_gen p W σ b)).trans
    (restrictModule_diagramCycle p W θ _)).trans ?_
  refine Eq.trans ?_ (congrArg (cyclePointHom p W (K.map θ σ)).toLinearMap
    ((DGModule.levelHom_toLevel _ _).symm.trans
      (congrArg (levelHom _ e).toLinearMap (DGModule.toLevel_gen (M := moduleComplex _) b)))).symm.symm
  refine Eq.trans ?_ (congrArg
    (fun y => (cyclePointHom p W (K.map θ σ)).toLinearMap (toLevel (moduleComplex _) e y))
    (moduleCoordsHom_gen _ b)).symm
  refine Eq.trans ?_ (cyclePointHom_toLevel p W (K.map θ σ) _).symm
  refine congrArg (diagramCycle p W e) ?_
  exact (congrArg (diagramModuleMap p W θ) (diagramModuleIncl_basis p W ⟨σ, b⟩).symm).trans
    (diagramModuleMap_incl p W (CategoryOfElements.homMk
      (K.elementsMk d σ) (K.elementsMk e (K.map θ σ)) θ rfl) _)

/-- A simplex of maps of modules, as a simplex of the mapping object. -/
def simplexOfLevelHom {M N : (semifreeModules (groundSemifree k)).Obj} {d : SimplexCategoryᵒᵖ}
    (g : LevelHom M N d) : (sHom M N).obj d :=
  (toMapSimplex_surjective g).choose

theorem toMapSimplex_simplexOfLevelHom {M N : (semifreeModules (groundSemifree k)).Obj}
    {d : SimplexCategoryᵒᵖ} (g : LevelHom M N d) : toMapSimplex (simplexOfLevelHom g) = g :=
  (toMapSimplex_surjective g).choose_spec

/-- The labelling of the shape by the cycles of the elements. -/
def cycleLabelling :
    CoherentNerve.PointsLabelling (W ⋙ discreteModuleObjects k)
      (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W) K where
  chain {d} σ := p.app d σ
  chain_map θ σ := NatTrans.naturality_apply p θ σ
  point σ := simplexOfLevelHom (cyclePointHom p W σ)
  map_point {d d'} θ σ h := by
    refine toMapSimplex_injective ?_
    refine (toMapSimplex_map θ _).trans ?_
    refine Eq.trans ?_ (toMapSimplex_sComp _ _).symm
    refine (congrArg (DGModule.pullbackMap θ) (toMapSimplex_simplexOfLevelHom _)).trans
      ((pullbackMap_cyclePointHom p W θ σ).trans ?_)
    exact (congrArg₂ (· ≫ ·) (toMapSimplex_constSimplex_moduleHom _)
      (toMapSimplex_simplexOfLevelHom _)).symm

/-- The strict cocone of the normalised complex. -/
def diagramComplexCocone :
    CoherentNerve.StrictCocone (cycleLabelling p W).diagram
      (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W) :=
  (cycleLabelling p W).toStrictCocone

end DerivedGeometry
