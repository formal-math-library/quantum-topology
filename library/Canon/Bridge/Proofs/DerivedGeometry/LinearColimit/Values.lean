import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.Presheaves.StrictPointsColimit
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.GraphFibration
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.LinearColimit.MapsFromModule
import Canon.Lemmas.InfinityCat.CoherentMapsOut
import Canon.Lemmas.InfinityCat.CoherentVertices
import Mathlib.Algebra.CharP.Algebra
import Canon.Lemmas.InfinityCat.CoherentStrictCoconeMaps

/-!
# Maps out of a module on the complex of a diagram of modules

For a module `U` with basis indexed by `ι`, the maps out of `U` take the modules of a diagram to
discrete spaces, the families over `ι` of their elements. So they take the cocone of the complex
of the diagram to a colimit of spaces as soon as the simplices of the shape with a family of
elements at the first vertex map by a weak equivalence to the families of chains.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.6.

## Main results

* `DerivedGeometry.isColimitCocone_mapsOut_of_elementsToChains`
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory SSet CoherentNerve
  InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelHom toLevel)

variable {k : Type u} [Field k]

instance kanComplex_sHom_groundObjects (M N : (semifreeModules (groundSemifree k)).Obj) :
    SSet.KanComplex (sHom M N) :=
  kanComplex_sHom_semifreeModules _ M N

/-- The families of elements of a module. -/
def moduleFamilies (ι : Type) : ModuleCat.{u} k ⥤ Type u where
  obj X := ι → X
  map f := ↾fun x i => f.hom (x i)

/-- The families of elements, as families of cycles in degree zero. -/
def familiesToCycles (ι : Type) (X : ModuleCat.{u} k) :
    (Functor.const SimplexCategoryᵒᵖ).obj ((moduleFamilies ι).obj X) ⟶
      (powerGroup (levelCyclesGroup (moduleComplex X)) ι ⋙ forget AddCommGrpCat.{u} : SSet.{u}) :=
  underlyingSetMap (powerGroupMap (moduleConstants X) ι)

variable {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}} (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)
  {U : ModuleCat.{u} k} {ι : Type} (e : Module.Free.ChooseBasisIndex k U ≃ ι)

/-- The maps out of `U` to the modules of a diagram. -/
abbrev valueFunctor (U : ModuleCat.{u} k) :
    𝔄 ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  (W ⋙ discreteModuleObjects k) ⋙ underlying (mapsOutFunctor (moduleSource U))

/-- The maps out of `U` with given values at the basis. -/
def familiesMapApp (b : 𝔄) :
    (Functor.const SimplexCategoryᵒᵖ).obj ((moduleFamilies ι).obj (W.obj b)) ⟶
      ((valueFunctor W U).obj b).obj :=
  familiesToCycles ι (W.obj b) ≫ mapsOfValues e ((W ⋙ discreteModuleObjects k).obj b)

/-- The values of the maps with given values. -/
theorem moduleValue_familiesMapApp (b : 𝔄) {d : SimplexCategoryᵒᵖ}
    (x : (moduleFamilies ι).obj (W.obj b)) (i : ι) :
    (moduleValue e ((W ⋙ discreteModuleObjects k).obj b) ((familiesMapApp W e b).app d x) i).1 =
      toLevel (moduleComplex (W.obj b)) d (moduleToCoords (W.obj b) (x i)) :=
  congrArg Subtype.val (moduleValue_mapsOfValues e ((W ⋙ discreteModuleObjects k).obj b)
    ((familiesToCycles ι (W.obj b)).app d x) i)

/-- The families of elements, as the points of the maps out of `U`. -/
def familiesMap :
    (W ⋙ moduleFamilies ι) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      valueFunctor W U ⋙ ObjectProperty.ι _ where
  app b := familiesMapApp W e b
  naturality b b' f := by
    ext d x
    refine moduleValue_injective e ((W ⋙ discreteModuleObjects k).obj b') fun i =>
      Subtype.ext ?_
    refine (moduleValue_familiesMapApp W e b' _ i).trans ?_
    refine Eq.trans ?_ (congrArg (fun F => (moduleValue e
      ((W ⋙ discreteModuleObjects k).obj b') F i).1)
      (underlying_mapsOutFunctor_app (moduleSource U) ((W ⋙ discreteModuleObjects k).map f)
        ((familiesMapApp W e b).app d x))).symm
    refine Eq.trans ?_ (moduleValue_sComp e _ _ i).symm
    refine Eq.trans ?_ (congrArg (fun g : LevelHom (moduleComplex (W.obj b))
      (moduleComplex (W.obj b')) d => g.toLinearMap
        (moduleValue e ((W ⋙ discreteModuleObjects k).obj b) ((familiesMapApp W e b).app d x) i).1)
      (toMapSimplex_constSimplex_moduleHom (M := (W ⋙ discreteModuleObjects k).obj b)
        (N := (W ⋙ discreteModuleObjects k).obj b') (moduleCoordsHom (W.map f)))).symm
    refine Eq.trans ?_ (congrArg (fun y => (levelHom (moduleCoordsHom (W.map f)) d).toLinearMap y)
      (moduleValue_familiesMapApp W e b x i)).symm
    refine Eq.trans ?_ (DGModule.levelHom_toLevel _ _).symm
    refine congrArg (toLevel (moduleComplex (W.obj b')) d) ?_
    refine Eq.trans ?_ (moduleCoordsHom_apply (W.map f) _).symm
    exact congrArg (fun v => moduleToCoords (W.obj b') ((W.map f).hom v))
      (moduleOfCoords_toCoords (W.obj b) (x i)).symm

/-- Up to weak equivalence the maps out of `U` are the families of elements. -/
theorem isWeakEquivalence_familiesMap [Algebra ℚ k] (b : 𝔄) :
    Canon.IsWeakEquivalence ((familiesMap W e).app b) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).2
    ((((isMooreEquivalence_moduleConstants (W.obj b)).powerGroupMap ι
      ).isWeakEquivalence_underlyingSetMap).comp (HigherCat.isWeakEquivalence_of_isIso
        (mapsOfValues e (moduleSource (W.obj b)))))

/-- The labelling of the shape by the maps out of `U`. -/
abbrev valuesLabelling : PointsLabelling (valueFunctor W U)
    ((mapsOutFunctor (moduleSource U)).obj
      (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W)) K :=
  (cycleLabelling p W).mapFunctor (mapsOutFunctor (moduleSource U))

/-- A simplex with elements over its chain gives a family of chains. -/
def elementsToChains : (valuesLabelling p W (U := U)).elements (W ⋙ moduleFamilies ι) ⟶
    (powerGroup (diagramModuleGroup p W) ι ⋙ forget AddCommGrpCat.{u} : SSet.{u}) where
  app d := ↾fun z => fun i => diagramModuleIncl p W (K.elementsMk d z.1.1)
    (InfinityCat.DiscretePoints.elementAt (valuesLabelling p W) z 0 i)
  naturality d d' θ := by
    ext z
    refine funext fun i => ?_
    refine Eq.trans ?_ (diagramModuleMap_incl p W (CategoryOfElements.homMk
      (K.elementsMk d z.1.1) (K.elementsMk d' (K.map θ z.1.1)) θ rfl) _).symm
    refine congrArg (diagramModuleIncl p W (K.elementsMk d' (K.map θ z.1.1))) ?_
    exact (congrFun (InfinityCat.DiscretePoints.elementAt_map (valuesLabelling p W) θ z) i).symm

/-- The families of chains, as maps out of `U` to the complex. -/
def chainsToMaps : (powerGroup (diagramModuleGroup p W) ι ⋙ forget AddCommGrpCat.{u} : SSet.{u}) ⟶
    sHom (moduleSource U) (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W) :=
  underlyingSetMap (powerGroupMap (diagramCycleMap p W) ι) ≫
    mapsOfValues e (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W)

theorem moduleValue_chainsToMaps {d : SimplexCategoryᵒᵖ}
    (a : ι → DiagramBasis p W d →₀ k) (i : ι) :
    (moduleValue e (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W)
      ((chainsToMaps p W e).app d a) i).1 = diagramCycle p W d (a i) :=
  congrArg Subtype.val (moduleValue_mapsOfValues e
    (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W)
      ((underlyingSetMap (powerGroupMap (diagramCycleMap p W) ι)).app d a) i)

theorem isWeakEquivalence_chainsToMaps [CharZero k] :
    HigherCat.IsWeakEquivalence (chainsToMaps p W e) :=
  (((isMooreEquivalence_diagramCycleMap p W).powerGroupMap ι).isWeakEquivalence_underlyingSetMap
    ).comp (HigherCat.isWeakEquivalence_of_isIso (mapsOfValues e
      (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W)))

/-- The composite points are the maps out of `U` of the families of chains. -/
theorem elementsPoints_eq_chainsToMaps [∀ d, Unique (DiscretePoints.ptKan.{u}.obj.obj d)] :
    DiscretePoints.elementsPoints (familiesMap W e) (valuesLabelling p W) =
      SSet.uliftFunctor.{u + 1, u}.map (elementsToChains p W ≫ chainsToMaps p W e ≫
        (SSet.pointsIso DiscretePoints.ptKan.{u}.obj (sHom (moduleSource U)
          (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W))).inv) := by
  let N : (semifreeModules (groundSemifree k)).Obj := diagramComplex p W
  ext d ⟨z⟩
  apply ULift.ext
  refine (SSet.pointSimplex_pointValue _).symm.trans (congrArg SSet.pointSimplex ?_)
  refine moduleValue_injective e N fun i => Subtype.ext ?_
  refine Eq.trans ?_ (moduleValue_chainsToMaps p W e ((elementsToChains p W).app d z) i).symm
  let b := (cycleLabelling p W).chain z.1.1
  let h := InfinityCat.DiscretePoints.elementAt (valuesLabelling p W (U := U)) z 0
  show (moduleValue e N (sComp ((familiesMapApp W e (b.obj 0)).app d h)
    ((sHom _ N).map (𝟙 d ≫ 𝟙 d) (simplexOfLevelHom (cyclePointHom p W z.1.1)))) i).1 = _
  rw [Category.id_comp, Functor.map_id_apply]
  refine (moduleValue_sComp e _ _ i).trans ?_
  refine (congrArg (fun g : LevelHom (moduleComplex _) (diagramComplex p W) d => g.toLinearMap
    (moduleValue e _ ((familiesMapApp W e (b.obj 0)).app d h) i).1)
      (toMapSimplex_simplexOfLevelHom (cyclePointHom p W z.1.1))).trans ?_
  exact (congrArg (fun y => (cyclePointHom p W z.1.1).toLinearMap y)
    (moduleValue_familiesMapApp W e (b.obj 0) h i)).trans (cyclePointHom_toLevel p W z.1.1 (h i))

/-- The cocone of the complex after the maps out of `U` is the cocone of the labelling there. -/
theorem diagramComplexCocone_comp_mapsOut :
    (diagramComplexCocone p W).cylinder ≫ mapOfEnriched (mapsOutFunctor (moduleSource U)) =
      (valuesLabelling p W (U := U)).toStrictCocone.cylinder := by
  refine Eq.trans (congrArg (fun f : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶
    SimplicialNerve (semifreeModules (groundSemifree k)).Obj => f ≫ mapOfEnriched _)
      (PointsLabelling.cylinder_toStrictCocone (cycleLabelling p W)))
    (Eq.trans ?_ (PointsLabelling.cylinder_toStrictCocone (valuesLabelling p W (U := U))).symm)
  ext d x
  exact (((cycleLabelling p W).comap (fst K Δ[1])).nerveMap_mapFunctor_app (snd K Δ[1])
    _ (mapsOutFunctor (moduleSource U))).symm

include e in
/-- **The maps out of `U` carry the complex of a diagram of modules to a colimit of spaces when
the simplices with families of elements give the families of chains.** -/
theorem isColimitCocone_mapsOut_of_elementsToChains [Algebra ℚ k]
    (h : Canon.IsWeakEquivalence (elementsToChains p W (U := U) (ι := ι))) :
    InfinityCat.IsColimitCocone
      ((diagramComplexCocone p W).cylinder ≫ mapOfEnriched (mapsOutFunctor (moduleSource U)))
      ((mapOfEnriched (mapsOutFunctor (moduleSource U))).app (op ⦋0⦌)
        (CoherentNerve.vertexOf
          (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W))) := by
  have : SSet.kanComplexNerve.{u}.Quasicategory := SSet.quasicategory_kanComplexNerve
  have : CharZero k := charZero_of_injective_ringHom (algebraMap ℚ k).injective
  rw [diagramComplexCocone_comp_mapsOut,
    eq_vertexOf_obj ((mapOfEnriched (mapsOutFunctor (moduleSource U))).app _ _)]
  refine InfinityCat.isColimitCocone_iff_isColimitCylinder.2
    (InfinityCat.DiscretePoints.isColimitCylinder_toStrictCocone (familiesMap W e)
      (valuesLabelling p W) (isWeakEquivalence_familiesMap W e) ?_)
  let _ : ∀ d, Unique (DiscretePoints.ptKan.{u}.obj.obj d) :=
    fun _ => SSet.stdSimplex.objEquiv.unique
  rw [elementsPoints_eq_chainsToMaps]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      (((HigherCat.Bridge.isWeakEquivalence_iff _).1 h).comp
        ((isWeakEquivalence_chainsToMaps p W e).comp (HigherCat.isWeakEquivalence_of_isIso _))))))

end DerivedGeometry
