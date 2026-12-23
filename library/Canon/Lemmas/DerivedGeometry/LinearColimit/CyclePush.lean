import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramShape
import Canon.Lemmas.DerivedGeometry.LinearColimit.ModuleDiagram

/-!
# The cycles of the elements are natural in the shape

A map of shapes sends the cycle of an element to the cycle of the pushed element, so the strict
cocone of the complex of a shape, followed by the map of complexes, is the restricted cocone.

* `DerivedGeometry.levelHom_diagramCycle`, `DerivedGeometry.cyclePointHom_comp_map`.
* `DerivedGeometry.diagramComplexCocone_app_comp`: the same for the strict cocones.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelAlg levelHom toLevel)

variable {k : Type u} [Field k] {𝔄 : Type} [Category.{u} 𝔄] {K L : SSet.{u}}
  (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k) (g : L ⟶ K)

/-- A map of modules on a form times an element. -/
theorem levelHom_formTimes {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    {N N' : SemifreeModule R.obj} (φ : N.toDGModule ⟶ N'.toDGModule) {d : SimplexCategoryᵒᵖ}
    (w : PolynomialForm k d.unop.len) (x : N.toDGModule.carrier) :
    (levelHom φ d).toLinearMap (formTimes N w x) = formTimes N' w (φ.toLinearMap x) :=
  ((levelHom φ d).toLinearMap.map_smul _ _).trans
    (congrArg (formScalar R d w • ·) (DGModule.levelHom_toLevel φ x))

theorem diagramComplexMap_faceElement {d : SimplexCategoryᵒᵖ} {l : ℕ} (θ : d ⟶ op ⦋l⦌)
    (a : DiagramBasis (g ≫ p) W d →₀ k) :
    (diagramComplexMap p W g).toLinearMap (faceElement (g ≫ p) W θ a) =
      faceElement p W θ (diagramPush p W g d a) :=
  (diagramComplexMap_incl p W g _).trans (congrArg (diagramComplexIncl p W l)
    ((diagramCellPush_proj p W g _).trans
      (congrArg (diagramProj p W l) (diagramPush_map p W g θ a))))

/-- The map of complexes sends cycles to cycles. -/
theorem levelHom_diagramCycle (d : SimplexCategoryᵒᵖ) (a : DiagramBasis (g ≫ p) W d →₀ k) :
    (levelHom (diagramComplexMap p W g) d).toLinearMap (diagramCycle (g ≫ p) W d a) =
      diagramCycle p W d (diagramPush p W g d a) := by
  rw [diagramCycle_eq_sum p W (Nat.lt_succ_self _),
    diagramCycle_eq_sum (g ≫ p) W (Nat.lt_succ_self _)]
  let E := (levelHom (diagramComplexMap p W g) d).toLinearMap.toAddMonoidHom
  refine (map_sum E _ _).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cyclePart_apply, cyclePart_apply]
  refine (map_zsmul E _ _).trans (congrArg (chainSign l • ·) ((map_sum E _ _).trans ?_))
  exact Finset.sum_congr rfl fun I _ => (levelHom_formTimes _ _ _).trans
    (congrArg (formTimes _ _) (diagramComplexMap_faceElement p W g _ a))

/-- The points of a shape followed by the map of complexes are the points of the image. -/
theorem cyclePointHom_comp_map {d : SimplexCategoryᵒᵖ} (σ : L.obj d) :
    cyclePointHom (g ≫ p) W σ ≫ levelHom (diagramComplexMap p W g) d =
      cyclePointHom p W (g.app d σ) := by
  refine (levelMod (moduleComplex _) d).hom_ext fun b => ?_
  refine (congrArg (levelHom (diagramComplexMap p W g) d).toLinearMap
    (cyclePointHom_gen (g ≫ p) W σ b)).trans ?_
  refine (levelHom_diagramCycle p W g d _).trans ?_
  exact (congrArg (diagramCycle p W d) Finsupp.mapDomain_single).trans
    (cyclePointHom_gen p W (g.app d σ) b).symm

/-- The map of complexes, in the simplicial category of semifree modules. -/
abbrev diagramComplexArrow :
    (show (semifreeModules (groundSemifree k)).Obj from diagramComplex (g ≫ p) W) ⟶
      (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W) :=
  moduleHom (diagramComplexMap p W g)

/-- The strict cocone of a shape followed by the map of complexes is the restricted one. -/
theorem diagramComplexCocone_app_comp {e : SimplexCategoryᵒᵖ} (σ : L.obj e)
    (j : ULift.{u} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (CoherentNerve.Chains (↑j : WithTop (ULift.{u} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    CoherentNerve.sComp ((diagramComplexCocone (g ≫ p) W).app σ j s)
        (CoherentNerve.constSimplex (diagramComplexArrow p W g) d) =
      (((diagramComplexCocone p W).comap g).app σ j s) := by
  rw [diagramComplexCocone, diagramComplexCocone, CoherentNerve.PointsLabelling.comap_toStrictCocone]
  refine (CoherentNerve.sComp_assoc _ _ _).trans ?_
  refine congrArg (CoherentNerve.sComp _) (toMapSimplex_injective ?_)
  refine (toMapSimplex_sComp _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (toMapSimplex_simplexOfLevelHom _)
    (toMapSimplex_constSimplex_moduleHom _)).trans ?_
  exact (cyclePointHom_comp_map p W g _).trans (toMapSimplex_simplexOfLevelHom _).symm

end DerivedGeometry
