import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.TowerSections
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# A point of finite type and its thickenings, with strict models of sections on them

A point `y` of finite type is adjoined as an initial object to the tower of its thickenings, whose
members lie under the tautological point. The resolutions of their algebras form a family of
algebras under that of `y`. On this diagram a coCartesian section of the family of modules in one
position is equivalent to the strict base changes of its module at `y`.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.towerArrows y`: the thickenings as structured arrows from `y` to
  the points of finite type under the tautological one.
* `DerivedGeometry.DeRhamLine.towerDiagram y`, `DerivedGeometry.DeRhamLine.towerModel y`,
  `DerivedGeometry.DeRhamLine.towerStructureMap y`: the diagram and its algebras.
* `DerivedGeometry.DeRhamLine.strictSection_tower_proj`: the strict base changes lie over it.
* `DerivedGeometry.exists_eq_tupleVertex_oneTuple`: vertices in one position are one-tuples.
* `DerivedGeometry.DeRhamLine.exists_invertible_towerSection`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

/-- A vertex of the family over an algebra and one position is the tuple of one module. -/
theorem exists_eq_tupleVertex_oneTuple {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (v : (moduleFamily k) _⦋0⦌)
    (hv : (moduleFamilyProj k).app _ v = (algebraVertex R, NFin.pt.{u + 1} 1)) :
    ∃ M : SemifreeModule R.1.obj, v = tupleVertex (oneTuple R M) := by
  let x : (moduleCategory R) _⦋0⦌ :=
    ⟨⟨v, (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.fst hv)⟩,
      (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.snd hv)⟩
  exact ⟨moduleOf R x, (CoherentNerve.eq_ofNerve_zero _ : v = tupleVertex (tupleOf v)).trans
    (congrArg tupleVertex (tupleOf_moduleCategoryIncl R x))⟩

namespace DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

variable {k} (y : (finitePoints k).FullSubcategory)

omit [CharZero k] in
/-- A thickening of an algebra of finite type is of finite type. -/
theorem finiteType_thickening {A : Type u} [CommRing A] [Algebra k A] [Algebra (Polynomial k) A]
    [Algebra.FiniteType k A] (m : ℕ) : Algebra.FiniteType k (Thickening k A m) := by
  have h : Algebra.FiniteType A (AdjoinRoot ((Polynomial.X : Polynomial A) ^ m)) := inferInstance
  exact Algebra.FiniteType.trans (A := Thickening k A m) (S := A) inferInstance h

omit [CharZero k] in
/-- The thickenings of a point of finite type are of finite type. -/
theorem finitePoints_thickening (m : ℕ) : finitePoints k (LinePoint.thickening y.obj m) :=
  have : Algebra.FiniteType k y.obj.alg := y.property
  finiteType_thickening m

/-- A thickening, among the points of finite type. -/
abbrev finiteThickening (m : ℕ) : (finitePoints k).FullSubcategory :=
  ⟨LinePoint.thickening y.obj m, finitePoints_thickening y m⟩

/-- The thickenings of `y`, as points of finite type under `y` and the tautological point. -/
def finiteTower : ℕᵒᵖ ⥤ StructuredArrow y (Under.forget (finiteTaut k)) where
  obj m := StructuredArrow.mk
    (Y := Under.mk (ObjectProperty.homMk (LinePoint.tautToThickening y.obj m.unop) :
      finiteTaut k ⟶ finiteThickening y m.unop))
    (ObjectProperty.homMk (LinePoint.toThickening y.obj m.unop))
  map h := StructuredArrow.homMk
    (Under.homMk (ObjectProperty.homMk (LinePoint.thickeningMap y.obj h.unop.le))
      (ObjectProperty.hom_ext _ (LinePoint.tautToThickening_comp y.obj h.unop.le)))
    (ObjectProperty.hom_ext _ (LinePoint.toThickening_comp y.obj h.unop.le))
  map_id m := StructuredArrow.ext _ _ (Under.UnderMorphism.ext (ObjectProperty.hom_ext _
    (congrArg (fun g => g.right.right) ((LinePoint.thickeningTower y.obj).map_id m))))
  map_comp f g := StructuredArrow.ext _ _ (Under.UnderMorphism.ext (ObjectProperty.hom_ext _
    (congrArg (fun g => g.right.right) ((LinePoint.thickeningTower y.obj).map_comp f g))))

/-- The tower of thickenings, on the index of towers. -/
def towerArrows :
    AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ StructuredArrow y (Under.forget (finiteTaut k)) :=
  AsSmall.down ⋙ finiteTower y

/-- The index of the tower with `y` adjoined in front. -/
abbrev TowerIndex : Type (u + 1) := WithInitial (AsSmall.{u + 1, 0, 0} ℕᵒᵖ)

/-- `y` and its thickenings, as a diagram of points of finite type. -/
def towerDiagram : TowerIndex.{u} ⥤ (finitePoints k).FullSubcategory :=
  WithInitial.lift (towerArrows y ⋙ StructuredArrow.proj _ _ ⋙ Under.forget _)
    (fun n => ((towerArrows y).obj n).hom) fun _ _ f => StructuredArrow.w ((towerArrows y).map f)

/-- The diagram on the nerves. -/
def towerMap : nerve TowerIndex.{u} ⟶ nerve (finitePoints k).FullSubcategory :=
  nerveMap (towerDiagram y ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ nerveOfAsSmall _

/-- The tower of structured arrows on the nerves. -/
def towerArrowsMap : TowerSections.index.{u + 1} ⟶
    nerve (StructuredArrow y (Under.forget (finiteTaut k))) :=
  nerveMap (towerArrows y ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ nerveOfAsSmall _

/-- The resolutions of the algebras of `y` and its thickenings. -/
abbrev towerModel : TowerIndex.{u} ⥤ SemifreeAlgebraMaps k :=
  towerDiagram y ⋙ (finitePoints k).ι ⋙ pointsModel k

/-- The algebras of the diagram receive that of `y`. -/
def towerStructureMap :
    (Functor.const TowerIndex.{u}).obj ((pointsModel k).obj y.obj).1 ⟶
      towerModel y ⋙ inducedFunctor _ where
  app j := ((towerModel y).map (WithInitial.starInitial.to j)).hom
  naturality i j g := by
    refine (Category.id_comp _).trans ?_
    change _ = ((towerModel y).map (WithInitial.starInitial.to i) ≫ (towerModel y).map g).hom
    rw [← Functor.map_comp, WithInitial.starInitial.to_comp]

/-- At `y` the structure map is the identity. -/
theorem towerStructureMap_star :
    (towerStructureMap y).app .star = 𝟙 ((pointsModel k).obj y.obj).1 :=
  by
  change ((towerModel y).map (WithInitial.starInitial.to WithInitial.star)).hom = _
  rw [show WithInitial.starInitial.to (WithInitial.star : TowerIndex.{u}) = 𝟙 _ from
    WithInitial.starInitial.hom_ext _ _]
  exact congrArg InducedCategory.Hom.hom ((towerModel y).map_id _)

variable (M : SemifreeModule ((pointsModel k).obj y.obj).1.obj)

/-- The strict base changes lie over the diagram in one position. -/
theorem strictSection_tower_proj :
    StrictModels.strictSection (towerStructureMap y) M ≫ moduleFamilyProj k =
      towerMap y ≫
        lift (finitePointsMap k) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, lift_fst,
      StrictModels.strictSection_algebra]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const]
    exact StrictModels.strictSection_toNFin _ M

/-- At `y` the strict base change is the module itself. -/
theorem strictSection_tower_star :
    (StrictModels.strictSection (towerStructureMap y) M).app (op ⦋0⦌)
        (nerveEquiv.symm .star) =
      tupleVertex (oneTuple ((pointsModel k).obj y.obj) M) := by
  refine (congrArg (fun z => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 0 ⋙ z))
    (ComposableArrows.ext₀ (F := nerveEquiv.symm WithInitial.star ⋙
        StrictModels.strictFamily (towerStructureMap y) M ⋙ tupleConstantForms k)
      (G := ComposableArrows.mk₀ (oneTuple ((pointsModel k).obj y.obj) M)) ?_)).trans rfl
  refine congrArg (oneTuple ((pointsModel k).obj y.obj)) ?_
  refine (congrArg (fun f : ((pointsModel k).obj y.obj).1 ⟶ ((pointsModel k).obj y.obj).1 =>
    M.baseChange f.hom) (towerStructureMap_star y)).trans M.baseChange_id

/-- **On the tower a coCartesian section in one position is equivalent to the strict base changes
of its module at the point.** -/
theorem exists_invertible_towerSection
    (b : nerve (finitePoints k).FullSubcategory ⟶ moduleFamily k)
    (hb : b ≫ moduleFamilyProj k = lift (finitePointsMap k) (SSet.const (NFin.pt.{u + 1} 1)))
    (hbe : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (b.app (op ⦋1⦌) e))
    (hy : b.app (op ⦋0⦌) (nerveEquiv.symm y) =
      tupleVertex (oneTuple ((pointsModel k).obj y.obj) M)) :
    ∃ η : nerve TowerIndex.{u} ⟶ sectionArrows (moduleFamilyProj k)
        (towerMap y ≫ b) (StrictModels.strictSection (towerStructureMap y) M),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      sectionArrows.cylinder
          ((SSet.yonedaEquiv (X := nerve TowerIndex.{u}) (n := ⦋0⦌)).symm
            (nerveEquiv.symm .star) ≫ η) =
        snd _ _ ≫ SSet.yonedaEquiv.symm ((moduleFamily k).σ 0
          (tupleVertex (oneTuple ((pointsModel k).obj y.obj) M))) ∧
      IsInvertibleTransformation (sectionArrows.cylinder η) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  have := innerFibration_moduleFamilyProj k
  let v := tupleVertex (oneTuple ((pointsModel k).obj y.obj) M)
  have hv : (towerMap y ≫ b).app (op ⦋0⦌) (nerveEquiv.symm .star) = v :=
    (congrArg (b.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hy
  refine sectionArrows.exists_invertible_section_of_leftAnodyne
    (sectionArrows.leftAnodyne_vertex_of_isInitial WithInitial.starInitial)
    (sectionArrows.exists_edge_of_isInitial WithInitial.starInitial)
    (by rw [strictSection_tower_proj, Category.assoc, hb]) (fun e => hbe _)
    (fun e => StrictModels.isCoCartesianEdge_strictSection _ M e) ((moduleFamily k).σ 0 v)
    ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v).trans hv.symm)
    ((SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) v).trans (strictSection_tower_star y M).symm)
    ?_ (isCoCartesianEdge_σ this v)
  refine (SSet.σ_naturality_apply (moduleFamilyProj k) 0 v).trans ?_
  exact congrArg ((DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0)
    (congrArg ((moduleFamilyProj k).app (op ⦋0⦌)) hv.symm)

end DeRhamLine

end DerivedGeometry
