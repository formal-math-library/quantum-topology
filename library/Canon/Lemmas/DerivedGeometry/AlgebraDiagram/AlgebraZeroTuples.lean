import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.DegreeZeroTuples
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.LinearStage
import Canon.Lemmas.InfinityCat.FunctorChainClasses
import Canon.Lemmas.InfinityCat.SectionKan.InertMaps

/-!
# The tuples of an algebra as sections

The tuples of one algebra are in degree zero; their chains lie over the positions and send inert
maps to coCartesian edges of connective complexes.

## Main definitions and results

* `DerivedGeometry.algebraZeroTuples`
* `DerivedGeometry.mem_cartesianCondition_algebraZeroTuples`
* `DerivedGeometry.toAlgebraObjects_app_val`: they are the algebra object of the algebra.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.SectionKan
  DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] (A : CommAlgCat.{u} k)

/-- The tuples of an algebra, as tuples in degree zero. -/
def algebraZeroTuples : FinPtd.{u + 1} ⥤ (IsZeroTuple k).FullSubcategory :=
  ObjectProperty.lift _ (algebraTuples A) fun _ => isZeroTuple_moduleTuple fun _ =>
    ⟨(algebraToModule k).obj A, rfl⟩

/-- The tuples of an algebra lie over the positions. -/
theorem algebraZeroTuples_toFinPtd :
    algebraZeroTuples A ⋙ (IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) =
      𝟭 FinPtd.{u + 1} :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The chains of the tuples of an algebra are its diagram. -/
theorem zeroTupleForms_app_algebraZeroTuples {a b : FinPtd.{u + 1}} (α : a ⟶ b) :
    (zeroTupleForms k).app (op ⦋1⦌) (ComposableArrows.mk₁ ((algebraZeroTuples A).map α)) =
      (algebraDiagramLift k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 A)) := by
  refine Subtype.ext (congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌))
    ((nerveMap_app_mk₁ (IsZeroTuple k).ι ((algebraZeroTuples A).map α)).trans ?_))
  exact Eq.symm (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ ((algebraTuples A).map α))
    (F := (Functor.prod' (ComposableArrows.mk₁ (𝟙 A))
    (ComposableArrows.mk₁ α) ⋙ algebraOperators k :
      ComposableArrows (SemifreeOperators (groundAlgebra k)) 1)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **The tuples of an algebra send inert maps to coCartesian edges.** -/
theorem mem_cartesianCondition_algebraZeroTuples [CharZero k] {K : Type (u + 1)} [Category.{0} K]
    (G : K ⥤ FinPtd.{u + 1}) :
    homVertexEquiv _ _ (diagramChains (G ⋙ algebraZeroTuples A) ≫ zeroTupleForms k) ∈
      cartesianCondition (connectiveVectProj k : (connectiveVect k : SSet.{u + 1}) ⟶
        nerve FinPtd.{u + 1}) (nerveMap G) FinPtd.inertMaps := by
  intro e he
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [Equiv.symm_apply_apply]
  refine (congrArg (IsCoCartesianEdge (connectiveVectProj k)) ?_).mpr
    (isCoCartesianEdge_algebraDiagramLift A (G.map f) he)
  refine Eq.trans ?_ (zeroTupleForms_app_algebraZeroTuples A (G.map f))
  exact congrArg ((zeroTupleForms k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The chains of a diagram of tuples in degree zero lie over its positions. -/
theorem diagramChains_zeroTupleForms_comp {K : Type (u + 1)} [Category.{0} K]
    {D : K ⥤ (IsZeroTuple k).FullSubcategory} {G : K ⥤ FinPtd.{u + 1}}
    (h : D ⋙ (IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) = G) :
    (diagramChains D ≫ zeroTupleForms k) ≫ (connectiveVectProj k :
      (connectiveVect k : SSet.{u + 1}) ⟶ nerve FinPtd.{u + 1}) = nerveMap G := by
  subst h
  ext d x
  exact zeroTupleForms_app_proj k d (x ⋙ D)

open MonoidalCategory CartesianMonoidalCategory in
/-- **The algebra object of an algebra is the chains of its tuples.** -/
theorem toAlgebraObjects_app_val [CharZero k] :
    ((toAlgebraObjects k).app (op ⦋0⦌) (nerveEquiv.symm A)).1 =
      homVertexEquiv _ _ (diagramChains (algebraZeroTuples A) ≫ zeroTupleForms k) := by
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm A))
    (toAlgebraObjects_ι (k := k))).trans
    ((homVertexEquiv _ _).symm.injective ?_)
  refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
  refine (Monadicity.homVertexEquiv_symm_curry_app (algebraDiagramLift k) (nerveEquiv.symm A)).trans
    ?_
  ext d x
  refine Subtype.ext (congrArg ((constantForms (groundSemifree k)).app d) ?_)
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end DerivedGeometry
