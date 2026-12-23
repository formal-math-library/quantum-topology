import Canon.Lemmas.DerivedGeometry.FormsComplexes.Tuples
import Canon.Lemmas.DerivedGeometry.ModulePairs.Fibration
import Canon.Lemmas.DerivedGeometry.Proofs.QCohLimit
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.CycleAlgebras
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QuasiIsoCartesian
import Canon.Lemmas.DerivedGeometry.SimplicialModules.UnitDetection
import Canon.Lemmas.InfinityCat.CartesianSquareReplace

/-!
# Semifree modules over semifree algebras in the family of simplicial modules

The simplicial module of forms with values in a semifree module lies over the simplicial algebra of
cycles of forms, and gives a map to the family of modules over simplicial algebras.
Quasi-isomorphisms of modules, over any map of algebras, go to Cartesian edges.

## Main definitions and results

* `DerivedGeometry.SemifreePair.toSimplicialModules k`, with `toSimplicialModules_proj`;
* `DerivedGeometry.SemifreePair.isCartesianEdge_toSimplicialModules`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.RelativeLocalization
open DerivedGeometry.SimplicialModuleTuple
open InfinityCat.FamilySheaves (oneProj isPullback_oneProj)

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace ComplexOver

variable (k) in
/-- The simplicial algebra of a complex. -/
noncomputable def toAlgebra : ComplexOver k ⥤ SimplicialObject (CommAlgCat.{u} k) where
  obj X := X.alg
  map f := f.algHom

theorem toTuples_toSimplicialAlgebra : toTuples k ⋙ toSimplicialAlgebra k = toAlgebra k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

theorem toTuples_toPositions : toTuples k ⋙ toPositions k =
    (CategoryTheory.Functor.const _).obj (FinPtd.of.{u + 1} 1) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

end ComplexOver

namespace SemifreePair

variable (k) in
/-- The simplicial algebra of cycles of a semifree algebra. -/
noncomputable abbrev cyclesFunctor : SemifreeAlgebraMaps k ⥤ SimplicialObject (CommAlgCat.{u} k) :=
  inducedFunctor _ ⋙ cycleAlgebras k

theorem toComplexes_toAlgebra : toComplexes k ⋙ ComplexOver.toAlgebra k =
    toAlgebra k ⋙ cyclesFunctor k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

variable (k) in
/-- The simplicial module of a pair, in the family of modules. -/
noncomputable def toSimplicialFamily : nerve (SemifreePair k) ⟶ simplicialModuleFamily k :=
  nerveMap (toSimplicial k) ≫ relativeLocalization.unit (proj k) (quasiIsoEdges k)

variable (k) in
/-- It lies over the simplicial algebra and has one position. -/
theorem toSimplicialFamily_proj : toSimplicialFamily k ≫ simplicialModuleFamilyProj k =
    lift (nerveMap (toAlgebra k) ≫ nerveMap (cyclesFunctor k))
      (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (nerveMap (toSimplicial k) ≫ ·)
    unit_comp_proj).trans ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)))
  · exact congrArg nerveMap ((congrArg (toComplexes k ⋙ ·)
      ComplexOver.toTuples_toSimplicialAlgebra).trans toComplexes_toAlgebra)
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      congrArg (fun F : SemifreePair k ⥤ FinPtd.{u + 1} => x ⋙ F)
        (congrArg (toComplexes k ⋙ ·) ComplexOver.toTuples_toPositions)

/-- Quasi-isomorphisms of modules, over any map of algebras, give Cartesian edges. -/
theorem isCartesianEdge_toSimplicialFamily [Algebra ℚ k] {X Y : SemifreePair k} (f : X ⟶ Y)
    (hf : DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f)) :
    SSet.IsCartesianEdge (simplicialModuleFamilyProj k)
      ((toSimplicialFamily k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let φ : (cycleAlgebras k).obj X.alg.1 ⟶ (cycleAlgebras k).obj Y.alg.1 :=
    (cycleAlgebras k).map (algMap f)
  have e₁ : (toComplexes k ⋙ ComplexOver.toAlgebra k).map f = φ := rfl
  have e₂ : (toSimplicialAlgebra k).map ((toSimplicial k).map f) = φ := e₁
  have e : (base k).map ((toSimplicial k).map f) = pushBase φ := Prod.ext e₂ rfl
  have : (base k).IsHomLift (pushBase φ) ((toSimplicial k).map f) := by
    rw [← e]
    exact IsHomLift.map (base k) _
  exact cast (congrArg (fun x => SSet.IsCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌) x))
        (nerveMap_app_mk₁ (F := toSimplicial k) f).symm)
    (isCartesianEdge_of_isTotalQuasiIso (φ := φ) (X := ⟨(toSimplicial k).obj X, rfl⟩)
      (Y := ⟨(toSimplicial k).obj Y, rfl⟩) ((toSimplicial k).map f)
        (isTotalQuasiIso_toSimplicial_map f hf))

variable (k) in
/-- The simplicial module of a pair, among the modules over simplicial algebras. -/
noncomputable def toSimplicialModules : nerve (SemifreePair k) ⟶
    (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ snd _ _) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) :=
  Subcomplex.lift (toSimplicialFamily k) (range_le_fibre _ _ _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (toSimplicialFamily_proj k)).trans (lift_snd _ _))))

variable (k) in
/-- It lies over the simplicial algebra. -/
theorem toSimplicialModules_proj : toSimplicialModules k ≫ modulesProj k =
    nerveMap (toAlgebra k) ≫ nerveMap (cyclesFunctor k) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fst _ _) (toSimplicialFamily_proj k)).trans (lift_fst _ _))

/-- Quasi-isomorphisms of modules, over any map of algebras, give Cartesian edges. -/
theorem isCartesianEdge_toSimplicialModules [Algebra ℚ k] {X Y : SemifreePair k} (f : X ⟶ Y)
    (hf : DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f)) :
    SSet.IsCartesianEdge (modulesProj k)
      ((toSimplicialModules k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  IsCartesianEdge.of_isPullback isPullback_oneProj (isCartesianEdge_toSimplicialFamily f hf)

end SemifreePair
end DerivedGeometry
