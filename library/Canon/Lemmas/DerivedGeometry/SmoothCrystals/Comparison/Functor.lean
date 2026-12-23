import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairs
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes

/-!
# The comparison functor from complexes of D-modules to modules at classical points

Given semifree models of the algebras of classical points, functorially, a complex `L` of modules
over the differential operators and a point with algebra `A` give the dg module `A ⊗_R L` over
the model of `A`, and transport makes this a functor, hence a map to the family of modules.

## Main definitions

* `DerivedGeometry.SmoothCrystals.PointModels k R`: functorial semifree models of the points;
* `DerivedGeometry.SmoothCrystals.PointModels.crystal`: the functor to dg modules over them;
* `DerivedGeometry.SmoothCrystals.PointModels.comparison`: the map to the family of modules.
-/

noncomputable section

universe u

open CategoryTheory DirectSum TensorProduct InfinityCat

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

variable (k R) in
/-- Semifree models of the algebras of classical points, functorially. -/
structure PointModels : Type (u + 1) where
  /-- The models. -/
  alg : ClassicalPoint k R ⥤ SemifreeAlgebraMaps k
  /-- The maps to the algebras. -/
  aug (z : ClassicalPoint k R) : (alg.obj z).1.obj ⟶ (CommDGAlgCat.ofAlgebra k z.alg).obj
  aug_natural {z w : ClassicalPoint k R} (g : z ⟶ w) :
    (alg.map g).hom.hom ≫ aug w = aug z ≫ DGModule.degreeZeroHom g.toAlgHom

attribute [local instance] functionsModule

variable [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

namespace PointModels

variable (Q : PointModels k R)

/-- The module of a complex at a point, over the model of the point. -/
@[reducible] def crystalObj
    (p : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    DGModulePair k :=
  ⟨Q.alg.obj p.1, (DGModule.ofComplex k (fibreComplex p.1 p.2)).restrictScalars (Q.aug p.1)⟩

/-- The map of modules along a map of points and one of complexes. -/
def crystalMap {p q : ClassicalPoint k R ×
      CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (g : p ⟶ q) :
    Q.crystalObj p ⟶ Q.crystalObj q :=
  DGModuleOver.homMk (X := (Q.crystalObj p).toDGModuleOver) (Y := (Q.crystalObj q).toDGModuleOver)
    (Q.alg.map g.1).hom.hom
    (DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2)).toAddMonoidHom
    (fun a x =>
      ((DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2)).map_smulₛₗ ((Q.aug p.1).toAlgHom a)
        x).trans
      (congrArg (fun b : q.1.alg => b • DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2) x)
        (congrArg (fun φ : (Q.alg.obj p.1).1.obj ⟶ (CommDGAlgCat.ofAlgebra k q.1.alg).obj =>
          φ.toAlgHom a) (Q.aug_natural g.1)).symm))
    (fun {n x} hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨fibreMap g.1 g.2 (-n) y, (DGModule.sumMap_of _ _ n y).symm⟩)
    (DGModule.sumMap_sumDifferential _ _ (fibreMap_d g.1 g.2))

theorem crystalMap_apply {p q : ClassicalPoint k R ×
      CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (g : p ⟶ q)
    (x : ⨁ n : ℤ, (fibreComplex p.1 p.2).X (-n)) :
    DGModuleOver.Hom.apply (Q.crystalMap g) x =
      DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2) x :=
  rfl

/-- Complexes of modules over the operators at points, as a functor to dg modules over the
models. -/
def crystal : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
    DGModulePair k where
  obj := Q.crystalObj
  map g := Q.crystalMap g
  map_id p := DGModuleOver.hom_ext
    (congrArg (fun φ : Q.alg.obj p.1 ⟶ Q.alg.obj p.1 => φ.hom.hom) (Q.alg.map_id p.1))
    fun x => DGModule.sumMap_eq_self _ _ (fun n y => fibreHom_id (p.2.X n) y) x
  map_comp {p _ r} g h := DGModuleOver.hom_ext
    (congrArg (fun φ : Q.alg.obj p.1 ⟶ Q.alg.obj r.1 => φ.hom.hom) (Q.alg.map_comp g.1 h.1))
    fun x => DGModule.sumMap_sumMap _ _ _ _ _ _
      (fun n y => fibreHom_comp g.1 h.1 (g.2.f n) (h.2.f n) y) x

/-- The crystal lies over the models of the points. -/
theorem crystal_toAlgebra :
    Q.crystal ⋙ DGModulePair.toAlgebra k = CategoryTheory.Prod.fst _ _ ⋙ Q.alg :=
  rfl

/-- The comparison map to the family of modules. -/
def comparison :
    nerve (ClassicalPoint k R ×
        CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶ moduleFamily k :=
  nerveMap (Q.crystal ⋙ DGModulePair.model k) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj

/-- The comparison map lies over the models of the points. -/
theorem comparison_toAlgebra :
    Q.comparison ≫ moduleFamilyToAlgebra k =
      nerveMap ((CategoryTheory.Prod.fst _ _ ⋙ Q.alg) ⋙ algebraConstantForms k) ≫
        CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
  congrArg (nerveMap Q.crystal ≫ ·) DGModulePair.model_toAlgebra

end PointModels

end DerivedGeometry.SmoothCrystals
