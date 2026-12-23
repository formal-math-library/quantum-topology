import Canon.DerivedGeometry.AnimatedModule
import Canon.DerivedGeometry.DerivationComponents

/-!
# Components of discrete functors to spaces

The presheaf of components of a presheaf of sets, seen as a functor to discrete spaces, is that
presheaf; so an ordinary algebra and an ordinary pair have the components of their points.

## Main definitions

* `DerivedGeometry.componentsDiscreteIso`, `DerivedGeometry.componentsOfModuleIso`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat.FunctorNerve

namespace DerivedGeometry

variable {C : Type} [Category.{u} C]

/-- The components of the functor named by a map. -/
theorem componentsOfVertex_diagramVertex (p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    componentsOfVertex (SSet.diagramVertex p) = functorOfMap (p ≫ InfinityCat.componentsMap) := by
  have h : ((ihom (opIndex C)).map InfinityCat.componentsMap).app (op ⦋0⦌) (SSet.diagramVertex p) =
      SSet.diagramVertex (p ≫ InfinityCat.componentsMap) := by
    rw [SSet.diagramVertex, SSet.diagramVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
      Category.assoc]
  change (Functor.curry.obj (functorOfMap (splitMap Cᵒᵖ 0 ≫ simplexMap (m := 0)
    (((ihom (opIndex C)).map InfinityCat.componentsMap).app (op ⦋0⦌) (SSet.diagramVertex p))))).obj
      0 = _
  rw [h, SSet.diagramVertex, simplexMap, Equiv.symm_apply_apply, uncurry_curry]
  rw [show splitMap Cᵒᵖ 0 ≫ fst _ _ ≫ p ≫ InfinityCat.componentsMap =
      smallNerveMap (CategoryTheory.Prod.snd (Fin 1) Cᵒᵖ) ≫ p ≫ InfinityCat.componentsMap from rfl,
    functorOfMap_comp]
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The components of the discrete functor of a presheaf of sets are that presheaf. -/
noncomputable def componentsDiscreteIso (G : Cᵒᵖ ⥤ Type u) :
    componentsOfVertex (SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex))) ≅ G :=
  eqToIso (by
    have h : spacesOfFunctor (G ⋙ discreteKanComplex) ≫ InfinityCat.componentsMap =
        mapOfFunctor (G ⋙ discreteKanComplex ⋙ InfinityCat.componentsFunctor) := by
      ext d x
      exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ _
    rw [componentsOfVertex_diagramVertex, h, functorOfMap_mapOfFunctor]) ≪≫
    Functor.isoWhiskerLeft G InfinityCat.componentsConstantIso ≪≫ Functor.rightUnitor G

/-- The components of the discrete pair of an algebra and a module are its points. -/
noncomputable def componentsOfModuleIso {k : Type u} [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] (M : Type u) [AddCommGroup M] [Module A M] :
    componentsOfVertex ((animatedModules.ι k).app _ (animatedModules.ofModule (k := k) A M)) ≅
      PolynomialModuleCat.points A M :=
  componentsDiscreteIso (PolynomialModuleCat.points A M)

end DerivedGeometry
