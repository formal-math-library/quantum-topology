import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex

/-!
# Maps of prestacks act on sheaves

Maps of prestacks act on quasi-coherent sheaves by pullback, and so do the simplices of the
spaces of maps.

## Main definitions

* `DerivedGeometry.Prestack.sectionsAction`: simplices of maps of prestacks act on families over
  points by precomposition.
* `DerivedGeometry.Prestack.pullbackAction`: they act on tuples of quasi-coherent sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A simplex of maps of prestacks acts on dg points, keeping the dg algebras. -/
noncomputable def dgPointsSHom (X Y : Prestack k) :
    SimplicialCategory.sHom X Y ⟶
      SimplicialCategory.sHom (dgPoints X : SSet.{u + 1}) (dgPoints Y : SSet.{u + 1}) where
  app n := ↾fun σ =>
    { app := fun m f => ↾fun (x : (dgPoints X : SSet.{u + 1}).obj m) =>
        ⟨((σ.1.app m f : X.points.obj m ⟶ Y.points.obj m) x.1.1, x.1.2), by
          have h := ConcreteCategory.congr_hom (σ.2 m f) x.1.1
          exact Eq.trans h x.2⟩
      naturality := fun {m m'} g f => by
        ext x
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact ConcreteCategory.congr_hom (σ.1.naturality g f) x.1.1 }
  naturality _ _ _ := rfl

/-- Simplices of maps of prestacks act on families over dg points by precomposition. -/
noncomputable def sectionsAction [Algebra ℚ k] (X Y : Prestack k) :
    (QCohTensor Y : SSet.{u + 1}) ⊗ SimplicialCategory.sHom X Y ⟶
      (ihom (dgPoints X : SSet.{u + 1})).obj (moduleFamily k) ⊗ InfinityCat.NFin.{u + 1} :=
  lift ((((QCohTensor Y).ι ≫ fst _ _) ⊗ₘ dgPointsSHom X Y) ≫ (β_ _ _).hom ≫
      SimplicialCategory.sHomComp _ _ (moduleFamily k))
    (fst _ _ ≫ qcohProj Y)

/-- Precomposition keeps coCartesian sections over the algebras of the points. -/
theorem range_sectionsAction_le [Algebra ℚ k] (X Y : Prestack k) :
    Subcomplex.range (sectionsAction X Y) ≤ QCohTensor X := by
  rintro d _ ⟨⟨s, h⟩, rfl⟩
  refine ⟨?_, fun v e => ?_⟩
  · apply Functor.HomObj.ext
    funext m f
    ext x
    have h₁ := s.2.1
    replace h₁ := congrArg (fun a => Functor.HomObj.app a m f) h₁
    exact ConcreteCategory.congr_hom h₁ (((dgPointsSHom X Y).app d h).app m f x)
  · exact s.2.2 v (((dgPointsSHom X Y).app _ ((SimplicialCategory.sHom X Y).map v.op h)).app _
      (op (SimplexCategory.const _ ⦋0⦌ 0)) e)

/-- Simplices of maps of prestacks act on sheaves by pullback. -/
noncomputable def pullbackAction [Algebra ℚ k] (X Y : Prestack k) :
    (QCohTensor Y : SSet.{u + 1}) ⊗ SimplicialCategory.sHom X Y ⟶ QCohTensor X :=
  Subcomplex.lift (sectionsAction X Y) (range_sectionsAction_le X Y)

/-- Pullback keeps single sheaves. -/
theorem range_pullbackAction_le [Algebra ℚ k] (X Y : Prestack k) :
    Subcomplex.range ((QCoh Y).ι ▷ SimplicialCategory.sHom X Y ≫ pullbackAction X Y) ≤
      QCoh X := by
  rintro d _ ⟨⟨⟨s, hs⟩, h⟩, rfl⟩
  exact hs

end DerivedGeometry.Prestack
