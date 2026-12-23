import Canon.Lemmas.DerivedGeometry.RanContractible.MapArrows

/-!
# Constant maps between base changes

A map between two complexes over the ground ring, with forms as coefficients, gives a map between
their base changes to every algebra of a family, naturally in the algebra.

## Main definitions

* `DerivedGeometry.RanContractible.groundMaps`: the maps over the ground ring.
* `DerivedGeometry.RanContractible.mapConstants`: the constants.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry.RanContractible

open DGModule (mapSpace)

variable {k : Type u} [CommRing k] (V W : SemifreeModule (groundAlgebra k).obj)
  {J : Type (u + 1)} [Category.{u} J] (ι : J ⥤ CommDGAlgCat.{u} k)

/-- The simplicial set of maps over the ground ring, one universe up. -/
abbrev groundMaps : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj (mapSpace (coefficients V (groundAlgebra k))
    (coefficients W (groundAlgebra k)) ⋙ forget AddCommGrpCat.{u})

/-- Pushing along the scalars. -/
def mapConstants :
    (Functor.const (ULiftHom.{u + 1} J)).obj (groundMaps V W) ⟶ mapDiagram V W ι where
  app i :=
    SSet.uliftFunctor.{u + 1, u}.map
      { app := fun d => ↾fun g => changeMap (fromGround (ι.obj (ULiftHom.objDown i))) g
        naturality := fun _ _ θ => by
          ext g
          exact changeMap_pullbackMap _ θ g }
  naturality i j f := by
    ext d ⟨g⟩
    refine congrArg ULift.up ?_
    exact ((congrArg (fun φ => changeMap φ g) (groundAlgebra_hom_ext
      (fromGround (ι.obj (ULiftHom.objDown j)))
      (fromGround (ι.obj (ULiftHom.objDown i)) ≫ ι.map (ULiftHom.down.map f)))).trans
        (changeMap_comp _ _ g))

end DerivedGeometry.RanContractible
