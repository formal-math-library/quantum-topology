import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Semifree models of commutative algebras, functorially

The functorial semifree resolution of a commutative algebra in degree zero is a diagram of
semifree algebras on the category of commutative algebras, with a natural surjection whose kernel
is acyclic.

## Main definitions

* `DerivedGeometry.degreeZeroAlgebras k`, `DerivedGeometry.resolvedAlgebras k`;
* `DerivedGeometry.resolvedAlgebrasProj k`: the natural map.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- Commutative algebras, as dg algebras in degree zero. -/
def degreeZeroAlgebras : CommAlgCat.{u} k ⥤ CommDGAlgCat.{u} k where
  obj R := CommDGAlgCat.ofAlgebra k R
  map f := CommDGAlgCat.ofAlgebraMap f.hom
  map_id _ := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))

variable [Algebra ℚ k]

/-- The semifree resolutions of commutative algebras. -/
def resolvedAlgebras : CommAlgCat.{u} k ⥤ CommDGAlgCat.{u} k where
  obj R := semifreeResolution ((degreeZeroAlgebras k).obj R)
  map f := resolutionMap ((degreeZeroAlgebras k).map f)
  map_id R := (congrArg resolutionMap ((degreeZeroAlgebras k).map_id R)).trans (resolutionMap_id _)
  map_comp f g :=
    (congrArg resolutionMap ((degreeZeroAlgebras k).map_comp f g)).trans (resolutionMap_comp _ _)

/-- The resolutions are semifree. -/
theorem isSemifree_resolvedAlgebras (R : CommAlgCat.{u} k) :
    IsSemifree ((resolvedAlgebras k).obj R) :=
  isSemifree_semifreeResolution _

/-- The natural map from the resolutions to the algebras. -/
def resolvedAlgebrasProj : resolvedAlgebras k ⟶ degreeZeroAlgebras k where
  app _ := resolutionProj _
  naturality _ _ f := resolutionMap_proj ((degreeZeroAlgebras k).map f)

end DerivedGeometry
