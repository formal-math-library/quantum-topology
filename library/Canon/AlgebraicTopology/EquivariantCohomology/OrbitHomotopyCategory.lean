import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Canon.AlgebraicTopology.EquivariantCohomology.Bredon
import Mathlib.CategoryTheory.Quotient
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Homotopy.Basic

open CategoryTheory

universe u

namespace CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev TopOrbitCategory : Type u :=
  InducedCategory (Action TopCat.{u} G) fun H : ClosedSubgroup G => Action.orbit G H.toSubgroup

namespace TopOrbitCategory

def GHomotopic : HomRel (TopOrbitCategory G) := fun X Y f₀ f₁ =>
  ContinuousMap.HomotopicWith f₀.hom.hom.hom f₁.hom.hom.hom fun k => ∀ g : G,
    k.comp (TopCat.Hom.hom ((Action.orbit G (ClosedSubgroup.toSubgroup X)).ρ g)) =
      (TopCat.Hom.hom ((Action.orbit G (ClosedSubgroup.toSubgroup Y)).ρ g)).comp k

end TopOrbitCategory

abbrev OrbitHomotopyCategory : Type u :=
  CategoryTheory.Quotient (TopOrbitCategory.GHomotopic G)

namespace OrbitHomotopyCategory

abbrev CoefficientSystem : Type (u + 1) :=
  (OrbitHomotopyCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}

end OrbitHomotopyCategory

end CategoryTheory
