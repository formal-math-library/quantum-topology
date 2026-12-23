import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapComponents
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence

/-!
# Universal caps over left sides, for diagrams in two directions

A cap with a unit in an injectively fibrant diagram on two directions whose morphisms are
adjointable is determined by its left sides up to contractible choice, and exists over all left
sides with idle bottom. Only the adjoints of the morphisms are used, not duals of objects, so this
applies to the last two directions of a target in any number of directions.

## Main definitions

* `CobordismGeneral.Values.unitCorners`: the components of maps out of the corner with a unit.
* `CobordismGeneral.Values.leftSides`: restriction from the corner to its left sides.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_unitCorners_leftSides`: uniqueness.
* `CobordismGeneral.Values.mem_image_unitCorners_of_bottom`: existence.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {Z : Local.Diagram 2}

/-- The components of maps out of the corner which have a map with a unit among them. -/
def unitCorners (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    Set (SSet.π₀ (mapSpace (Local.part Local.pairCorner).toDiagram Z)) :=
  {c | ∃ o, SSet.π₀.mk o = c ∧ IsUnitCorner o hZ}

/-- At the model of a target in two directions these are its `Local.capClasses`. -/
theorem unitCorners_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) :
    unitCorners (Local.isSymmetricMonoidalComplete_curry_model hC) = Local.capClasses hC :=
  rfl

/-- Every map in a component with a unit has a unit. -/
theorem isUnitCorner_of_mem_unitCorners (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
    (hy : SSet.π₀.mk y ∈ unitCorners hZ) : IsUnitCorner y hZ := by
  obtain ⟨o, e, ho⟩ := hy
  exact ho.of_π₀_eq hF e

/-- Restriction of maps out of the corner to its left sides. -/
abbrev leftSides (Z : Local.Diagram 2) :
    mapSpace (Local.part Local.pairCorner).toDiagram Z ⟶
      mapSpace (Local.part Local.cornerLeft).toDiagram Z :=
  mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
    (Local.cornerLeft_le.trans (Local.cornerSides_le.trans Local.cornerBoundary_le)))) Z

/-- **Uniqueness of caps with a unit.** Restriction to the left sides is a weak equivalence from
the components with a unit onto their image, when the morphisms are adjointable. -/
theorem isWeakEquivalence_unitCorners_leftSides (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (hadj : ∀ f : levelPoint (diagramCells Z) 1, IsAdjointable (diagramCells Z) f) :
    Canon.IsWeakEquivalence (componentsLift (SSet.mapπ₀ (leftSides Z) '' unitCorners hZ)
      ((componentsSubcomplex _ (unitCorners hZ)).ι ≫ leftSides Z)
      fun z ↦ ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩) := by
  have := Canon.mapSpace.kanComplex hF (X := (Local.part Local.cornerLeft).toDiagram)
  have := Canon.mapSpace.fibration_precomp (Local.Sub.homOfLE (Local.part_mono
    (Local.cornerLeft_le.trans (Local.cornerSides_le.trans Local.cornerBoundary_le)))) hF
  exact DimensionOne.isWeakEquivalence_componentsLift_of_isHomotopic _ _ fun o _ f u₀ h₀ hf ↦
    isHomotopic_const_of_forall_isUnitCorner hF hZ o f u₀ (isUnitCorner_of_mem_unitCorners hF hZ h₀)
      (hadj _) fun k ↦ isUnitCorner_of_mem_unitCorners hF hZ (hf k)

/-- **Existence of caps with a unit.** Left sides with an idle bottom and an adjointable left
short edge are those of a cap with a unit. -/
theorem mem_image_unitCorners_of_bottom (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {x : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (leftBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hadj : IsAdjointable (diagramCells Z) (leftEdge o)) :
    SSet.π₀.mk o ∈ SSet.mapπ₀ (leftSides Z) '' unitCorners hZ := by
  obtain ⟨y, hy, hu⟩ := exists_isUnitCorner hF hZ o hbottom hadj
  exact ⟨_, ⟨y, rfl, hu⟩, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hy)⟩

end CobordismGeneral.Values
