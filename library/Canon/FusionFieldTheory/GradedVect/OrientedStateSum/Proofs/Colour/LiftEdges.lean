/-
The lifts as edges of the target of a map which is an inclusion of components.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PinnedValue
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PinnedFibre
import Canon.FusionFieldTheory.Proofs.Extension.ModelInclusion

/-!
# Lifts as edges of the target

When the pinned value at the point of the lifts of a theory is a component equivalence, so is its
composite with the edges into the models of a target into which the given one includes as a union
of components. So the lifts have the homotopy groups of those edges.

## Main results

* `FusionFieldTheory.CircleValue.isComponentEquivalence_comp_componentInclusion`
* `FusionFieldTheory.CircleValue.isComponentEquivalence_liftEdges`: **the lifts as edges.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge (pinned cellsMap)
open CobordismLow.Local (Index model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open FusionFieldTheory.Extension (modelMap)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels edgesOver edgePins)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- A component equivalence followed by an inclusion of components is one. -/
theorem isComponentEquivalence_comp_componentInclusion {X Y Z : SSet.{0}} {f : X ⟶ Y} {j : Y ⟶ Z}
    (hf : IsComponentEquivalence f) (hj : IsComponentInclusion j) :
    IsComponentEquivalence (f ≫ j) := by
  obtain ⟨K, φ, i, hφ, hi, rfl⟩ := hf
  exact ⟨K, φ, i ≫ j, hφ, hi.comp hj,
    (Category.assoc _ _ _).symm⟩

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : C ⟶ C'}
  (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
  {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {K : SSet.{0}}
  {W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C} {φ : joinCurves ⟶ model C}
  {hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p}
  {ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ}

include hF in
/-- **The lifts as edges.** A component equivalence of the pinned values at the point gives one
into the pinned edges of the model of the larger target. -/
theorem isComponentEquivalence_liftEdges
    (hτ : IsComponentEquivalence (pinnedValue W hh ht)) :
    IsComponentEquivalence ((pinnedValue W hh ht ≫
        edgePins (Functor.curry.obj (model C)) (rowPoint φ) (modelUnit p)) ≫
      ((HigherCat.Bridge.pinnedMap (cellsMap 1 ((modelMap F).app (1 : ℕ)))).app (op ⦋1⦌)).app
        (op ⦋0⦌)) := by
  refine isComponentEquivalence_comp_componentInclusion
    (isComponentEquivalence_comp_componentInclusion hτ
      (Codiagonal.isComponentInclusion_edgePins _ _ _)) ?_
  exact isComponentInclusion_pinnedMap (fun _ _ => isComponentInclusion_replacementMap
    (F := Functor.uncurry.map F) (fun d => hF d.1 d.2) _) _ _

end FusionFieldTheory.CircleValue
