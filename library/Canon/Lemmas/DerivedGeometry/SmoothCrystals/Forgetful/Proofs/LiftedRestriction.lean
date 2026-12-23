import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedRestriction

/-!
# Restriction of sheaves to lifted points

On the derived stack of a smooth separated scheme of finite type the quasi-coherent sheaves are
determined by their values at lifted points.

## Main results

* `DerivedGeometry.isEquivalence_restrict_toDgPointsAt_smooth`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.RelativeLocalization AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [Field k] [CharZero k]
  {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- **Restriction of quasi-coherent sheaves to lifted points**, on derived stacks of smooth
separated schemes of finite type. -/
theorem isEquivalence_restrict_toDgPointsAt_smooth (D : DiscreteHomotopy k)
    (X : (smoothSeparatedFiniteType k).FullSubcategory)
    (hη : IsUniversalMapTo IsDerivedStack (η.app X)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1})
      (liftedPoints.toDgPointsAt D F η X)) := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  exact liftedPoints.isEquivalence_restrict_toDgPointsAt D F η X hT
    (isCoCartesianFibration_moduleFamilyProj k) hqM.1 hj hw
    (isEquivalence_restrict_descentCone hT
      (fun R S φ hφ Z hZ hR =>
        (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 Z hZ hR).2.2.2.1) hqM.1 hj hw) hη

end DerivedGeometry

end
