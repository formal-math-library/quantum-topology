import Canon.Export.Higher.QuasicategoryRelativeNerve.Statements
import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration.Comparison
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Proof that relative nerves of diagrams of quasicategories are quasicategories
-/

universe u

open CategoryTheory

namespace Export

/-- The relative nerve of a diagram of quasicategories is a quasicategory, coCartesian over the
nerve of the index category, which is a quasicategory.

Route: the relative nerve is isomorphic to the older one (`RelativeNerve.comparison`). A horn
over a chain is pulled back to the relative nerve along that chain, where the older lifting
lemmas apply: `RelativeNerve.innerFibrations_mapNat` for inner horns, and Joyal's special horn
filling `exists_lift_horn_zero_of_isEquivalenceEdge` with `RelativeNerve.exists_lift_mapNat` for
the horns on a pushed forward edge. This departs from the older theorem
`quasicategory_relativeNerve`, which is only for index categories in the lowest universe and gives
no coCartesian lifts; the nerve is a quasicategory by Mathlib. -/
theorem quasicategory_relativeNerve_proved {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u})
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) :
    SSet.Quasicategory (relativeNerve F) ∧
      InfinityCat.IsCoCartesianFibration (relativeNerve.proj F) ∧
        SSet.Quasicategory (nerve I) := by
  have h := RelativeNerve.isCoCartesianFibration_proj hF
  have := h.1
  exact ⟨SSet.quasicategory_of_innerFibration (relativeNerve.proj F), h, inferInstance⟩

end Export
