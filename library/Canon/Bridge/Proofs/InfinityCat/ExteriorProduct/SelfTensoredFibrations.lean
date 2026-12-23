import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.MarkedArrowFibres
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.RightSelfTensored

/-!
# Forgetting the marked entry of the two actions on itself

For a coCartesian fibration over `N(Δᵒᵖ)` the maps of its actions on itself that forget the marked
entry are inner fibrations, isofibrations on each fibre, and preserve coCartesian edges; so do the
maps that keep it preserve coCartesian edges.

## Main results

* `InfinityCat.selfTensored.isIsofibration_fibreMap_toOperad`
* `InfinityCat.rightSelfTensored.isCoCartesianEdge_source`
* `InfinityCat.rightSelfTensored.isCoCartesianEdge_toOperad`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1} (hp : IsCoCartesianFibration p)
include hp

namespace selfTensored

/-- On each fibre forgetting the marked entry is an isofibration. -/
theorem isIsofibration_fibreMap_toOperad (s : (NDelta.{u} 1) _⦋0⦌) :
    IsIsofibration (fibreMap (toOperad p) (rfl : toOperad p ≫ p = toBase p) s) :=
  markedArrows.isIsofibration_fibreMap NDelta.markedArrow_arrowEnd_one hp
    (isCoCartesianFibration_toBase hp) rfl (fun _ he => isCoCartesianEdge_toBase hp he) s

end selfTensored

namespace rightSelfTensored

/-- Keeping the marked entry preserves coCartesian edges. -/
theorem isCoCartesianEdge_source {e : (rightSelfTensored p : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (toBase p) e) : IsCoCartesianEdge p ((source p).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  refine isCoCartesianEdge_app_of_exists_lift hp.1 (isCoCartesianFibration_toBase hp).1 (source p)
    (fun x f hf => ?_) he
  obtain ⟨e₀, h₁, h₂, h₃⟩ := exists_isCoCartesianEdge_source hp x f hf
  exact ⟨e₀, h₁, h₂, isCoCartesianEdge_toBase hp h₃, h₃⟩

/-- On each fibre forgetting the marked entry is an isofibration. -/
theorem isIsofibration_fibreMap_toOperad (s : (NDelta.{u} 1) _⦋0⦌) :
    IsIsofibration (fibreMap (toOperad p) (rfl : toOperad p ≫ p = toBase p) s) :=
  markedArrows.isIsofibration_fibreMap NDelta.markedFirstArrow_arrowEnd_one hp
    (isCoCartesianFibration_toBase hp) rfl (fun _ he => isCoCartesianEdge_toBase hp he) s

/-- Forgetting the marked entry preserves coCartesian edges. -/
theorem isCoCartesianEdge_toOperad {e : (rightSelfTensored p : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (toBase p) e) : IsCoCartesianEdge p ((toOperad p).app _ e) :=
  markedArrows.isCoCartesianEdge_target hp.1 (isCoCartesianEdge_source hp he)

end rightSelfTensored

end InfinityCat
