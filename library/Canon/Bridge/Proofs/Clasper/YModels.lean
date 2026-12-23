/-
Y_n-equivalence from models of the maps between the two kinds of charts of claspers.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.Model.ForthYSurgery
import Canon.Bridge.Proofs.Clasper.StarSubset
import Canon.Bridge.Proofs.Clasper.YClasses
import Canon.Bridge.Proofs.Clasper.YSplitInvariant

/-!
# `Y_n`-equivalence from models of the maps between the two kinds of charts

The two theorems on `Y_n`-equivalence follow from maps of the models in both directions.

## Main results

* `Clasper.StarModel.exists_starClasper_subset`: claspers of the other part of the library over star charts,
  in a neighbourhood of their regions.
* `Clasper.StarModel.isYSurgery`: their surgeries are `Y_n`-surgeries.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper.StarModel

open Canon.Clasper (Constituent)

variable {m : StarModel} {ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}

/-- Surgery on a connected allowable clasper of the other part of the library with `n` nodes is a
`Y_n`-surgery. -/
theorem isYSurgery (h : m.IsCarrying ψ) {n : ℕ} {A B : BordismB.ClosedOrientedManifold 3}
    (hs : Canon.IsYSurgery n A.toOther B.toOther) : IsYSurgery n A B :=
  isYSurgery_of_other (exists_starClasper_subset h) hs

end Clasper.StarModel
