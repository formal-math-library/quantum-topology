/-
The models of graph claspers in the two parts of the library are interchangeable.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackReadCarrying
import Canon.Bridge.Proofs.Clasper.Model.ForthValue
import Canon.Bridge.Proofs.Clasper.Model.HairpinBounds

/-!
# The two models of graph claspers

The maps of the box models into star charts and the maps back, with their carrying isotopies, are
all that the translation of `Y_n`-surgeries between the two parts of the library needs.

## Main definitions

* `Clasper.ModelBridge.forthModel`: the maps of the box models.

## Main results

* `Clasper.ModelBridge.exists_backModel_isCarrying`: the maps back have carrying isotopies.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper.ModelBridge

/-- The maps of the box models into the star charts. -/
def forthModel : ForthModel :=
  forthModelOfBounds hairpin_radius_band hairpin_radius_bounds hairpin_node_sep

/-- The maps back from the star charts have carrying isotopies. -/
theorem exists_backModel_isCarrying :
    ∃ ψ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      backModel.IsCarrying ψ :=
  exists_isCarrying_backModel (S := forthModel) rfl rfl

end Clasper.ModelBridge
