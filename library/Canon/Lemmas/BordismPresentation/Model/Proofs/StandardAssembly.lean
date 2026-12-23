/-
A standard model of the anomaly-free modular presentation in the bordism bicategory.
-/
import Canon.BordismPresentation.StandardModel
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Model.Standard

/-!
# A standard model

The data built from an input of the circle are standard values of the generators, so a model with
these values is standard.  An input exists and its data are anomaly-free, so there are standard
anomaly-free data and a standard model.

## Main results

* `BordismPresentation.Model.BuildInput.IsCircleInput.isStandard_data`: the data are standard.
* `BordismPresentation.Model.BuildInput.IsCircleInput.isStandardModel`: so is a model with their
  values.
* `BordismPresentation.Model.exists_isStandardModel`: a standard model exists.
-/

open CategoryTheory Bicategory
open BordismB

noncomputable section

namespace BordismPresentation.Model.BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- **The built data are standard.** -/
theorem isStandard_data : IsStandard I.data :=
  hI.isStandard hI.pentagon hI.triangle hI.hexagon hI.hexagon'

/-- A model with the built data as values is standard. -/
theorem isStandardModel {φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
    (hφ : dataOfModel φ = I.data) : IsStandardModel φ := by
  have h : IsStandard (dataOfModel φ) := hφ.symm ▸ hI.isStandard_data
  exact h

end BordismPresentation.Model.BuildInput.IsCircleInput

namespace BordismPresentation.Model

/-- **A standard model exists.** -/
theorem exists_isStandardModel :
    ∃ φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1), IsStandardModel φ := by
  obtain ⟨I, hI⟩ := exists_isCircleInput
  obtain ⟨φ, hφ⟩ := hI.exists_model
  exact ⟨φ, hI.isStandardModel hφ⟩

end BordismPresentation.Model
