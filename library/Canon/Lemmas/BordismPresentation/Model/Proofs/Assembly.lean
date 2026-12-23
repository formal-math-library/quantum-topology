/-
The data of the circle form an anomaly-free modular object.
-/
import Canon.Lemmas.BordismPresentation.Model.CircleInputExists
import Canon.Lemmas.BordismPresentation.Model.Proofs.Anomaly
import Canon.Lemmas.BordismPresentation.Model.AssociatorUnique
import Canon.Lemmas.BordismPresentation.Model.Proofs.FoldZigzagLaws
import Canon.Lemmas.BordismPresentation.Model.Proofs.Modularity
import Canon.Lemmas.BordismPresentation.Model.Pentagon
import Canon.Lemmas.BordismPresentation.Model.Proofs.PivotalityShape
import Canon.Lemmas.BordismPresentation.Model.Proofs.RigidityLeft
import Canon.Lemmas.BordismPresentation.Model.Proofs.RigidityRight
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.BordismPresentation.Model.RigidityBridge
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The anomaly-free data of the circle

The data built from any input of the circle satisfy the pentagon, triangle, hexagon, zig-zag,
balance, twist, Rigidity, Ribbon, Pivotality, Modularity and anomaly relations.  So they form an
anomaly-free modular object, and they are the values of a model of the anomaly-free modular
presentation.

## Main results

* `BordismPresentation.Model.BuildInput.IsCircleInput.isAnomalyFree_data`: the data are
  anomaly-free.
* `BordismPresentation.Model.BuildInput.IsCircleInput.exists_model`: they are the values of a
  model.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented

noncomputable section

namespace BordismPresentation.Model.BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)

include hI

/-- **The built data form an anomaly-free modular object.** -/
theorem isAnomalyFree_data : I.data.IsAnomalyFree :=
  hI.isAnomalyFree hI.pentagon hI.triangle hI.hexagon hI.hexagon'
    (exists_iso_of_eq_ofDiffeo (Rigidity.exists_ofDiffeo_leftFrobeniusator hI))
    (exists_iso_of_eq_ofDiffeo (Rigidity.exists_ofDiffeo_frobeniusatorRight_of_isCircleInput hI))
    hI.leftZigzag_eta_epsilon hI.rightZigzag_eta_epsilon hI.leftZigzag_nu_mu hI.rightZigzag_nu_mu
    hI.firstLegClose hI.secondLegClose hI.modularity hI.anomaly

/-- The built data are the values of a model of the anomaly-free modular presentation. -/
theorem exists_model :
    ∃ φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1), dataOfModel φ = I.data :=
  ⟨modelOfData I.data hI.isAnomalyFree_data, rfl⟩

end BordismPresentation.Model.BuildInput.IsCircleInput
