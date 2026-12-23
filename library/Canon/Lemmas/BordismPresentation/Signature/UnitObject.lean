/-
The unit object of a componentwise signature bicategory of bordisms is empty.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.Bordism.CellLaws

/-!
# The unit object

* `BordismPresentation.Signature.isEmpty_manifold_unit`: its manifold has no point.
* `BordismPresentation.Signature.isEmpty_bounding_unit`: nor has its bounding surface.
-/

open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Signature

variable (B : Bordism.ComponentwiseSignatureBordismBicategory)

/-- The manifold of the unit object has no point. -/
theorem isEmpty_manifold_unit :
    IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold.carrier := by
  rw [B.cells.obj_monoidal.2]
  infer_instance

/-- The bounding surface of the unit object has no point. -/
theorem isEmpty_bounding_unit :
    IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).bounding.carrier :=
  ⟨fun w => (isEmpty_manifold_unit B).false
    ((B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).componentwise.1 w).choose⟩

end BordismPresentation.Signature
