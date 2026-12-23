import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.HigherCat.NUple

/-!
# Slices of bordisms without critical points

A framed surface on which the last time has no critical point is cut by a level of that time in
a curve, with a framing and with the direction of the differential of the last time in the
coordinates of the frame.  So such surfaces are read as bordisms in one direction whose framings
are coloured by the nonzero vectors of the plane.

## Main definitions

* `CobordismLow.Slices.forgetLast`: indices in two directions read as indices in one.
* `CobordismLow.Slices.Directions`: the nonzero vectors of the plane.
* `CobordismLow.Slices.colouredFrameType X`: framings of curves coloured by a space.
-/

open CategoryTheory HigherCat Canon.Bordism

namespace CobordismLow.Slices

/-- The index in one direction under an index in two directions. -/
abbrev forgetLast : Local.Index 2 ⥤ Local.Index 1 :=
  (𝟭 SegalGamma).prod (initFunctor 1).op

/-- The nonzero vectors of the plane: the values of the differential of the last time on a frame
at a regular point. -/
abbrev Directions : Type := {b : Fin 2 → ℝ // b ≠ 0}

/-- Framings of curves, coloured by a space. -/
noncomputable abbrev colouredFrameType (X : Type) [TopologicalSpace X] : FieldType 1 :=
  Opens.colouredType (frameType 1 1) (fun (_ : X) _ ↦ True) fun _ _ _ _ ↦ trivial

end CobordismLow.Slices
