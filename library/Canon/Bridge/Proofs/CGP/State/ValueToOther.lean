/-
Values of decorated cobordisms between surfaces without points and of their copies.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.ValueCompatible
import Canon.Bridge.Proofs.CGP.State.ValueModification.ExtendedValue
import Canon.Bridge.Proofs.CGP.State.ValueTranslation

/-!
# The values of the copy of a decorated cobordism

At a level not divisible by `4`, the values of a decorated cobordism between surfaces without
points are those of its copy in the other part of the library with both ends made the empty surface.

## Main results

* `CGP.DecoratedCobordism.isValue_iff_toOther`
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP.DecoratedCobordism

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {E E' : DecoratedSurface r}
  [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]

/-- **The values of a decorated cobordism are those of its copy**, when it has one. -/
theorem isValue_iff_toOther (hr : ¬ 4 ∣ r) (X : DecoratedCobordism E E')
    (hex : ∃ z, X.IsValue z) (z : ℂ) :
    X.IsValue z ↔ ((X.toOther.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
      E'.toOtherEmpty).IsZValue z :=
  X.isReading_toOther.isValue_iff hr
    (fun _ hcon hadm => fun {_ _ _ _ _ _ _} _ {_ _} h hZ {_} hx =>
      h.isExtendedCGPInvariant hZ hcon hadm (hZ.isCompatible_of hadm.1) hx)
    hex z

end CGP.DecoratedCobordism

end
