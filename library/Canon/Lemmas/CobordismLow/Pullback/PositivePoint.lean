import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.CobordismLow.Framed.SymmetricMonoidal
import Canon.Lemmas.CobordismLow.Pullback.Adjoints
import Canon.Lemmas.CobordismLow.Zigzag.Cusps

/-!
# The positive point is fully dualizable

Every framed 1-bordism has a right and a left adjoint, so it has all adjoints. The positive point
has the negative one as dual, so it is fully dualizable in the framed bordism bicategory.

## Main results

* `CobordismLow.FramedBordism.hasAllAdjoints`: framed 1-bordisms have all adjoints.
* `CobordismLow.isFullyDualizableObject_positive`: the positive point is fully dualizable.
-/

open CategoryTheory Bicategory

namespace CobordismLow

/-- Framed 1-bordisms have all adjoints. -/
theorem FramedBordism.hasAllAdjoints {X Y : FramedPoints} (f : X ⟶ Y) : HasAllAdjoints f := by
  refine ⟨fun _ _ _ ↦ True, fun _ _ g _ ↦ ?_, trivial⟩
  obtain ⟨⟨r, hr⟩, l, hl⟩ := exists_adjoints g
  exact ⟨⟨l, trivial, hl⟩, r, trivial, hr⟩

/-- The positive point is fully dualizable in the framed bordism bicategory: the elbow and its
reflection make the negative point its dual, and both have all adjoints. -/
theorem isFullyDualizableObject_positive :
    framedBord.monoidal.IsFullyDualizableObject FramedPoints.positive := by
  obtain ⟨e, c, ⟨α⟩, ⟨β⟩⟩ := exists_cusp_isos
  exact ⟨⟨FramedPoints.positive, FramedPoints.negative, e, c, α, β⟩, rfl,
    FramedBordism.hasAllAdjoints e, FramedBordism.hasAllAdjoints c⟩

end CobordismLow
