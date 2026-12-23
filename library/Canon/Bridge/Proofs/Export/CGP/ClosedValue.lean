/-
Uniqueness of the values of decorated cobordisms between surfaces without points.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Exists
import Canon.Bridge.Proofs.CGP.State.ValueToOther

/-!
# One value for each closed decorated cobordism

A closed decorated cobordism has a value, and its values are those of its copy in the other
part of the library, which has exactly one.

## Main results

* `Export.existsUnique_isValue_of_isEmpty`
-/

noncomputable section

namespace Export

/-- At a level not divisible by `4`, a decorated cobordism between surfaces without points has
exactly one value. -/
theorem existsUnique_isValue_of_isEmpty {r : ℕ} [NeZero r] [r.AtLeastTwo] (hr : ¬ 4 ∣ r)
    {E E' : CGP.DecoratedSurface r} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (X : CGP.DecoratedCobordism E E') : ∃! z, X.IsValue z := by
  obtain ⟨z, hz⟩ := X.exists_isValue hr
  exact ⟨z, hz, fun y hy ↦
    (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr _).unique
      ((X.isValue_iff_toOther hr ⟨z, hz⟩ y).1 hy) ((X.isValue_iff_toOther hr ⟨z, hz⟩ z).1 hz)⟩

end Export
