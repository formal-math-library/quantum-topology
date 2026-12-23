import Canon.Export.CGP.SpherePresentation

/-!
# Induction on surgery presentations of the 3-sphere

Statement that a property of surgery presentations of the 3-sphere that respects the steps and
holds for empty links holds for all, and that every presentation reduces to an empty link.
-/

namespace Export

/-- **Induction on steps.** Let `Q` be a property of surgery presentations of the 3-sphere that
holds when the link has no component, passes from `B` back to `A` when `A` passes to `B` by an
isotopy step, and is shared by presentations that differ by a unit-circle step.  Then `Q` holds
for every presentation.  Equivalently, every presentation is joined to one with no component by a
finite chain of isotopy steps and unit-circle steps in either direction.

Catalogue: qt-thm-w-export-spheresurgery-induction-on-steps -/
theorem sphereSurgery_induction_on_steps :
    (∀ Q : SpherePresentation → Prop,
      (∀ A : SpherePresentation, A.components = 0 → Q A) →
      (∀ A B : SpherePresentation, A.IsIsotopyStep B → Q B → Q A) →
      (∀ A B : SpherePresentation, A.IsUnitCircleStep B → (Q A ↔ Q B)) →
      ∀ A : SpherePresentation, Q A) ∧
    ∀ A : SpherePresentation, ∃ E : SpherePresentation, E.components = 0 ∧
      Relation.EqvGen (fun X Y : SpherePresentation => X.IsIsotopyStep Y ∨ X.IsUnitCircleStep Y)
        A E := sorry

end Export
