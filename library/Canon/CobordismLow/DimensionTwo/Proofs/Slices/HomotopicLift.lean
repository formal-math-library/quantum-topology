/-
Pairs of homotopic maps.
-/
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv

/-!
# Pairs of homotopic maps

## Main results

* `CobordismLow.Slices.isHomotopic_lift`: pairs of homotopic maps to Kan complexes are homotopic.
-/

open CategoryTheory CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen

namespace CobordismLow.Slices

/-- Pairs of homotopic maps to Kan complexes are homotopic. -/
theorem isHomotopic_lift {A B B' : SSet.{0}} [SSet.KanComplex B] [SSet.KanComplex B']
    {f f' : A ⟶ B} {g g' : A ⟶ B'} (h : Canon.IsHomotopic f f') (h' : Canon.IsHomotopic g g') :
    Canon.IsHomotopic (CartesianMonoidalCategory.lift f g)
      (CartesianMonoidalCategory.lift f' g') := by
  obtain ⟨H, rfl, rfl⟩ := h.exists_homotopy
  obtain ⟨H', rfl, rfl⟩ := h'.exists_homotopy
  exact .of_homotopy (CartesianMonoidalCategory.lift H H') (comp_lift _ _ _) (comp_lift _ _ _)

end CobordismLow.Slices
