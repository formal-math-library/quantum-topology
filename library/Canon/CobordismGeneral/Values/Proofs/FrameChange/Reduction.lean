import Canon.CobordismGeneral.Values.Proofs.Classes.Parameters

/-!
# Every member reached by a symmetry of the target diagram

When a family lands in a diagram with symmetries, and each component of its parameters has a
point whose member is one chosen member followed by a symmetry, a condition which all maps out of
the diagram satisfy at the chosen member holds at every member: apply it to the map composed with
the symmetry.

## Main results

* `CobordismGeneral.Values.classesOver_pointClasses_eq_univ_of_symmetries`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow CobordismLow.Local
open Canon (mapSpace)

namespace CobordismGeneral.Values

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y : Diagram N} {L : SSet.{0}}

/-- A condition on all maps out of a diagram at one map into it holds at that map followed by any
endomorphism of the diagram. -/
theorem classesOver_comp_eq_univ {T : Set (SSet.π₀ (mapSpace X (model C)))} {α : X ⟶ Y}
    (h : classesOver α T = Set.univ) {Y' : Diagram N} (φ : Y ⟶ Y') :
    classesOver (α ≫ φ) T = Set.univ := by
  rw [classesOver_comp, h]
  rfl

/-- **Reduction of parameters by symmetries.** If every component of the parameters has a point
at which the member is the chosen one followed by an endomorphism of the target, and every map
out of the target puts the chosen member in `T`, then every map puts all members in `T`. -/
theorem classesOver_pointClasses_eq_univ_of_symmetries (w : X ⋙ tensorRight L ⟶ Y)
    (T : Set (SSet.π₀ (mapSpace X (model C)))) (s₀ : L _⦋0⦌)
    (hrep : ∀ t : L _⦋0⦌, ∃ (s : L _⦋0⦌) (φ : Y ⟶ Y), SSet.π₀.mk s = SSet.π₀.mk t ∧
      insertParam X s ≫ w = (insertParam X s₀ ≫ w) ≫ φ)
    (h₀ : classesOver (insertParam X s₀ ≫ w) T = Set.univ) :
    classesOver w (pointClasses T L) = Set.univ := by
  rw [classesOver_pointClasses_eq_iInter w T id fun t ↦ ⟨t, rfl⟩]
  refine Set.iInter_eq_univ.2 fun t ↦ ?_
  obtain ⟨s, φ, hst, hs⟩ := hrep t
  rw [id, ← classesOver_insertParam_congr w T hst, hs]
  exact classesOver_comp_eq_univ h₀ φ

end CobordismGeneral.Values
