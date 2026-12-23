import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Homotopy pullback squares with a fibration into the base

Over Kan complexes, with a Kan fibration among the two sides into the base, a square is a homotopy
pullback square exactly when its map into the strict fibre product is a weak equivalence.

## Main statements

* `CobordismProgram.isHomotopyPullback_iff_pullbackLift`
-/

open CategoryTheory HigherCat Simplicial Limits HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismProgram

universe u

variable {W X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
  {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration f]

/-- A square over Kan complexes with a fibration into the base is a homotopy pullback exactly
when its map into the fibre product is a weak equivalence. -/
theorem isHomotopyPullback_iff_pullbackLift (w : a ≫ f = b ≫ g) :
    IsHomotopyPullback a b f g ↔ IsWeakEquivalence (pullback.lift a b w) := by
  have hP : IsWeakEquivalence (hoPullback.lift (f := f) (g := g) pullback.condition) :=
    isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback f g)
  have e : hoPullback.lift w =
      pullback.lift a b w ≫ hoPullback.lift (f := f) (g := g) pullback.condition := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (pullback.lift_fst a b w).symm (pullback.lift_snd a b w).symm
  rw [isHomotopyPullback_iff w, e]
  exact ⟨fun h => IsWeakEquivalence.of_comp_right hP h, fun h => h.comp hP⟩

end CobordismProgram
