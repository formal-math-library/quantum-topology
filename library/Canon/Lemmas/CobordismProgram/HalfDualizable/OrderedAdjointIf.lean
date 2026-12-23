import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedLabels

/-!
# Adjoint pairs of the nerve of a category with ordered hom-sets

Inequalities `𝟙 ≤ l ≫ r` and `r ≫ l ≤ 𝟙` give a right adjoint in the nerve, read in the full
sub-(∞,2)-category on the two objects.

## Main results

* `CobordismProgram.HalfDualizableTarget.isRightAdjointArrow_of_le`,
  `CobordismProgram.HalfDualizableTarget.isRightAdjointHom_of_le`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram.HalfDualizableTarget

variable {C : OrderedCat}

/-- The points of two objects label the vertices by those objects. -/
theorem labelPoints_isAt (a b : C) :
    LabelMap.IsAt ![a, b] (labelPoints (orderedNerve.obj C) fun p =>
      ofTruncObj (orderedNerve.obj C) (![truncPoint a, truncPoint b] p)) :=
  fun _ => Fin.forall_fin_two.2
    ⟨ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl)),
      ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))⟩

variable {a b : C}

/-- The arrow of a morphism from `a` to `b`, with its labels, is its labelled chain. -/
theorem labelledArrow_truncArrow_zero_one (l : a ⟶ b) :
    labelledArrow (orderedNerve.obj C) ![truncPoint a, truncPoint b] 0 1 (truncArrow l) =
      (((labelledChains C ![a, b] _ (labelPoints_isAt a b)).app (op ⦋1⦌)).app (op ⦋0⦌)).app
        (op ⦋0⦌) (chainEdge (D := labelCat C ![a, b]) (x := (0 : Fin 2)) (y := (1 : Fin 2))
          (InducedCategory.homMk l)) :=
  map_truncArrow (labelPoints_isAt a b) (i := 0) (j := 1) l _ _ _ _ _
    (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))) rfl

/-- The arrow of a morphism from `b` to `a`, with its labels, is its labelled chain. -/
theorem labelledArrow_truncArrow_one_zero (r : b ⟶ a) :
    labelledArrow (orderedNerve.obj C) ![truncPoint a, truncPoint b] 1 0 (truncArrow r) =
      (((labelledChains C ![a, b] _ (labelPoints_isAt a b)).app (op ⦋1⦌)).app (op ⦋0⦌)).app
        (op ⦋0⦌) (chainEdge (D := labelCat C ![a, b]) (x := (1 : Fin 2)) (y := (0 : Fin 2))
          (InducedCategory.homMk r)) :=
  map_truncArrow (labelPoints_isAt a b) (i := 1) (j := 0) r _ _ _ _ _
    (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))) rfl

/-- **Inequalities of an adjunction give a right adjoint arrow of the nerve.** -/
theorem isRightAdjointArrow_of_le {l : a ⟶ b} {r : b ⟶ a} (hu : 𝟙 a ≤ l ≫ r)
    (hc : r ≫ l ≤ 𝟙 b) :
    IsRightAdjointArrow (orderedNerve.obj C) (truncArrow l) (truncArrow r) := by
  have h := CobordismLow.DualLink.isAdjointPair_map
    (labelledChains C ![a, b] _ (labelPoints_isAt a b))
    (isAdjointPair_doubleNerve (D := labelCat C ![a, b])
      (p := (0 : Fin 2)) (q := (1 : Fin 2)) (l := InducedCategory.homMk l)
      (r := InducedCategory.homMk r) hu hc)
  unfold IsRightAdjointArrow
  rw [labelledArrow_truncArrow_zero_one l, labelledArrow_truncArrow_one_zero r]
  exact h

/-- Inequalities of an adjunction give a right adjoint class of arrows. -/
theorem isRightAdjointHom_of_le {l : a ⟶ b} {r : b ⟶ a} (hu : 𝟙 a ≤ l ≫ r)
    (hc : r ≫ l ≤ 𝟙 b) :
    IsRightAdjointHom (orderedNerve.obj C) ((orderedHoFunctor C).map l)
      ((orderedHoFunctor C).map r) :=
  ⟨truncArrow l, truncArrow r, homMk_truncArrow l, homMk_truncArrow r,
    isRightAdjointArrow_of_le hu hc⟩

end CobordismProgram.HalfDualizableTarget
