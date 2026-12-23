/-
The cells with no steps in the first direction are essentially constant.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridSquareLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ConstantTargets
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitPins
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance

/-!
# Cells without steps in the first direction

In a symmetric monoidal complete Segal space the levels with no steps in the first direction are
essentially constant, so every map of their cells is a weak equivalence, and chains are invisible
to them and to their pairs.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_map_stepCells`: their maps are weak equivalences.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_map_stepPairs`: so are those of their pairs.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_precomp_atChain_stepPairs`: **chains are
  invisible to their pairs.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)

include hZ in
/-- The maps of cells with no steps in the first direction are weak equivalences. -/
theorem isWeakEquivalence_map_stepCells (m : ℕ) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') : Canon.IsWeakEquivalence ((stepCells Z m ⦋0⦌).map u) := by
  let g : (stepPlace ⦋0⦌).obj q'.unop ⟶ (stepPlace ⦋0⦌).obj q.unop := (stepPlace ⦋0⦌).map u.unop
  have h : IsWeakEquivalence ((Z.level m).map g.op) := by
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_level_toZero hZ m _ rfl)
      (f := (Z.level m).map (toZero ((stepPlace ⦋0⦌).obj q.unop)).op) ?_
    rw [← Functor.map_comp, ← op_comp,
      show g ≫ toZero _ = toZero ((stepPlace ⦋0⦌).obj q'.unop) from hom_zeroIndex_ext _ _]
    exact isWeakEquivalence_level_toZero hZ m _ rfl
  exact (Bridge.isWeakEquivalence_iff _).2 h

include hZ in
/-- The maps of pairs of cells with no steps in the first direction are weak equivalences. -/
theorem isWeakEquivalence_map_stepPairs (m : ℕ) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') :
    Canon.IsWeakEquivalence ((stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).map u) :=
  (isWeakEquivalence_map_stepCells hZ m u).tensorHom (isWeakEquivalence_map_stepCells hZ m u)

include hZ in
/-- **Chains are invisible to pairs of cells with no steps in the first direction.** -/
theorem isWeakEquivalence_precomp_atChain_stepPairs (hZ' : Canon.IsInjectivelyFibrant Z) (m : ℕ)
    (A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (e : Fin 2) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (atChain e A)
      (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌)) :=
  isWeakEquivalence_precomp_atChain
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
      (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌))
    (fun u ↦ isWeakEquivalence_map_stepPairs hZ m u) A e

end FusionFieldTheory.CosliceTwo
