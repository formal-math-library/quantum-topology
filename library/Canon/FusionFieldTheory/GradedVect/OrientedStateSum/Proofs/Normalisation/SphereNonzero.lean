/-
The vector of a closed surface whose cell is not null.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.NullHoms

/-!
# A vector which is not zero

The vector of a closed surface is its cell, read by an equivalence and moved along isomorphisms,
so it is zero only if the cell is null.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.closedVector_ne_zero`: **a cell which is not null
  gives a vector which is not zero.**
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Handles (IsNullHom isNullHom_iff_eq_zero)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C] {one : C} {n : ℕ}
  {D : NUpleSimplicialSpace.{0} (n + 1)} (Λ : hoCat D ⥤ C)
  {R : (V.pointObj (hW := hW) p ⟶ V.pointEnd p) ⥤ C} [R.IsEquivalence]
  {E : (V.pointObj (hW := hW) p ⟶ V.pointObj p) ⥤ C}
  (ν : postcomp (V.pointObj (hW := hW) p) (V.pointCircle p) ⋙ R ⟶ E) [IsIso ν]
  (u : one ⟶ R.obj (V.pointCircle (hW := hW) p)) [IsIso u]
  {W : SSet.{0}} {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
  (f : W ⟶ D.obj (op (zeroIndex (n + 1))))
  (θ : ∀ c, E.obj (V.closedSide (hW := hW) hj c) ⟶ Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)))
  (c : W _⦋0⦌) [IsIso (θ c)]

/-- **A cell which is not null gives a vector which is not zero.** -/
theorem closedVector_ne_zero (h : ¬IsNullHom (V.closedHom (hW := hW) hj c)) :
    V.closedVector Λ ν u hj f θ c ≠ 0 := by
  intro h₀
  refine h ((IsNullHom.map_iff R).1 (isNullHom_iff_eq_zero.2 ?_))
  refine (cancel_mono (ν.app (V.closedSide hj c) ≫ θ c)).1 ((cancel_epi u).1 ?_)
  exact h₀.trans ((congrArg (u ≫ ·) zero_comp).trans comp_zero).symm

end FusionFieldTheory.CosliceTwo.SquareValues
