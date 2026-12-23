/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.Ascents
import Canon.Lemmas.CircleCore.States.Isotopies

/-!
# Values of isotopic states

Two surfaces with states below them have the same value along them if one may be moved to the other
with its state, while nothing moves at the two ends.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open AdditionalLemmas.Discs (Filled)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {B : Type*} [Category* B]
  (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B) {r w : Filled f 1 0 0}

/-- **The value along a surface does not change when the surface moves** with the state. -/
theorem Ascent.value_eq_of_isMovingState (q : Fin 2 → Ascent r w) {P : Discs.SurfaceFamily 1}
    (hs : ∀ k, (P.colouring k).bordism 0 = (q k).chain.bordism)
    {t : (((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋2⦌)).obj (op (zeroIndex 1))) _⦋1⦌}
    (ht : IsMovingState P (fun k => (q k).chain.cell) t) (d : SheetOver r.bordism)
    (e : SheetOver w.bordism) : (q 0).value h F d e = (q 1).value h F d e :=
  levelAt_eq_of_isMovingState hs ht h F (fun k => objMap_bordism (q k).top)
    (fun k => objMap_bordism (q k).low) (fun k => (q k).sheet) d e (fun k => map_cell (q k).top)
    fun k => map_cell (q k).low

end AdditionalLemmas.CircleCore

end
