import Canon.CobordismSingularities.Proofs.Looping.Base
import Canon.CobordismSingularities.Proofs.Looping.Generator

/-!
# The step from one looping to the next

A map out of a pointed cell is determined by its value at the top element.  So when a map to the
bordisms with one direction fewer, read along the index functor of the delooping, takes a cell to
a cell, the two maps out of the pointed cells commute, and a target sees the map of the first
cell as an equivalence when the looped target sees that of the second as one.

## Main results

* `CobordismSingularities.Looping.isEquivFor_cellNat_of_looped`: the step.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Retract

noncomputable section

namespace CobordismSingularities.Looping

variable {N : ℕ}

/-- Two composites through diagrams read along a functor take one value at a vertex when the
four maps take the vertices to one another. -/
theorem app_comp_eq_app_comp_whiskerLeft {D E : Type} [SmallCategory D] [SmallCategory E]
    {F : D ⥤ E} {P X : D ⥤ SSet.{0}} {P' X' : E ⥤ SSet.{0}} (f : P ⟶ X) (L : X ⟶ F ⋙ X')
    (S : P ⟶ F ⋙ P') (g : P' ⟶ X') {i : D} {j : E} (a : j ⟶ F.obj i) {t : (P.obj i) _⦋0⦌}
    {t' : (P'.obj j) _⦋0⦌} {x : (X.obj i) _⦋0⦌} {x' : (X'.obj j) _⦋0⦌}
    (hf : (f.app i).app (op ⦋0⦌) t = x) (hg : (g.app j).app (op ⦋0⦌) t' = x')
    (hS : (S.app i).app (op ⦋0⦌) t = (P'.map a).app (op ⦋0⦌) t')
    (hL : (L.app i).app (op ⦋0⦌) x = (X'.map a).app (op ⦋0⦌) x') :
    ((f ≫ L).app i).app (op ⦋0⦌) t = ((S ≫ Functor.whiskerLeft F g).app i).app (op ⦋0⦌) t := by
  show (L.app i).app _ ((f.app i).app _ t) = (g.app (F.obj i)).app _ ((S.app i).app _ t)
  rw [hf, hS, hL, ← hg]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality a) (op ⦋0⦌)) t').symm

/-- **The step.**  Let `S` be a map from the pointed cell of a part `B'` of an arrow over `c` to
the delooped pointed cell of a part `B` of `c` which takes the top element to the top element,
and let `L` be a map of `A` to the delooping of `A'` taking the cell `p` to the cell `p'`.  If
`C` sees `S` and `L` as equivalences and the looped target sees the map of `p'` as one, then `C`
sees the map of `p` as one. -/
theorem isEquivFor_cellNat_of_looped {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)}
    (hC : IsTarget C) (hC' : IsTarget (loopTarget C)) {c : Fin N → SimplexCategory}
    {B : UnitPart c} {B' : UnitPart ((consFunctor N).obj (⦋1⦌, c))}
    (S : pointedCellDiagram.{0} B' ⟶ deloopIndex N ⋙ pointedCellDiagram.{0} B)
    (hS : IsEquivFor C S)
    (hSe : (S.app (arrowAt c)).app (op ⦋0⦌) B'.top =
      ((pointedCellDiagram.{0} B).map (cellArrow c)).app (op ⦋0⦌) B.top)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (L : Functor.uncurry.obj A ⟶ deloopIndex N ⋙ Functor.uncurry.obj A') (hL : IsEquivFor C L)
    (p : ((A.obj (1 : ℕ)).obj (op ((consFunctor N).obj (⦋1⦌, c)))) _⦋0⦌)
    (hp : B'.IsTrivialOn p) (p' : ((A'.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp' : B.IsTrivialOn p')
    (hpp' : (L.app (arrowAt c)).app (op ⦋0⦌) p =
      ((Functor.uncurry.obj A').map (cellArrow c)).app (op ⦋0⦌) p')
    (h : IsEquivFor (loopTarget C) (B.cellNat p' hp')) :
    IsEquivFor C (B'.cellNat p hp) := by
  have e : B'.cellNat p hp ≫ L = S ≫ Functor.whiskerLeft (deloopIndex N) (B.cellNat p' hp') := by
    exact UnitPart.hom_ext (app_comp_eq_app_comp_whiskerLeft _ L S _ (cellArrow c)
      (cellNat_app_top p hp) (cellNat_app_top p' hp') hSe hpp')
  exact IsEquivFor.of_comp_right hL
    (e ▸ hS.comp ((isEquivFor_whiskerLeft_iff_loopTarget hC hC' _).2 h))

end CobordismSingularities.Looping
