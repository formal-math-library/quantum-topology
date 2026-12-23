import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.EdgeOfSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageEdges
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderComplete

/-!
# Cells of the décalage from boxes

A rectangle with a new first vertex, a cell of the first row and a point over no labels which
agree exactly give a cell of the décalage at the unit with constant paths.  It commutes with the
operators and with maps of targets, and it lies over its cell of the first row.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.decalageCell`: **the cell of the décalage with constant paths.**
* `FusionFieldTheory.Codiagonal.decalageCell_map`, `decalageCell_decalageMap`: naturality.
* `FusionFieldTheory.Codiagonal.decalageCell_decalageProj`: its projection.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : ℕ) {K : SSet.{0}}

variable {C m} {q : Fin 2 → SimplexCategory}
  (x : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj q)))
  (y : K ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj q)))
  (p : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex))
  (ht : x ≫ (C.obj (m : SegalGamma)).map (shiftTail.app q).op =
    y ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app q).op)
  (hh : x ≫ (C.obj (m : SegalGamma)).map (shiftHead.app q).op =
    p ≫ (unitColumn C).app (Index.mk m q))

include ht hh in
/-- The two legs agree. -/
theorem decalageCell_spec :
    x ≫ (decalageLeg C).app (Index.mk m q) =
      lift y p ≫ (unitLeg C).app (Index.mk m q) := by
  refine (comp_lift x ((cellsMap C shiftTail).app (Index.mk m q))
    ((cellsMap C shiftHead).app (Index.mk m q))).trans ?_
  refine Eq.trans ?_ (lift_map y p ((cellsMap C rowCollapse).app (Index.mk m q))
    ((unitColumn C).app (Index.mk m q))).symm
  exact congrArg₂ (fun a b ↦ lift a b)
    ((congrArg (x ≫ ·) (cellsMap_app m shiftTail q)).trans
      (ht.trans (congrArg (y ≫ ·) (cellsMap_app m rowCollapse q)).symm))
    ((congrArg (x ≫ ·) (cellsMap_app m shiftHead q)).trans hh)

/-- **The cell of the décalage with constant paths.** -/
def decalageCell : K ⟶ ((decalage C).obj (m : SegalGamma)).obj (op q) :=
  hoPullback.lift (decalageCell_spec x y p ht hh)

/-- The projection of the cell. -/
theorem decalageCell_decalageProj :
    decalageCell x y p ht hh ≫ ((decalageProj C).app (m : SegalGamma)).app (op q) = y :=
  (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hoPullback.lift_snd _)).trans (lift_fst _ _)))

/-- Cells with constant paths are equal when their parts are. -/
theorem decalageCell_congr {x' : K ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj q))}
    {y' : K ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj q))}
    {p' : K ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)}
    {ht' : x' ≫ (C.obj (m : SegalGamma)).map (shiftTail.app q).op =
      y' ≫ (C.obj (m : SegalGamma)).map (rowCollapse.app q).op}
    {hh' : x' ≫ (C.obj (m : SegalGamma)).map (shiftHead.app q).op =
      p' ≫ (unitColumn C).app (Index.mk m q)}
    (hx : x = x') (hy : y = y') (hp : p = p') :
    decalageCell x y p ht hh = decalageCell x' y' p' ht' hh' :=
  hoPullback.lift_congr _ hx (by rw [hy, hp])

/-- Precomposition with a map of parameters. -/
theorem comp_decalageCell {K' : SSet.{0}} (k : K' ⟶ K) :
    k ≫ decalageCell x y p ht hh = decalageCell (k ≫ x) (k ≫ y) (k ≫ p)
      (by rw [Category.assoc, ht, Category.assoc]) (by rw [Category.assoc, hh, Category.assoc]) :=
  (hoPullback.comp_lift _ k).trans (hoPullback.lift_congr _ rfl (comp_lift _ _ _))

/-- The cell moves with the operators. -/
theorem decalageCell_map {q' : Fin 2 → SimplexCategory} (u : q' ⟶ q)
    {ht' : (x ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map u).op) ≫
        (C.obj (m : SegalGamma)).map (shiftTail.app q').op =
      (y ≫ (C.obj (m : SegalGamma)).map (rowLevels.map u).op) ≫
        (C.obj (m : SegalGamma)).map (rowCollapse.app q').op}
    {hh' : (x ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map u).op) ≫
        (C.obj (m : SegalGamma)).map (shiftHead.app q').op =
      p ≫ (unitColumn C).app (Index.mk m q')} :
    decalageCell x y p ht hh ≫ ((decalage C).obj (m : SegalGamma)).map u.op =
      decalageCell (x ≫ (C.obj (m : SegalGamma)).map (shiftLevels.map u).op)
        (y ≫ (C.obj (m : SegalGamma)).map (rowLevels.map u).op) p ht' hh' := by
  let v : (Index.mk m q) ⟶ ((Index.mk m q') : Index 2) := (𝟙 _, u.op)
  change decalageCell x y p ht hh ≫ hoPullback.map _ _ _ ((decalageLeg C).naturality v).symm
    ((unitLeg C).naturality v).symm = _
  refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ ?_ ?_)
  · exact congrArg (x ≫ ·) (CosliceTwo.cellsAt_map C shiftLevels _ u.op)
  · change lift y p ≫ ((cellsAt C rowLevels).map v ⊗ₘ 𝟙 _) = _
    rw [lift_map, Category.comp_id]
    exact congrArg (lift · p) (congrArg (y ≫ ·) (CosliceTwo.cellsAt_map C rowLevels _ u.op))

variable {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The cell moves with maps of targets. -/
theorem decalageCell_decalageMap (F : C ⟶ C')
    {ht' : (x ≫ (F.app (m : SegalGamma)).app _) ≫
        (C'.obj (m : SegalGamma)).map (shiftTail.app q).op =
      (y ≫ (F.app (m : SegalGamma)).app _) ≫
        (C'.obj (m : SegalGamma)).map (rowCollapse.app q).op}
    {hh' : (x ≫ (F.app (m : SegalGamma)).app _) ≫
        (C'.obj (m : SegalGamma)).map (shiftHead.app q).op =
      (p ≫ (F.app ((0 : ℕ) : SegalGamma)).app (op pointIndex)) ≫
        (unitColumn C').app (Index.mk m q)} :
    decalageCell x y p ht hh ≫ ((decalageMap F).app (m : SegalGamma)).app (op q) =
      decalageCell (x ≫ (F.app (m : SegalGamma)).app _) (y ≫ (F.app (m : SegalGamma)).app _)
        (p ≫ (F.app ((0 : ℕ) : SegalGamma)).app (op pointIndex)) ht' hh' := by
  change decalageCell x y p ht hh ≫ hoPullback.map _ _ _
    (NatTrans.congr_app (decalageLeg_cellsOf F) (Index.mk m q))
    (NatTrans.congr_app (unitLeg_cellsOf F) (Index.mk m q)) = _
  refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ rfl ?_)
  exact lift_map _ _ _ _

end FusionFieldTheory.Codiagonal
