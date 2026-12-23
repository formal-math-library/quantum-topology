import Canon.CobordismSingularities.Proofs.Looping.SuspensionCells
import Canon.CobordismSingularities.Structured.Proofs.Looping.SourceTower

/-!
# The suspended cone is the half cell

The map out of the iterated suspension takes the suspended cone on the end of the half-interval
to the standard half cell, on the nose.  Both cells are seen as equivalences by targets with
duals, so by cancellation the map is one too.

## Main results

* `CobordismSingularities.Looping.headTuple_halfCellAt`: one thickening of a half cell is one.
* `CobordismSingularities.Looping.sourceTower_towerCell`: the value at the suspended cone.
* `CobordismSingularities.Looping.isEquivFor_sourceTower`: **the maps out of the iterated
  suspensions are seen as equivalences.**
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Test (forgetStratum isPointLink_halfIntervalEnd)
open CobordismSingularities.Collar (sourceSub frontIntervals_succ frontGraph_succ cellShape
  thickenGraph cons_half_mem_boxFamily thickenIntervals_succ)

noncomputable section

namespace CobordismSingularities.Looping

variable {m c d : ℕ}

/-- **One thickening of a half cell is a half cell.** -/
theorem headTuple_halfCellAt {K : Fin d → SimplexCategory} (hd : c + (m + 1) = d)
    (hd' : c + 1 + (m + 1) = d + 1) (e : K = morphismIndex d (c + 1))
    (e' : arrowOver K = morphismIndex (d + 1) (c + 1 + 1)) :
    headTuple (k := fun i => (arrowOver K i).len) OrderHom.id (halfCellAt (m := m) hd e) =
      halfCellAt (m := m) hd' e' := by
  have hI : headIntervals (k := fun i => (arrowOver K i).len) OrderHom.id
      (halfCellAt (m := m) hd e).1.1.1 = (halfCellAt (m := m) hd' e').1.1.1 := by
    refine Eq.trans ?_ (frontIntervals_succ (cellShape 0) c fun i => (arrowOver K i).len).symm
    funext i
    induction i using Fin.cases with
    | zero => exact IntSimplex.ext rfl rfl
    | succ i =>
      exact (headIntervals_succ (k := fun i => (arrowOver K i).len) _ _ i).trans
        (thickenIntervals_succ (k := fun i => (arrowOver K i).len) _ i).symm
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun β => ?_)))
  show headGraph (k := fun i => (arrowOver K i).len) OrderHom.id _
      (Collar.frontGraph hd '' _) = Collar.frontGraph hd' '' _
  rw [frontGraph_succ hd hd', Set.image_comp]
  refine Set.inter_eq_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  have hb : w.1.1.2 ∈ boxFamily (halfCellAt (m := m) hd e).1.1.1 :=
    StableBdryTuple.subset_box (halfCellAt (m := m) hd e).1 β hw
  refine (congrArg (fun I => (thickenGraph w).1.1.2 ∈ boxFamily I)
    (hI.trans (frontIntervals_succ (cellShape 0) c fun i => (arrowOver K i).len))).mpr ?_
  exact (cons_half_mem_boxFamily Nat.one_pos _).2 hb

variable (m) in
/-- The map given by the cone on the end of the half-interval. -/
abbrev halfEndCone :
    pointedCellDiagram.{0} (UnitPart.outOfUnit (halfEndDatum m).coneDirection
      (morphismIndex (m + 1) (0 + 1))) ⟶ Functor.uncurry.obj (halfEndDatum m).bord :=
  (UnitPart.outOfUnit (halfEndDatum m).coneDirection (morphismIndex (m + 1) (0 + 1))).cellNat
    ((halfEndDatum m).cone (halfIntervalEnd m).singularLabel)
    ((halfEndDatum m).isTrivialOn_cone (halfIntervalEnd m).singularLabel)

/-- **The suspended cone goes to the half cell.** -/
theorem sourceTower_towerCell (m i : ℕ) :
    (((suspTower (halfEndCone m) i ≫ sourceTower m i).app
        (topIndex (towerIndex (morphismIndex (m + 1) (0 + 1)) i))).app (op ⦋0⦌)
        (towerPart (UnitPart.outOfUnit (halfEndDatum m).coneDirection
          (morphismIndex (m + 1) (0 + 1))) i).top).1 =
      halfCellAt (m := m) (Nat.add_comm i (m + 1)) (morphismIndex_out_eq (m + 1) i).symm := by
  induction i with
  | zero =>
    show ((Functor.uncurry.map (forgetStratum (X := (halfEndDatum m).toShape)
      (isPointLink_halfIntervalEnd m))).app _).app _
        (((halfEndCone m).app _).app _ _) = _
    refine Eq.trans (congrArg _ (cellNat_app_top _ _)) ?_
    exact forgetStratum_cone (halfEndDatum m) (isPointLink_halfIntervalEnd m) _ (Nat.zero_add _)
  | succ i ih =>
    refine Eq.trans (congrArg (fun y => (((sourceTower m (i + 1)).app _).app _ y).1)
      (suspTower_app_top _ i)) ?_
    refine Eq.trans (congrArg
      (headTuple (k := fun j => (arrowOver (towerIndex (morphismIndex (m + 1) (0 + 1)) i) j).len)
        OrderHom.id) ih)
      (headTuple_halfCellAt (Nat.add_comm i (m + 1)) _ (morphismIndex_out_eq (m + 1) i).symm _)

/-- A target with duals sees a half cell at another name of its index as an equivalence. -/
theorem isEquivFor_cellHom_halfCellAt {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (hd : c + (m + 1) = d)
    {K : Fin d → SimplexCategory} (e : K = morphismIndex d (c + 1)) {B : UnitPart K}
    (hB : B = UnitPart.outOfUnit ⟨c, by omega⟩ K)
    (hp : halfCellAt (m := m) hd e ∈
      (B.trivialCells (Functor.uncurry.obj (PBordFrBdryGamma m d))).obj (op ⦋0⦌)) :
    IsEquivFor C (B.cellHom (F := Functor.uncurry.obj (PBordFrBdryGamma m d))
      (halfCellAt (m := m) hd e) hp) := by
  subst e hB
  exact (congrArg (IsEquivFor C) (UnitPart.cellNat_eq_cellHom (A := PBordFrBdryGamma m d) _
    (Collar.isTrivialOn_halfTuple hd _) hp)).mp (isEquivFor_cellNat_halfCell hC hD hd)

/-- **The maps out of the iterated suspensions are seen as equivalences** by targets with
duals. -/
theorem isEquivFor_sourceTower (m i : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1 + i)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (sourceTower m i) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have h1 : IsEquivFor C (suspTower (halfEndCone m) i) :=
    isEquivFor_suspTower m.succ_pos _
      (fun _ hC hD => isEquivFor_cellNat_halfIntervalEndCone hC hD) i C hC hD
  refine IsEquivFor.of_comp_left h1 ?_
  refine IsEquivFor.of_comp_right (Collar.isEquivFor_sourceSub_ι m _ hT) ?_
  have hi : 0 + i < m + 1 + i := by omega
  have hp := UnitPart.app_top_mem
    ((suspTower (halfEndCone m) i ≫ sourceTower m i) ≫ (sourceSub m (m + 1 + i)).ι)
  have hval := sourceTower_towerCell m i
  rw [show (suspTower (halfEndCone m) i ≫ sourceTower m i) ≫ (sourceSub m (m + 1 + i)).ι =
      (towerPart (UnitPart.outOfUnit (halfEndDatum m).coneDirection
        (morphismIndex (m + 1) (0 + 1))) i).cellHom _ hp from
    UnitPart.hom_ext (UnitPart.cellHom_app_top _ hp).symm]
  have key : ∀ q (hq : q ∈ ((towerPart (UnitPart.outOfUnit (halfEndDatum m).coneDirection
      (morphismIndex (m + 1) (0 + 1))) i).trivialCells
        (Functor.uncurry.obj (PBordFrBdryGamma m (m + 1 + i)))).obj (op ⦋0⦌)),
      q = halfCellAt (m := m) (Nat.add_comm i (m + 1)) (morphismIndex_out_eq (m + 1) i).symm →
      IsEquivFor C (UnitPart.cellHom _ q hq) := by
    rintro q hq rfl
    exact isEquivFor_cellHom_halfCellAt hC hD _ _
      ((towerPart_outOfUnit _ _ i hi).trans
        (congrArg (UnitPart.outOfUnit · _) (Fin.ext (Nat.zero_add i)))) hq
  exact key _ hp hval

end CobordismSingularities.Looping
