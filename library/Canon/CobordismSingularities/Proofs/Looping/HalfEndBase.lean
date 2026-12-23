import Canon.CobordismSingularities.Proofs.Assembly.Pairs
import Canon.CobordismSingularities.Proofs.Looping.Export
import Canon.CobordismSingularities.Test.Proofs.Assembly

/-!
# The end of the half-interval with no looped direction

For a datum of length one whose link is the framed point, forgetting the stratum takes the cone to
the half cell, on the nose, and is a levelwise weak equivalence.  So targets with duals see the map
out of the pointed cell given by the cone as an equivalence, and that given by the standard framed
point too.

## Main results

* `CobordismSingularities.Looping.isEquivFor_cellNat_cone`: the cone on the point.
* `CobordismSingularities.Looping.isEquivFor_cellNat_halfIntervalEndCone`: the cone on the end of
  the half-interval.
* `CobordismSingularities.Looping.isEquivFor_cellNat_standardPoint`: the framed point.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Retract
open CobordismSingularities.Collar
open CobordismSingularities.Test (forgetStratum IsPointLink unlabel_coneGraphs
  isWeakEquivalence_forgetStratum)

noncomputable section

namespace CobordismSingularities.Looping

variable {n : ℕ} (X : SingularityDatum (n + 1) 1) (hX : IsPointLink X.toShape)
  (x : X.Label (Fin.last 1)) [Unique (X.toShape.Label 0)]
  [Unique (X.toShape.Label (0 : Fin 1).succ)]

include hX

/-- **Forgetting the stratum takes the cone on the point to the half cell.** -/
theorem forgetStratum_cone (hd : 0 + (n + 1) = n + 1) :
    cellImage (A := PBordFrBdryGamma n (n + 1)) (forgetStratum (X := X.toShape) hX) (X.cone x) =
      halfCell (m := n) (c := 0) hd := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun β => ?_)))
  · refine Eq.trans ?_ (halfTuple_intervals hd fun _ : Fin 1 => (0 : ℝ)).symm
    rw [frontIntervals_zero]
    funext i
    show coneIntervals (n + 1) 0 i = _
    simp only [coneIntervals, cellShape]
    split_ifs <;> first | rfl | omega
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    show _ = frontGraph hd '' _
    rw [frontGraph_zero, Set.image_id]
    exact unlabel_coneGraphs X hX x

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- **The cone on the point classifies arrows out of the unit**: targets with duals see the map
out of the pointed cell given by it as an equivalence. -/
theorem isEquivFor_cellNat_cone
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C ((UnitPart.outOfUnit X.coneDirection (morphismIndex (n + 1) (0 + 1))).cellNat
      (X.cone x) (X.isTrivialOn_cone x)) := by
  have hd : 0 + (n + 1) = n + 1 := Nat.zero_add _
  have key : ∀ q (hq : (UnitPart.outOfUnit X.coneDirection
      (morphismIndex (n + 1) (0 + 1))).IsTrivialOn (A := PBordFrBdryGamma n (n + 1)) q),
      q = halfCell (m := n) (c := 0) hd →
      IsEquivFor C ((UnitPart.outOfUnit X.coneDirection
        (morphismIndex (n + 1) (0 + 1))).cellNat q hq) := by
    rintro q hq rfl
    exact isEquivFor_cellNat_halfCell hC hD hd
  have hq : (UnitPart.outOfUnit X.coneDirection
      (morphismIndex (n + 1) (0 + 1))).IsTrivialOn (A := PBordFrBdryGamma n (n + 1))
      (cellImage (A := PBordFrBdryGamma n (n + 1)) (forgetStratum (X := X.toShape) hX)
        (X.cone x)) := by
    rw [forgetStratum_cone X hX x hd]
    exact isTrivialOn_halfTuple hd _
  have hf : IsEquivFor C (Functor.uncurry.map (forgetStratum (X := X.toShape) hX)) :=
    .of_isLocal (isLocal_of_levelwise fun d => isWeakEquivalence_forgetStratum hX d.1 d.2)
      (isTarget_of_isSymmetricMonoidalComplete hC)
  have h := key _ hq (forgetStratum_cone X hX x hd)
  rw [← cellNat_comp (forgetStratum (X := X.toShape) hX) _ (X.cone x)
    (X.isTrivialOn_cone x) hq] at h
  exact IsEquivFor.of_comp_right hf h

omit hX

/-- **The cone on the end of the half-interval classifies arrows out of the unit.** -/
theorem isEquivFor_cellNat_halfIntervalEndCone (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEquivFor C ((UnitPart.outOfUnit (halfIntervalEnd n).datum.coneDirection
      (morphismIndex (n + 1) (0 + 1))).cellNat
        ((halfIntervalEnd n).datum.cone (halfIntervalEnd n).singularLabel)
        ((halfIntervalEnd n).datum.isTrivialOn_cone (halfIntervalEnd n).singularLabel)) :=
  let X : SingularityDatum (n + 1) 1 := (halfIntervalEnd n).datum
  have : Unique (X.toShape.Label 0) := Test.uniqueLabelZero (halfIntervalEnd n)
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := Test.uniqueLabelOne (halfIntervalEnd n)
  isEquivFor_cellNat_cone X (Test.isPointLink_halfIntervalEnd n) _ hC hD

/-- **The standard framed point classifies objects**: targets with duals see the map out of the
pointed cell given by it as an equivalence. -/
theorem isEquivFor_cellNat_standardPoint (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C ((UnitPart.looped 0 (zeroIndex (n + 1))).cellNat (PBordFrGamma.point (n + 1))
      (isTrivialOn_looped_zero (PBordFrGamma.point (n + 1)))) :=
  isEquivFor_cellNat_looped_zero (isTarget_of_isSymmetricMonoidalComplete hC) _
    (isEquivFor_pointElement hC hD)

end CobordismSingularities.Looping
