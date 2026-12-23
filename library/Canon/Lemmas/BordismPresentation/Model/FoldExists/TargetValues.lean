/-
The target face of a fold in the coordinates of its pieces.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Bordism

/-!
# The target face of a fold

At depth zero the collar of the target of a fold runs along the upper edges of the two squares,
the first half left of the middle and the second one right of it, and along the ends `1` and `0`
of the middle piece.

## Main results

* `BordismPresentation.Fold.foldTargetCollar_zero_glueL_inCollar`, `…_outCollar`, `…_mid`: the
  first half of the face.
* `BordismPresentation.Fold.foldTargetCollar_zero_glueR_inCollar`, `…_outCollar`, `…_mid`: the
  second half.
-/

open Set BordismB
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A point of the upper edge of a square piece is determined by its position and base point. -/
theorem endTop_zero_eq {X : ClosedOrientedManifold m} {z : (BordismB.cylinder X).carrier}
    {a : Icc (0 : ℝ) 1 × (BordismB.cylinder X).carrier} {w : ℝ}
    (hpos : squarePos a = (1, w)) (hz : ((cylinderDiffeomorph X z).1 : ℝ) = w)
    (hbase : squareBase a = (cylinderDiffeomorph X z).2) : endTop X (halfLineMk 0, z) = a := by
  have ha : (a.1 : ℝ) = 1 := congrArg Prod.fst hpos
  have h : z = a.2 := (cylinderDiffeomorph X).injective
    (Prod.ext (Subtype.ext (hz.trans (congrArg Prod.snd hpos).symm)) hbase.symm)
  rw [h, endTop_zero ha]

/-- The high slab at depth zero is the end `1`. -/
theorem highSlab_zero {X : Type} (x : X) : highSlab X (halfLineMk 0, x) = (right, x) := by
  rw [highSlab, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
  exact Prod.ext (Subtype.ext
    ((cylinderOutCollar_fst_eq_one_iff (halfLineMk 0, x)).2 halfLineMk_zero_val)) rfl

/-- The low slab at depth zero is the end `0`. -/
theorem lowSlab_zero {X : Type} (x : X) : lowSlab X (halfLineMk 0, x) = (left, x) := by
  rw [lowSlab, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
  exact Prod.ext (Subtype.ext
    ((cylinderInCollar_fst_eq_zero_iff (halfLineMk 0, x)).2 halfLineMk_zero_val)) rfl

variable (S : BordismB M N) [Nonempty (M.carrier ⊕ N.carrier)]

/-- The first half of the target face near the incoming end. -/
theorem foldTargetCollar_zero_glueL_inCollar {q : EuclideanHalfSpace 1 × M.carrier}
    (hq : collarProfile (halfLineCoord q.1) < 7 / 16) {a : foldInEnd M}
    (hpos : squarePos a.1 = (1, collarProfile (halfLineCoord q.1)))
    (hbase : squareBase a.1 = q.2) :
    foldTargetCollar S (halfLineMk 0, glueL S S.reverse (S.inCollar q)) = foldIn S a := by
  rw [foldTargetCollar, targetCollar_glueL,
    topMap_inCollar (isCarrier_fold S) isTopSide_left _ hq]
  exact congrArg (foldIn S) (Subtype.ext
    (endTop_zero_eq hpos (cylinderInCollar_fst q) hbase))

/-- The second half of the target face near the incoming end. -/
theorem foldTargetCollar_zero_glueR_inCollar {q : EuclideanHalfSpace 1 × M.carrier}
    (hq : collarProfile (halfLineCoord q.1) < 7 / 16) {a : foldInEnd M}
    (hpos : squarePos a.1 = (1, 1 - collarProfile (halfLineCoord q.1)))
    (hbase : squareBase a.1 = q.2) :
    foldTargetCollar S (halfLineMk 0, glueR S S.reverse (S.inCollar q)) = foldIn S a :=
  ((targetCollar_glueR (isCarrier_fold S) _ _).trans
    (topMap_inCollar (isCarrier_fold S) isTopSide_right _ hq)).trans
    (congrArg (foldIn S) (Subtype.ext (endTop_zero_eq hpos (cylinderOutCollar_fst q) hbase)))

/-- The first half of the target face near the outgoing end. -/
theorem foldTargetCollar_zero_glueL_outCollar {q : EuclideanHalfSpace 1 × N.carrier}
    (hq : Real.arctan (halfLineCoord q.1) < Real.pi / 4) {a : foldOutEnd N}
    (hpos : squarePos a.1 = (1, 1 / 2 - Real.arctan (halfLineCoord q.1) / Real.pi))
    (hbase : squareBase a.1 = q.2) :
    foldTargetCollar S (halfLineMk 0, glueL S S.reverse (S.outCollar q)) = foldOut S a := by
  rw [foldTargetCollar, targetCollar_glueL,
    topMap_outCollar (isCarrier_fold S) isTopSide_left _ hq]
  obtain ⟨h₁, h₂⟩ := cylinderDiffeomorph_seamPoint (N := N) (-halfLineCoord q.1, q.2)
  refine congrArg (foldOut S) (Subtype.ext
    (endTop_zero_eq hpos (h₁.trans ?_) (hbase.trans h₂.symm)))
  rw [seamPos, Real.arctan_neg, neg_div]
  ring

/-- The second half of the target face near the outgoing end. -/
theorem foldTargetCollar_zero_glueR_outCollar {q : EuclideanHalfSpace 1 × N.carrier}
    (hq : Real.arctan (halfLineCoord q.1) < Real.pi / 4) {a : foldOutEnd N}
    (hpos : squarePos a.1 = (1, 1 / 2 + Real.arctan (halfLineCoord q.1) / Real.pi))
    (hbase : squareBase a.1 = q.2) :
    foldTargetCollar S (halfLineMk 0, glueR S S.reverse (S.outCollar q)) = foldOut S a := by
  refine ((targetCollar_glueR (isCarrier_fold S) _ _).trans
    (topMap_outCollar (isCarrier_fold S) isTopSide_right _ hq)).trans ?_
  obtain ⟨h₁, h₂⟩ := cylinderDiffeomorph_seamPoint (N := N) (halfLineCoord q.1, q.2)
  exact congrArg (foldOut S) (Subtype.ext (endTop_zero_eq hpos h₁ (hbase.trans h₂.symm)))

/-- The first half of the target face over the middle piece is its end `1`. -/
theorem foldTargetCollar_zero_glueL_mid {p : S.carrier} {c : foldCore S}
    (hc : c.1 = (right, p)) :
    foldTargetCollar S (halfLineMk 0, glueL S S.reverse p) = foldMid S c := by
  have hp : p ∉ inCap S ∪ outCap S := by
    have h := c.2
    rw [hc] at h
    exact h
  rw [foldTargetCollar, targetCollar_glueL, topMap_of_notMem isTopSide_left
    (p := (halfLineMk 0, p)) hp]
  exact congrArg (foldMid S) (Subtype.ext ((highSlab_zero p).trans hc.symm))

/-- The second half of the target face over the middle piece is its end `0`. -/
theorem foldTargetCollar_zero_glueR_mid {p : S.carrier} {c : foldCore S}
    (hc : c.1 = (left, p)) :
    foldTargetCollar S (halfLineMk 0, glueR S S.reverse p) = foldMid S c := by
  have hp : p ∉ inCap S ∪ outCap S := by
    have h := c.2
    rw [hc] at h
    exact h
  exact ((targetCollar_glueR (isCarrier_fold S) _ _).trans
    (topMap_of_notMem isTopSide_right (p := (halfLineMk 0, p)) hp)).trans
    (congrArg (foldMid S) (Subtype.ext ((lowSlab_zero p).trans hc.symm)))

end BordismPresentation.Fold
