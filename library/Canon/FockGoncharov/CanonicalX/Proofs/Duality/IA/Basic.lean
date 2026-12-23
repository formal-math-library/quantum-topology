import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Atlases
import Canon.FockGoncharov.DecorationInvolution
import Canon.FockGoncharov.PositiveSpace
import Canon.Lemmas.FockGoncharov.PositiveAtlas

/-!
# Coordinates of the atlases and tropical values

Lemmas for the proof that `I_A` is compatible with flips: one more than a coordinate of a chart
of the `X`-space is not zero, and the coordinates of the `A`-space and the horocycle lengths have
the tropical values that the tropical flips predict.

## Main results

* `one_add_xAtlas_ne_zero`, `xAtlas_concat`.
* `hasTropicalValue_aFlip`, `hasTropicalValue_horocycleLength`.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section Atlases

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- No inverse of zero is taken when a chart of the atlas of the `X`-space is flipped: for a
coordinate `X` of a chart, the sums `1 + X` and `1 + X⁻¹` are not zero. -/
theorem one_add_xAtlas_ne_zero (w : List E) (e : E) :
    1 + xAtlas Γ w e ≠ 0 ∧ 1 + (xAtlas Γ w e)⁻¹ ≠ 0 :=
  ⟨(IsPositiveIn.one.add (isPositiveIn_xAtlas Γ w e)).ne_zero_of_coord,
    (IsPositiveIn.one.add (isPositiveIn_xAtlas Γ w e).inv).ne_zero_of_coord⟩

/-- The chart after one more flip is obtained from the chart before by the rule for the flip of
the graph that was reached. -/
theorem xAtlas_concat (w : List E) : xAtlas Γ (w ++ [k]) = xFlip (flips Γ w) k (xAtlas Γ w) :=
  xChart_concat Γ k coord w

/-- A flip at a loop does not change the chart. -/
theorem xAtlas_concat_of_isLoop (w : List E) (h : (flips Γ w).IsLoop k) :
    xAtlas Γ (w ++ [k]) = xAtlas Γ w := by
  rw [xAtlas_concat, xFlip_of_isLoop _ _ h]

end Atlases

section Tropical

variable {E : Type*} {n : E → ℤ}

/-- The tropical value of a coordinate function at a point is the coordinate of the point. -/
theorem hasTropicalValue_coord (e : E) : HasTropicalValue n (coord e) (n e) :=
  hasTropicalValue_X e

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- **The rule (12.5) for the flip of `A`-laminations is the tropical limit of the Ptolemy
relation (12.10).** If the coordinates `a` have the tropical values `m`, then after the flip
the coordinate of the flipped edge has the tropical value
`max (m p + m r) (m q + m s) - m k`, for the edges of the ends `p, q` and `r, s` at the two
vertices of `k`, and the tropical values of the other coordinates do not change. -/
theorem hasTropicalValue_aFlip {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}
    (ha : ∀ e, HasTropicalValue n (a e) (m e)) (h : ¬ Γ.IsLoop k) (e : E) :
    HasTropicalValue n (aFlip Γ k a e)
      (Function.update m k
        (max (m (Γ.rot (k, false)).1 + m (Γ.rot (k, true)).1)
          (m (Γ.rot (Γ.rot (k, false))).1 + m (Γ.rot (Γ.rot (k, true))).1) - m k) e) := by
  rw [aFlip, if_neg h]
  by_cases he : e = k
  · subst he
    rw [Function.update_self, Function.update_self]
    exact (((ha _).mul (ha _)).add ((ha _).mul (ha _))).div (ha e)
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact ha e

variable [Fintype E]

/-- The tropical limit of the horocycle length of a hole: the largest, over the corners at the
hole, of the tropical value of the side opposite to the corner minus those of the two sides at
the corner. -/
theorem hasTropicalValue_horocycleLength {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}
    (ha : ∀ e, HasTropicalValue n (a e) (m e)) (p : Γ.Hole)
    (hp : (Finset.univ.filter fun d => Γ.hole d = p).Nonempty) :
    HasTropicalValue n (horocycleLength Γ a p)
      ((Finset.univ.filter fun d => Γ.hole d = p).sup' hp fun d =>
        m (Γ.right d).1 - (m d.1 + m (Γ.left d).1)) := by
  rw [horocycleLength, ← Finset.sum_filter]
  exact HasTropicalValue.sum hp fun d _ => (ha _).div ((ha _).mul (ha _))

end Tropical

end ConjectureProofs.FGDuality.IA
