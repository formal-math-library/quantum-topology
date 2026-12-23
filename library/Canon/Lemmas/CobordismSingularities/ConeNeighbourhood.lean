import Canon.CobordismSingularities.Cone
import Canon.Lemmas.CobordismSingularities.RadialTime

/-!
# Two neighbourhoods of a singular point are joined

Let a bordism with the intervals of a cone have one singular point of the greatest codimension, and
let its time in the direction of the cone grow from there.  If it is the flat cone on the link near
this point, then it is determined by the label of the point up to a path in the space of bordisms.

## Main definitions

* `CobordismSingularities.SingularityDatum.IsConeNeighbourhood`: the conditions.

## Main results

* `CobordismSingularities.SingularityDatum.IsConeNeighbourhood.π₀_mk_eq`: the path.
-/

open CategoryTheory Simplicial Opposite Bundle Function HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The bordism `p` with the intervals of a cone is a neighbourhood of a singular point with the
label `x`. -/
structure IsConeNeighbourhood
    (p : X.toShape.Tuple 1 (fun d => (morphismIndex n (k + 1) d).len) 0) : Prop
    extends p.HasRadialTime (Fin.last k) X.coneDirection where
  /-- The intervals are those of the cone. -/
  intervals : p.1.1 = coneIntervals n k
  /-- There is one singular point of the greatest codimension. -/
  vertex : p.1.2 (Fin.last (k + 1)) 0 = X.coneGraphs x (Fin.last (k + 1)) 0
  /-- Near the least time the bordism is the flat cone up to radial coordinate `1`. -/
  flat : ∃ δ > 0, ∀ (j : Fin (k + 1)) (z : X.toShape.Graph j.castSucc 0),
    z.1.1.2.1 X.coneDirection < 1 / 2 + δ → z.1.1.1 0 < 1 →
      (z ∈ p.1.2 j.castSucc 0 ↔ z ∈ X.toShape.coneGraph (Fin.last k) j
        (X.coneGraphs x (Fin.last (k + 1)) 0))

variable {X x}

/-- **Two neighbourhoods of a singular point with the same label are joined by a path.** -/
theorem IsConeNeighbourhood.π₀_mk_eq
    {p q : X.toShape.Tuple 1 (fun d => (morphismIndex n (k + 1) d).len) 0}
    (hp : X.IsConeNeighbourhood x p) (hq : X.IsConeNeighbourhood x q) :
    SSet.π₀.mk (X := (X.bord.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) p =
      SSet.π₀.mk (X := (X.bord.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) q := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hp.flat
  obtain ⟨δ₂, hδ₂, h₂⟩ := hq.flat
  refine hp.toHasRadialTime.π₀_mk_eq hq.toHasRadialTime (hp.intervals.trans hq.intervals.symm)
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun j β => ?_⟩
  obtain rfl := Subsingleton.elim β 0
  revert j
  refine Fin.lastCases (fun z _ _ => by rw [hp.vertex, hq.vertex]) fun j z hz hz' => ?_
  have hr : radialCoord (k + 1) (Fin.last k) = 0 := by simp [radialCoord]
  rw [hr] at hz'
  exact (h₁ j z (hz.trans_le (by linarith [min_le_left δ₁ δ₂])) hz').trans
    (h₂ j z (hz.trans_le (by linarith [min_le_right δ₁ δ₂])) hz').symm

end CobordismSingularities.SingularityDatum
