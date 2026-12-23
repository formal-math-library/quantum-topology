/-
Turns of the pairs of a triangle along its directed sides.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.FibreTurning

/-!
# Turns along directed sides

The isotopies at the edges are given in one direction each.  Along a side run in that direction a
triangle has the turns of its pair, and in the other their negatives.

## Main definitions

* `Canon.ShadowRow.edgeTurns`: the turns along a directed side.

## Main results

* `Canon.ShadowRow.edgeTurns_of_rel`, `Canon.ShadowRow.edgeTurns_swap`: their two cases.
-/

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : Geometry.SimplicialComplex ℝ E} {X : Set E} {A : E → Bool → Set E} {ν : E → Circle}
  {Ψ : E → E → ℝ → E → E} {v w : E} {t : Finset E}

open Classical in
/-- The turns of the pair of `t` along its side from `v` to `w`, the isotopies `Ψ` being given
from the smaller end of each edge. -/
def edgeTurns (K : Geometry.SimplicialComplex ℝ E) (X : Set E) (A : E → Bool → Set E)
    (ν : E → Circle) (Ψ : E → E → ℝ → E → E) (v w : E) (t : Finset E) : ℝ :=
  if WellOrderingRel v w then sideTurns K X A ν (Ψ v w) v w t
  else -sideTurns K X A ν (Ψ w v) w v t

/-- In the given direction they are those of the isotopy. -/
theorem edgeTurns_of_rel (h : WellOrderingRel v w) :
    edgeTurns K X A ν Ψ v w t = sideTurns K X A ν (Ψ v w) v w t := by
  classical
  exact if_pos h

/-- Reversing the side changes the sign. -/
theorem edgeTurns_swap (h : v ≠ w) :
    edgeTurns K X A ν Ψ w v t = -edgeTurns K X A ν Ψ v w t := by
  classical
  by_cases hvw : WellOrderingRel v w
  · rw [edgeTurns_of_rel hvw, edgeTurns, if_neg fun hwv => irrefl (r := WellOrderingRel) v
      (trans hvw hwv)]
  · have hwv : WellOrderingRel w v :=
      ((trichotomous (r := WellOrderingRel) v w).resolve_left hvw).resolve_left h
    rw [edgeTurns_of_rel hwv, edgeTurns, if_neg hvw, neg_neg]

end Canon.ShadowRow

end
