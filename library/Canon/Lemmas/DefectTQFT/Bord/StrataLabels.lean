/-
The labels of a modelled complex are constant along the strata.
-/
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts

/-!
# Labels along strata

A simplex and its faces in the strata of one index have the same label.  Therefore the labels are
constant along connected parts of the strata.

## Main results

* `DefectTQFT.StratifiedComplex.Frontier.labelAt_eq_of_isPreconnected`,
  `DefectTQFT.StratifiedComplex.IsDefectSphere.labelAt_eq_of_isPreconnected`
-/

open Set Topology Filter

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

/-- The labels are constant along connected parts of the strata of one index. -/
theorem Frontier.labelAt_eq_of_isPreconnected (hP : P.Frontier) {i : ℕ} {A : Set P.Space}
    (hA : IsPreconnected A) (hi : A ⊆ P.indexSet i) {x y : P.Space} (hx : x ∈ A) (hy : y ∈ A) :
    P.labelAt x = P.labelAt y := by
  have := isPreconnected_iff_preconnectedSpace.1 hA
  have hl : IsLocallyConstant fun x : A => P.labelAt x := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_support_subset x.1)]
      with y hy
    obtain ⟨z, hz, hzi⟩ := hi x.2
    obtain ⟨w, hw, hwi⟩ := hi y.2
    rcases hP hw hy hz with h | h
    · rw [hw, hz, h]
    · exact absurd (hzi.trans hwi.symm) (Fin.lt_def.1 h).ne
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- The labels of a decorated sphere are constant along connected parts of the strata. -/
theorem IsDefectSphere.labelAt_eq_of_isPreconnected {D : DefectData.{u} n} {i : Fin n}
    {S : StratifiedComplex D.Label (i + 1)} (hS : IsDefectSphere D.adjacency (i := i) S) {j : ℕ}
    {A : Set S.Space} (hA : IsPreconnected A) (hj : A ⊆ S.indexSet j) {x y : S.Space} (hx : x ∈ A)
    (hy : y ∈ A) : S.labelAt x = S.labelAt y :=
  (frontier_of_isModelledAt D.exists_isDefectSphere S hS.1).labelAt_eq_of_isPreconnected hA hj hx hy

end DefectTQFT.StratifiedComplex
