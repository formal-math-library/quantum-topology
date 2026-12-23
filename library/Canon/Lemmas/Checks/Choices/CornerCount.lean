/-
The number of corners of a region in arbitrary crossing charts.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FurtherNotions.BoundaryCrossing

/-!
# The number of corners of a region does not depend on the crossing charts

The corners of a region of two families of curves are counted in one crossing chart at every
crossing, at the middles of its quarters.  Any other crossing charts, read at any points of their
quarters, give the same number.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis

namespace Checks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S}

/-- The corners of a region may be counted in any crossing charts, at any points of their
quarters. -/
theorem cornerCount_eq_ncard_of_charts {R : Set S} (hR : R ∈ regions a b)
    (c : {p // IsCrossing a b p} → OpenPartialHomeomorph (univ : Set S) ℂ)
    (hc : ∀ p : {p // IsCrossing a b p},
      IsCrossingChart univ (curveUnion a) (curveUnion b) p.1 (c p))
    (q : {p // IsCrossing a b p} → ZMod 4 → S) (hq : ∀ p j, q p j ∈ cornerSet (c p) j) :
    cornerCount a b R = ncard {e : {p // IsCrossing a b p} × ZMod 4 | q e.1 e.2 ∈ R} := by
  obtain ⟨y, -, rfl⟩ := hR
  rw [offCurves, compl_eq_univ_sdiff]
  choose σ hσ using fun p : {p : S // IsCrossing a b p} =>
    (Classical.choose_spec p.2 : IsCrossingChart univ (curveUnion a) (curveUnion b) p
      (crossingChart p.2)).exists_perm (hc p)
  have key (c' : OpenPartialHomeomorph (univ : Set S) ℂ) (p x : S) (j : ZMod 4)
      (h : IsCrossingChart univ (curveUnion a) (curveUnion b) p c') (hx : x ∈ cornerSet c' j) :
      x ∈ connectedComponentIn (univ \ (curveUnion a ∪ curveUnion b)) y ↔
        cornerSet c' j ⊆ connectedComponentIn (univ \ (curveUnion a ∪ curveUnion b)) y :=
    ⟨fun hy => (h.cornerSet_subset_iff j y).2 ⟨x, hx, hy⟩, fun hs => hs hx⟩
  refine (FurtherNotions.cornerCount_eq_ncard_crossings _ _ _).trans <|
    (congrArg ncard (ext fun e => ?_)).trans
    (ncard_preimage_of_injective_subset_range (Equiv.prodShear (Equiv.refl _) σ).injective
      (by rw [Equiv.range_eq_univ]; exact subset_univ _))
  exact (key _ _ _ _ (Classical.choose_spec e.1.2)
    ⟨_, CornerChart.middle_mem_sector e.2, rfl⟩).trans
      ((hσ e.1 e.2 y).trans (key _ _ _ _ (hc e.1) (hq _ _)).symm)

end Checks
