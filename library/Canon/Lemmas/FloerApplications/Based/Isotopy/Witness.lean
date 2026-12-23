/-
Witnesses of admissibility for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy

/-!
# Witnesses for based diagrams

A finite set that is a witness for the two families of circles of a based diagram proves that it is
admissible, and an admissible based diagram has one.  So a move of one family that keeps away
from a witness of the two families passes through admissible diagrams only.

## Main results

* `FarFloer.Based.isAdmissible_of_isCircleWitness`: a witness proves admissibility.
* `FarFloer.Based.exists_isCircleWitness`: an admissible diagram has a witness.
-/

open Set Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

namespace FarFloer.Based

open FloerAnalysis FloerAnalysis.Isotopy

/-- There are crossing charts at the crossings of a based diagram. -/
theorem exists_crossingChart (D : BasedDiagram) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) :
    ∃ ch, IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p ch :=
  MOV.exists_isCrossingChart_of_crosses D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hp

/-- **A witness proves admissibility** of a diagram. -/
theorem isAdmissible_of_isCircleWitness {D : BasedDiagram} {Q : Set D.Surface}
    (h : IsCircleWitness (range D.w) Q D.lower D.upper) : D.IsAdmissible := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  intro φ hφ hpos y hy
  have : Nonempty (Fin D.k) := ⟨(D.lower_component y fun h' => hy.2 (Or.inl h')).exists.choose⟩
  exact h.split_eq_zero (range_nonempty _) (fun p hp => exists_crossingChart D hp)
    (isSplit_of_isPeriodicDomain (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
      (fun p hp => exists_crossingChart D hp) hφ)
    hφ.2.1 (fun q hq => hpos q ⟨mem_univ q, disjoint_left.1 h.1 (Or.inr hq)⟩) hy.2

/-- **An admissible diagram has a finite witness.** -/
theorem exists_isCircleWitness {D : BasedDiagram} (hD : D.IsAdmissible) :
    ∃ Q : Set D.Surface, Q.Finite ∧ IsCircleWitness (range D.w) Q D.lower D.upper := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hoff : Disjoint (range D.w) (⋃ i, range (D.lower i) ∪ range (D.upper i)) := by
    rw [iUnion_union_distrib, disjoint_left]
    rintro _ ⟨k, rfl⟩
    exact D.w_notMem k
  obtain ⟨Q, hQ, hwQ, hQd, hmeet⟩ := Diag.exists_finite_meetsEveryRegion D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (finite_range D.w) hoff
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  have hF' : range F.curve = range (range ∘ D.lower) := congrArg range (funext hF)
  have hG' : range G.curve = range (range ∘ D.upper) := congrArg range (funext hG)
  rw [iUnion_union_distrib] at hQd
  refine ⟨Q, hQ, by rwa [union_eq_self_of_subset_left hwQ], F, G, hF', hG', ?_⟩
  refine isWitness_of_periodicDomain_eq_zero (fun p hp => ?_) (fun x hx => ?_)
    fun φ hφ h0 x hx => ?_
  · rw [union_eq_circleSet hF', union_eq_circleSet hG'] at hp ⊢
    exact exists_crossingChart D hp
  · rw [union_eq_circleSet hF', union_eq_circleSet hG'] at hx ⊢
    obtain ⟨q, hq, hq'⟩ := hmeet x (by rw [iUnion_union_distrib]; exact hx)
    refine ⟨q, hq, ?_⟩
    rw [← compl_eq_univ_sdiff]
    simpa only [iUnion_union_distrib, circleSet, Function.comp_apply] using hq'
  · rw [union_eq_circleSet hF', union_eq_circleSet hG'] at hφ h0 hx
    exact hD φ hφ (fun y hy => h0 y hy.2) x ⟨mem_univ x, hx⟩

end FarFloer.Based
