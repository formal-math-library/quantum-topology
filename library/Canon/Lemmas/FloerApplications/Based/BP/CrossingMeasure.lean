/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.BP.PairCharts
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure

/-!
# CrossingMeasure on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FarFloer.Based.BP

open FloerAnalysis FloerAnalysis.BP

/-- The crossings of a based diagram are the common points of the two families. -/
theorem isCrossing_iff (D : BasedDiagram) {p : D.Surface} :
    IsCrossing (range ∘ D.lower) (range ∘ D.upper) p ↔
      p ∈ circleSet D.lower ∩ circleSet D.upper := by
  constructor
  · rintro ⟨c, -, h0, hax⟩
    have h := hax 0 (mem_ball_self one_pos)
    rw [h0] at h
    exact ⟨h.1.2 rfl, h.2.2 rfl⟩
  · intro hp
    obtain ⟨e, ht, hps, he0, -, hax⟩ := exists_crossing_chart D hp univ_mem
    exact ⟨_, CornerChart.isCrossingChart_onUniv ht hps he0 hax⟩

/-- A function constant near the points off the circles is constant on the regions. -/
theorem eq_on_regions {D : BasedDiagram} {f : D.Surface → ℤ}
    (hf : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, f y = f x)
    (x : D.Surface) (_ : x ∉ circleSet D.lower ∪ circleSet D.upper) :
    ∀ y ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x, f y = f x := fun _ hy =>
  eq_of_mem_connectedComponentIn (U' := (circleSet D.lower ∪ circleSet D.upper)ᶜ)
    (fun q hq => hf q hq) hy


end FarFloer.Based.BP

