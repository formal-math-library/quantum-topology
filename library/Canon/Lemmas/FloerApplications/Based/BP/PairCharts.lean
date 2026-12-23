/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.BP.PairCharts

/-!
# PairCharts on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.BP.PairCharts`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

open Set Metric Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Based.BP

open FloerAnalysis FloerAnalysis.BP

/-- At a crossing of a based diagram there is a straightening in any neighbourhood in which the
two families are the two axes. -/
theorem exists_straightening_chart (D : BasedDiagram) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) {U : Set D.Surface} (hU : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 p e ∧ e.source ⊆ U ∧
      ∀ x ∈ e.source,
        (x ∈ circleSet D.lower ↔ (e x).im = 0) ∧ (x ∈ circleSet D.upper ↔ (e x).re = 0) := by
  obtain ⟨⟨i, s, hs⟩, ⟨j, t, ht⟩⟩ := (by simpa [circleSet] using hp :
    (∃ i s, D.lower i s = p) ∧ ∃ j t, D.upper j t = p)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  subst hs
  obtain ⟨r, σ, Ψ, -, -, -, -, hst, hsub, -, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses D.isCurveFamily_lower.contMDiff D.isCurveFamily_upper.contMDiff ht.symm hU
  exact ⟨Ψ, hst, hsub, hax⟩

/-- At a crossing of a based diagram there is a chart onto the unit disc in any neighbourhood
in which the two families are the two axes. -/
theorem exists_crossing_chart (D : BasedDiagram) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) {U : Set D.Surface} (hU : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph D.Surface ℂ, e.target = ball 0 1 ∧ p ∈ e.source ∧ e p = 0 ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source,
        (x ∈ circleSet D.lower ↔ (e x).im = 0) ∧ (x ∈ circleSet D.upper ↔ (e x).re = 0) := by
  obtain ⟨Ψ, hst, hsub, hax⟩ := exists_straightening_chart D hp hU
  exact ⟨Ψ, hst.target_eq, hst.mem_source, hst.map_self, hsub, hax⟩


end FarFloer.Based.BP

