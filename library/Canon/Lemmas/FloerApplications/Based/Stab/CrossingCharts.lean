/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# CrossingCharts on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff

namespace FarFloer.Based.BasedDiagram

open FloerAnalysis

variable (D : BasedDiagram)

/-- At a common point of a lower and an upper circle of a based diagram there is a crossing
chart. -/
theorem exists_isCrossingChart {p : D.Surface}
    (hp : p ∈ Manifold3.circleSet D.lower ∩ Manifold3.circleSet D.upper) :
    ∃ c, Manifold3.IsCrossingChart univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) p c := by
  obtain ⟨⟨i, s, rfl⟩, j, t, ht⟩ : (∃ i s, D.lower i s = p) ∧ ∃ j t, D.upper j t = p := by
    simpa [Manifold3.circleSet] using hp
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses D.isCurveFamily_lower.contMDiff
      D.isCurveFamily_upper.contMDiff ht.symm (U := univ) Filter.univ_mem
  refine ⟨(Homeomorph.Set.univ D.Surface).toOpenPartialHomeomorph.trans Ψ, ?_, ?_, ?_⟩
  · simp [hΨ.target_eq]
  · simpa [hΨ.map_self] using Ψ.left_inv hΨ.mem_source
  · intro z hz
    have hz' : Ψ.symm z ∈ Ψ.source := Ψ.map_target (hΨ.target_eq ▸ hz)
    have := hax _ hz'
    rw [Ψ.right_inv (hΨ.target_eq ▸ hz)] at this
    exact this

end FarFloer.Based.BasedDiagram

