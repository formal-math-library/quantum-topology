/-
Multi-periodic domains split along each family against the others.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains

/-!
# Multi-periodic domains split

At a crossing of two families of a multi-diagram the first of them and the union of all the
others are the two axes of a chart.  So a multi-periodic domain is split along each family and
the union of the others.

## Main results

* `FloerAnalysis.MultiDiagram.exists_isCrossingChart`: the chart.
* `FloerAnalysis.MultiDiagram.IsMultiPeriodicDomain.isSplit`: the splitting.
-/

open Set Metric

noncomputable section

namespace FloerAnalysis.MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- The crossings of one family with the others have crossing charts. -/
theorem exists_isCrossingChart (i : Fin n) {p : D.Surface}
    (hp : p ∈ (⋃ c, range (D.curve i c)) ∩ ⋃ j ∈ {j | j ≠ i}, ⋃ c, range (D.curve j c)) :
    ∃ c, Manifold3.IsCrossingChart univ (⋃ c, range (D.curve i c))
      (⋃ j ∈ {j | j ≠ i}, ⋃ c, range (D.curve j c)) p c := by
  obtain ⟨hpi, hpo⟩ := hp
  obtain ⟨j, hji, hpj⟩ := mem_iUnion₂.1 hpo
  obtain ⟨κ, δ, Ψ, h⟩ := exists_isCrossingData (i := i) (j := j) D.isCurveFamily_curve
    D.transverse
    (fun l₁ l₂ l₃ h₁ h₂ h₃ x hx₁ hx₂ hx₃ => by
      obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hx₁
      obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 hx₂
      obtain ⟨k₃, hk₃⟩ := mem_iUnion.1 hx₃
      exact (D.no_triple_point l₁ l₂ l₃ h₁ h₂ h₃ k₁ k₂ k₃).le ⟨⟨hk₁, hk₂⟩, hk₃⟩)
    (Ne.symm hji) hpi hpj
  have hp0 := h.axes p h.mem_source
  refine ⟨_, CornerChart.isCrossingChart_onUniv h.target_eq h.mem_source
    (Complex.ext (hp0.2.1.1 hpj) (hp0.1.1 hpi)) fun x hx => ⟨(h.axes x hx).1, ?_⟩⟩
  refine ⟨fun hxo => ?_, fun hre => mem_biUnion hji ((h.axes x hx).2.1.2 hre)⟩
  obtain ⟨l, hli, hxl⟩ := mem_iUnion₂.1 hxo
  rcases eq_or_ne l j with rfl | hlj
  · exact (h.axes x hx).2.1.1 hxl
  · exact absurd hxl ((h.axes x hx).2.2 l hli hlj)

/-- A multi-periodic domain splits along each family and the union of the others. -/
theorem IsMultiPeriodicDomain.isSplit {D : MultiDiagram n} {φ : D.Surface → ℤ}
    (hφ : D.IsMultiPeriodicDomain φ) (i : Fin n) :
    IsSplit (⋃ c, range (D.curve i c)) (⋃ j ∈ {j | j ≠ i}, ⋃ c, range (D.curve j c)) φ := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  exact isSplit_of_isPeriodicDomain (isClosed_familySet D.isCurveFamily_curve i)
    ((Set.toFinite _).isClosed_biUnion fun l _ => isClosed_familySet D.isCurveFamily_curve l)
    (fun p hp => D.exists_isCrossingChart i hp) (hφ i)

/-- The negative of a multi-periodic domain is one. -/
theorem IsMultiPeriodicDomain.neg {D : MultiDiagram n} {φ : D.Surface → ℤ}
    (hφ : D.IsMultiPeriodicDomain φ) : D.IsMultiPeriodicDomain (-φ) := fun i => by
  refine isPeriodicDomain_of_isSplit (fun p => ?_) fun y hy => by simp [(hφ i).2.1 y hy]
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ.isSplit i p
  exact ⟨U, hU, hpU, -f, -g, hf.neg, hg.neg, fun x hx => by simp [hfg x hx, add_comm]⟩

/-- Two families meet in finitely many points. -/
theorem finite_inter {i j : Fin n} (h : i ≠ j) :
    ((⋃ c, range (D.curve i c)) ∩ ⋃ c, range (D.curve j c)).Finite :=
  finite_curves_inter (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.transverse i j h)

end FloerAnalysis.MultiDiagram
