/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.CPT.AvoidDivisor

/-!
# Discs away from the basepoints, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CPT.AvoidDivisor`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **Avoidance of the basepoints in a diagram.** For data whose marked points include the
basepoints there is an open set about the basepoints, off all circles, that no disc of a
`w`-free class holomorphic for a nearly symmetric path meets. -/
theorem AnalyticData.exists_avoid_basepoints {D : BasedDiagram} (A : AnalyticData D) :
    ∃ W : Set D.Surface, IsOpen W ∧ (∀ i, D.w i ∈ W) ∧
      Disjoint W ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) ∧
      ∀ J, A.IsPath J → ∀ (x y : SymmetricProductSpace D.Surface D.d)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y),
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x y φ,
            ∀ z (q : Fin D.d → D.Surface), SymmetricProductSpace.mk q = u z → ∀ j, q j ∉ W := by
  obtain ⟨J₀, ⟨-, -, hVo, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨W, hWo, hwW, hdisj, hW⟩ := FloerAnalysis.exists_avoid_basepoints
    (a := range ∘ D.lower) (b := range ∘ D.upper) (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) (w := D.w)
    (fun i h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hj.elim (D.w_notMem_circle i j).1 (D.w_notMem_circle i j).2)
    hVo fun i q ⟨j, hj⟩ => hBV ⟨q, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  exact ⟨W, hWo, hwW, by rw [← iUnion_union_distrib]; exact hdisj,
    fun J hJ => hW J hJ.2.1⟩

end FarFloer.Based
