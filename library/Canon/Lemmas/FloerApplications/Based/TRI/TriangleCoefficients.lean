/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# Coefficients in a chart family along a triangle, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open ContinuousLinearMap (inr inl)
open Complex (equivRealProdCLM)

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

/-- A nearly symmetric structure of a multi-diagram has straightening maps along three of its
tori, of which neighbours differ. -/
theorem MultiAnalyticData.exists_straightening {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    {Tk : Set (SymmetricProductSpace D.Surface D.d)}
    (hTk : Tk ∈ ({torus (range ∘ D.curve i), torus (range ∘ D.curve j),
      torus (range ∘ D.curve l)} : Set (Set (SymmetricProductSpace D.Surface D.d))))
    {q : SymmetricProductSpace D.Surface D.d} (hq : q ∈ Tk) :
    ∃ G, TorusChart.IsStraightening J q Tk (TorusChart.coordIm D.d) G := by
  rcases hTk with rfl | rfl | rfl
  · exact TorusChart.exists_straightening_lower (Δ.pairData i j hij).toNearlySymmetricData hJ hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData i j hij).toNearlySymmetricData hJ hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData j l hjl).toNearlySymmetricData hJ hq

/-- **Coefficients in the chart families of a multi-diagram.** -/
theorem MultiAnalyticData.hasTriangleCoefficients {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (T : ℝ) :
    HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T := by
  intro x y v Φ Ψ V₀ W₀ ρ R h m U F hU hsm
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction T
  refine ⟨M + 1, hE.isPuncturedCoeff h (J := fun c => (F c).1) hU hsm
    (fun c _ z hz q w => ((F c).2.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    (fun c _ => (F c).2.2.2.1) (fun c _ => (F c).2.2.2.2.1) (fun c _ => (F c).2.2.2.2.2) ?_⟩
  exact fun Tk hTk c _ z hz q hq => Δ.exists_straightening hij hjl ((F c).2.2.1 z hz).1.2 hTk hq

end FarFloer.Based
