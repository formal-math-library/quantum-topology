/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.RegularInChart
import Canon.Lemmas.FloerApplications.Based.GLUB.Reduction
import Canon.Lemmas.FloerApplications.Based.TRI.JoinedTopCharts
import Canon.Lemmas.FloerApplications.Based.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedTop

/-!
# Triangles in pieces, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedTop`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
    (torus (range ∘ D.curve i)) e)
  {T : ℝ} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))

omit [FiniteDimensional ℝ E] in
include hij hjl hil hab hbc hac he in
/-- A holomorphic triangle of a family is smooth off the vertices and lies in a piece. -/
theorem exists_isPieceTriangle_of_mem
    {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension w) puncturedTriangle ∧
      ∃ K > 0, IsPieceTriangle e x.1 y.1 v.1 K w := by
  obtain ⟨hsm, hx, hy, hv⟩ := Δ.triangle_regularity hij hjl hil hab hbc hac hJ hw
  rw [← stripForm_eq_cornerForm] at hx hv
  exact ⟨hsm, exists_isPieceTriangle he.contMDiff hsm hx hy hv⟩

end MultiAnalyticData

end FarFloer.Based
