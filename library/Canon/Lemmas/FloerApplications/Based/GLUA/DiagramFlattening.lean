/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.GLUA.DiagramFlattening

/-!
# Charts that flatten the tori, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUA.DiagramFlattening`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FarFloer.Based.GLUA

open FloerAnalysis
open FloerAnalysis.GLUA

open TorusChart (IsStraightening coordIm coordRe)

section Chart

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p} {x : X} {T : Set X}
  {P : E →L[ℝ] W} {G : OpenPartialHomeomorph E E}

variable (h : IsStraightening J x T P G)

include h

end Chart

variable {D : BasedDiagram} (A : NearlySymmetricData D)
  {J : ℝ → ∀ z : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z}

/-- Near each of its points the torus of the lower circles is `ℝ^d` in a chart. -/
theorem isFlattened_lowerTorus (hJ : A.IsPath J) :
    GLUB.IsFlattened (d := D.d) (torus (range ∘ D.lower)) := fun z hz => by
  obtain ⟨G, hG⟩ := TorusChart.exists_straightening_lower A hJ hz
  exact ⟨_, straightenedChart_mem_maximalAtlas hG, (straightenedChart_centre hG).1, fun w hw =>
    (mem_iff_straightenedChart hG hw).trans TorusChart.coordIm_eq_zero_iff⟩

/-- Near each of its points the torus of the upper circles is `ℝ^d` in a chart. -/
theorem isFlattened_upperTorus (hJ : A.IsPath J) :
    GLUB.IsFlattened (d := D.d) (torus (range ∘ D.upper)) := fun z hz => by
  obtain ⟨G, hG⟩ := TorusChart.exists_straightening_upper A hJ hz
  exact ⟨_, straightenedChart_mem_maximalAtlas hG, (straightenedChart_centre hG).1, fun w hw =>
    (mem_iff_straightenedChart hG hw).trans TorusChart.coordIm_eq_zero_iff⟩

/-- At a generator a chart makes the lower torus the real and the upper one the imaginary
vectors. -/
theorem exists_generatorChart (hJ : A.IsPath J) (x : D.Generator) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) (∞ : ℕ∞ω)
        (SymmetricProductSpace D.Surface D.d),
      x.1 ∈ c.source ∧ c x.1 = 0 ∧ ∀ z ∈ c.source,
        (z ∈ torus (range ∘ D.lower) ↔ c z ∈ realVectors D.d) ∧
        (z ∈ torus (range ∘ D.upper) ↔ Complex.I • c z ∈ realVectors D.d) := by
  obtain ⟨G, -, -, hl, hu, -⟩ := TorusChart.exists_straightening_generator A hJ x
  obtain ⟨hmem, h0⟩ := straightenedChart_centre hl
  refine ⟨_, straightenedChart_mem_maximalAtlas hl, hmem, h0, fun z hz =>
    ⟨(mem_iff_straightenedChart hl hz).trans TorusChart.coordIm_eq_zero_iff,
      (mem_iff_straightenedChart hu hz).trans (TorusChart.coordRe_eq_zero_iff.trans ?_)⟩⟩
  simp [realVectors, Complex.mul_im]

end FarFloer.Based.GLUA
