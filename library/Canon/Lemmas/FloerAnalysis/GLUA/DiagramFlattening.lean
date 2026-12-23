/-
Charts that flatten the tori of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Flattened
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Charts that flatten the tori

Straightening coordinates at a point of a torus, composed with the chart of the manifold there,
are a chart of the smooth structure in which the torus is the real vectors.  At a generator one
chart makes one torus the real and the other the imaginary vectors, and a path of rotations
turns the second into the first.

## Main results

* `FloerAnalysis.GLUA.isFlattened_lowerTorus`, `FloerAnalysis.GLUA.isFlattened_upperTorus`.
* `FloerAnalysis.GLUA.exists_generatorChart`: the chart at a generator.
* `FloerAnalysis.GLUA.exists_rotation`: the rotations.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

open TorusChart (IsStraightening coordIm coordRe)

section Chart

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p} {x : X} {T : Set X}
  {P : E →L[ℝ] W} {G : OpenPartialHomeomorph E E}

/-- The chart of straightened coordinates at `x`. -/
def straightenedChart (x : X) (G : OpenPartialHomeomorph E E) : OpenPartialHomeomorph X E :=
  chartAt E x ≫ₕ G.symm

variable (h : IsStraightening J x T P G)

include h

theorem straightenedChart_mem_maximalAtlas [IsManifold 𝓘(ℝ, E) ∞ X] :
    straightenedChart x G ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (∞ : ℕ∞ω) X := by
  refine (straightenedChart x G).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact (contMDiffOn_iff_contDiffOn.2 h.contDiffOn_symm).comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, E))).mono fun z hz => hz.1) fun z hz => hz.2
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))).comp
      ((contMDiffOn_iff_contDiffOn.2 h.contDiffOn).mono fun z hz => hz.1) fun z hz => hz.2

theorem straightenedChart_centre :
    x ∈ (straightenedChart x G).source ∧ straightenedChart x G x = 0 := by
  have h0 : chartAt E x x = G 0 := by simpa using h.apply_zero.symm
  refine ⟨⟨mem_chart_source E x, ?_⟩, ?_⟩
  · show chartAt E x x ∈ G.target
    rw [h0]
    exact G.map_source h.mem
  · show G.symm (chartAt E x x) = 0
    rw [h0, G.left_inv h.mem]

theorem mem_iff_straightenedChart {z : X} (hz : z ∈ (straightenedChart x G).source) :
    z ∈ T ↔ P (straightenedChart x G z) = 0 := by
  obtain ⟨hz₁, hz₂⟩ := hz
  have h1 := h.mem_iff _ (G.map_target hz₂)
  rw [G.right_inv hz₂] at h1
  simpa [straightenedChart, (chartAt E x).left_inv hz₁] using h1

end Chart

variable {D : PointedDiagram} (A : NearlySymmetricData D)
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

/-- A smooth path of injective linear maps from one carrying the imaginary vectors to the real
ones to the identity. -/
theorem exists_rotation (d : ℕ) : ∃ R : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ R ∧
    (∀ s, Injective (R s)) ∧
    (∀ v, Complex.I • v ∈ realVectors d → R 0 v ∈ realVectors d) ∧ ∀ v, R 1 v = v := by
  set c : ℝ → ℂ := fun s => Complex.exp ((Real.pi / 2 * (s - 1) : ℝ) * Complex.I)
  refine ⟨fun s => c s • ContinuousLinearMap.id ℝ (Fin d → ℂ), ?_,
    fun s v w h => smul_right_injective (Fin d → ℂ) (Complex.exp_ne_zero _) h,
    fun v hv k => ?_, fun v => by simp [c]⟩
  · have hc : ContDiff ℝ ∞ c :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_id.sub contDiff_const))).mul contDiff_const).cexp
    exact hc.smul contDiff_const
  · have h0 : c 0 = -Complex.I := by
      simp only [c, Complex.exp_mul_I]
      push_cast
      rw [show (Real.pi : ℂ) / 2 * (0 - 1) = -(Real.pi / 2) by ring]
      simp [Complex.cos_neg, Complex.sin_neg]
    have := hv k
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im] at this
    simp [h0, Complex.mul_im]
    linarith

end FloerAnalysis.GLUA
