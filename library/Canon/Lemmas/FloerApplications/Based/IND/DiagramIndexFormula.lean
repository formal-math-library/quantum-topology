/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula

/-!
# The index formula on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based.BasedDiagram

open FloerAnalysis

variable (D : BasedDiagram)

/-- Smoothly embedded circles are smooth in the angle. -/
theorem contMDiff_of_isSmoothEmbedding {c : Fin D.d → Circle → D.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) (k : Fin D.d) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := (id : D.Surface → D.Surface)) Topology.IsEmbedding.id contMDiff_id
    (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) (hc k)).1

/-- The lower circles are smooth in the angle. -/
theorem contMDiff_lower (k : Fin D.d) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.lower k (Circle.exp θ) :=
  D.contMDiff_of_isSmoothEmbedding D.lower_isSmoothEmbedding k

/-- The upper circles are smooth in the angle. -/
theorem contMDiff_upper (k : Fin D.d) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.upper k (Circle.exp θ) :=
  D.contMDiff_of_isSmoothEmbedding D.upper_isSmoothEmbedding k

/-- The Maslov index of a class between generators is the Euler measure plus the two point
measures of its domain. -/
theorem maslovIndex_eq_measures (x y : D.Generator)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 := by
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper
  exact IND.index_formula_of_section D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hσ
    hzero hsgn hσa (fun k => hψ.comp (D.isCurveFamily_upper.continuous k)) hσb hψX hsum x.2 y.2
    hμ hf

end FarFloer.Based.BasedDiagram
