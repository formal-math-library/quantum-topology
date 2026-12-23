/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.Diagram
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram

/-!
# Straightening coordinates for a based diagram

The results of
`Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based.TorusChart

open FloerAnalysis
open FloerAnalysis.TorusChart

variable {D : BasedDiagram}

variable (A : NearlySymmetricData D)

/-- In data for nearly symmetric structures multiplication by `i` is an isometry of the metric. -/
theorem metric_smul_I (p : D.Surface) (v w : ℂ) :
    A.metric.inner p (Complex.I * v) (Complex.I * w) = A.metric.inner p v w := by
  obtain ⟨J, hJ⟩ := A.exists_isNearlySymmetric
  exact hJ.1.2.2.2.2.2.2 p v w

/-- A point of either torus lies outside the open set `V` of the data. -/
theorem notMem_nearDiagonal {z : SymmetricProductSpace D.Surface D.d}
    (hz : z ∈ HeegaardFloer.torus (range ∘ D.lower) ∪ HeegaardFloer.torus (range ∘ D.upper)) :
    z ∉ A.nearDiagonal := by
  obtain ⟨_, ⟨-, -, -, -, -, hT, -⟩, -⟩ := A.exists_isNearlySymmetric
  exact fun h => disjoint_left.1 hT h hz

variable {J : ℝ → ∀ z : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z}

/-- At every point of `T_α` there are coordinates in which it is `ℝ^d`, uniformly totally real
for the path. -/
theorem exists_straightening_lower (hJ : A.IsPath J) {z : SymmetricProductSpace D.Surface D.d}
    (hz : z ∈ HeegaardFloer.torus (range ∘ D.lower)) :
    ∃ G, IsStraightening J z (HeegaardFloer.torus (range ∘ D.lower)) (coordIm D.d) G :=
  exists_torusStraightening (isCurveFamily D.lower_isSmoothEmbedding D.lower_disjoint)
    (fun k => (circle_facts (D.lower_isSmoothEmbedding k)).2.1) (metric_smul_I A) hJ hz
    (notMem_nearDiagonal A (Or.inl hz))

/-- At every point of `T_β` there are coordinates in which it is `ℝ^d`, uniformly totally real
for the path. -/
theorem exists_straightening_upper (hJ : A.IsPath J) {z : SymmetricProductSpace D.Surface D.d}
    (hz : z ∈ HeegaardFloer.torus (range ∘ D.upper)) :
    ∃ G, IsStraightening J z (HeegaardFloer.torus (range ∘ D.upper)) (coordIm D.d) G :=
  exists_torusStraightening (isCurveFamily D.upper_isSmoothEmbedding D.upper_disjoint)
    (fun k => (circle_facts (D.upper_isSmoothEmbedding k)).2.1) (metric_smul_I A) hJ hz
    (notMem_nearDiagonal A (Or.inr hz))

/-- At every generator there are coordinates in which `T_α` is `ℝ^d` and `T_β` is `iℝ^d`, and a
constant form vanishing on both that tames the path. -/
theorem exists_straightening_generator (hJ : A.IsPath J) (x : D.Generator) :
    ∃ (G : OpenPartialHomeomorph (Fin D.d → ℂ) (Fin D.d → ℂ))
      (form : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ) (κ : ℝ),
      IsStraightening J x.1 (HeegaardFloer.torus (range ∘ D.lower)) (coordIm D.d) G ∧
      IsStraightening J x.1 (HeegaardFloer.torus (range ∘ D.upper)) (coordRe D.d) G ∧
      (∀ v, form v v = 0) ∧ (∀ v v', coordIm D.d v = 0 → coordIm D.d v' = 0 → form v v' = 0) ∧
      (∀ v v', coordRe D.d v = 0 → coordRe D.d v' = 0 → form v v' = 0) ∧ 0 < κ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v, κ * ‖v‖ ^ 2 ≤ form v
        (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x.1) G (s, z) v) :=
  exists_generatorStraightening (isCurveFamily D.lower_isSmoothEmbedding D.lower_disjoint)
    (isCurveFamily D.upper_isSmoothEmbedding D.upper_disjoint)
    (fun k => (circle_facts (D.lower_isSmoothEmbedding k)).2.1)
    (fun k => (circle_facts (D.upper_isSmoothEmbedding k)).2.1) D.transverse (metric_smul_I A) hJ
    x.2.1 x.2.2 (notMem_nearDiagonal A (Or.inl x.2.1))

end FarFloer.Based.TorusChart
