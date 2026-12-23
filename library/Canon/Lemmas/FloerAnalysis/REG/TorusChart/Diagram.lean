/-
Straightening coordinates at the tori of a pointed diagram with its data for nearly symmetric
structures.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.HeegaardFloer.SmoothCircle

/-!
# Straightening coordinates for a pointed diagram

The circles of a pointed diagram form two crossing curve families, and the closure of `V` misses
both tori, so every point of a torus has straightening coordinates.

## Main results

* `FloerAnalysis.TorusChart.exists_straightening_lower`,
  `FloerAnalysis.TorusChart.exists_straightening_upper`,
  `FloerAnalysis.TorusChart.exists_straightening_generator`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TorusChart

variable {D : PointedDiagram}

/-- A smoothly embedded circle of a Riemann surface is injective and smooth along the exponential,
with velocity nowhere zero. -/
theorem circle_facts {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Injective c ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => c (Circle.exp θ)) ∧
      ∀ s, HeegaardFloer.velocity c s ≠ 0 := by
  have hid : ∀ x : S, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x) := fun x => by
    rw [mfderiv_id]
    exact injective_id
  exact ⟨hc.isEmbedding.injective,
    HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := id) (a := c) Topology.IsEmbedding.id contMDiff_id hid (fun _ => rfl) hc⟩

/-- Pairwise disjoint smoothly embedded circles of a Riemann surface form a curve family. -/
theorem isCurveFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {n : ℕ} {c : Fin n → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    HeegaardFloer.CurveFamily.IsCurveFamily c :=
  ⟨fun k => (circle_facts (hc k)).1, hdis, fun k => (circle_facts (hc k)).2.1.of_le (by simp),
    fun k => (circle_facts (hc k)).2.2⟩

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

end FloerAnalysis.TorusChart
