/-
The energy of the rectangles of bounded multiplicity at the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBasepointBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFiniteEnergy

/-!
# The energy of rectangles of every multiplicity

The rectangles of a tamed family in the classes that connect four given generators and wind at
most `β` times about the basepoints of an admissible diagram have bounded energy, of all heights
(Ozsváth and Szabó, Lemma 8.9).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_rectangleModuli_le`: the bound.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Rectangles of multiplicity at most `β` at the basepoints have bounded energy,** of all
heights, when the family is tamed with one constant. -/
theorem exists_energy_bound_rectangleModuli_le (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) {P : Fin 4 → D.PathOn} {σ : ℝ → ℝ}
    {J : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (hadm : D.IsAdmissible) {C : ℝ≥0}
    (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (J q))
    (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (β : ℕ) :
    ∃ E : ℝ≥0, ∀ R : D.RectClass x y z v,
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
      ∀ a ∈ rectangleModuli J R, energy G (ball 0 1) (diskExtension a.2) ≤ E := by
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_rectangle_le hadm hij hjl hlo hio G C x y z v β
  refine ⟨E, fun R hR a ha => ?_⟩
  have hfin := Δ.energy_ne_top_of_rectangleModuli hij hjl hlo hio hJ hP G ha
  obtain ⟨h, u⟩ := a
  obtain ⟨hh, hu, hf, rfl⟩ := ha
  have hball : ∀ w ∈ ball (0 : ℂ) 1, (h, w) ∈ rectangleDomain := fun w hw =>
    ⟨hh, ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  exact hE 0 (Real.tanh (π * h)) (fun w => J (h, w)) u (tanh_heights hh) hu hR
    (fun w hw => ⟨htame _ (hball w hw),
      (hJ.nearlySymmetric _ (hball w hw)).2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
    (hf.smooth.mono fun w hw => (hball w hw).2) hf.holomorphic hfin

end FloerAnalysis.MultiAnalyticData
