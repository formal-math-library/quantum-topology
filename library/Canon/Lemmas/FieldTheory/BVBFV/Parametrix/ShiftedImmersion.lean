/-
An immersion in a Euclidean space with a shift, and the region and bump that belong to it.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairRegion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A shifted immersion

## Main results

* `BVBFV.exists_shiftedImmersion`: an immersion, a shift pointing into `∂₁M` and out of `∂₂M`, a
  region of nearby pairs, and a bump of integral one inside the radius of that region.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A smooth function of integral one supported in a given ball. -/
theorem exists_contDiff_integral_eq_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g x ≠ 0 → ‖x‖ ≤ ε) ∧ ∫ x, g x = 1 := by
  let f : ContDiffBump (0 : V) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨f.normed volume, f.contDiff_normed, fun x hx => ?_, f.integral_normed⟩
  have h : x ∈ Metric.ball (0 : V) ε := by
    have h' : x ∈ Function.support (f.normed volume) := hx
    rwa [f.support_normed_eq] at h'
  exact (mem_ball_zero_iff.1 h).le

variable {n : ℕ} (P : PolarisedManifold n)

/-- **A shifted immersion with its region of nearby pairs and a bump.** -/
theorem exists_shiftedImmersion :
    ∃ (N : ℕ) (e s : P.M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (O : Set (P.M × P.M))
      (g : EuclideanSpace ℝ (Fin N) → ℝ),
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ s ∧
      (∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) e x)) ∧
      IsOpen O ∧ (∀ x, (x, x) ∈ O) ∧
      (∀ q ∈ O, q.1 ≠ q.2 →
        ¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e q.2 v) (e q.1 - e q.2) = 0) ∧
      (∀ q ∈ O, (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → ∀ ρ : ℝ, 1 ≤ ρ →
        ∀ c, (∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e q.2 v) c = 0) →
          ε < ‖ρ • (e q.1 - e q.2) + c - s q.2‖) ∧
      ContDiff ℝ ∞ g ∧ (∀ x, g x ≠ 0 → ‖x‖ ≤ ε) ∧ ∫ x, g x = 1 := by
  obtain ⟨N, e, he, -, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡∂ (n + 1)) (M := P.M)
  have hinj' : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) e x) := hinj
  obtain ⟨s, hs, hA, hB⟩ := exists_boundaryShift P he
  obtain ⟨ε, hε, O, hO, hd, hu, hb⟩ := exists_pairRegion P he hs.continuous hinj' hA hB
  obtain ⟨g, hg, hg0, hg1⟩ := exists_contDiff_integral_eq_one (V := EuclideanSpace ℝ (Fin N)) hε
  exact ⟨N, e, s, ε, O, g, he, hs, hinj', hO, hd, hu, hb, hg, hg0, hg1⟩

end BVBFV
