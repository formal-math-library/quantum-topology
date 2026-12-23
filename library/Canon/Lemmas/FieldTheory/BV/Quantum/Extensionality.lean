/-
Functionals are determined by their values on test kernels.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible

/-!
# Extensionality of functionals

Interactions have no constant terms and functionals are determined by their values on test
kernels, so interactions are determined by their values on test kernels of positive degree.

## Main results

* `BVTheory.IsInteraction.ext_of_testKernel`.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M}

/-- Interactions are determined by their values on test kernels of positive degree. -/
theorem IsInteraction.ext_of_testKernel {A B : Series E} (hA : IsInteraction A)
    (hB : IsInteraction B) {i m : ℕ}
    (h : 0 < m → ∀ w, IsTestKernel w → A i m w = B i m w) : A i m = B i m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hA.apply_zero, hB.apply_zero]
  · exact (hA.isDistribution i m).ext_of_testKernel (hB.isDistribution i m) (h hm)

end BVTheory
