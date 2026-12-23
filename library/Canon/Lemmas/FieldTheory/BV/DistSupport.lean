/-
The support of a distribution is the complement of the largest open set on which it vanishes.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional

/-!
# The support of a distribution

A distribution vanishes on an open set if it is zero on all test kernels with support in that set.
There is a largest such set, and the support is its complement.

## Main results

* `BVTheory.IsDistribution.disjoint_distSupport_iff`: where a distribution vanishes.
-/

open Set
open scoped Manifold ContDiff

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ} {F : Functional E k}

/-- **The support is the complement of the largest open set on which the distribution vanishes**: a
distribution is zero on the test kernels with support in an open set exactly if that set does not
meet its support. -/
theorem IsDistribution.disjoint_distSupport_iff (hF : IsDistribution F) {U : Set (Fin k → M)}
    (hU : IsOpen U) :
    Disjoint U (distSupport F) ↔ ∀ s, IsTestKernel s → tsupport s ⊆ U → F s = 0 :=
  ⟨fun h _ hs hsU => hF.isTestFunctional.apply_of_disjoint hs (h.mono_left hsU),
    fun h => disjoint_left.2 fun _ hx => notMem_distSupport hU hx h⟩

end BVTheory
