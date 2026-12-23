import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanInvertible

/-!
# The core of a quasicategory is its largest Kan complex

Riehl and Verity introduce the core of a quasicategory as the largest Kan complex that it
contains, and describe its simplices afterwards.  The library takes the description; here is the
first form.

## Main results

* `Checks.InfinityCore.isGreatest_core`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace Checks.InfinityCore

/-- **The core of a quasicategory is the greatest of its simplicial subsets that are Kan
complexes.** -/
theorem isGreatest_core (X : SSet.{u}) [Quasicategory X] :
    IsGreatest {A : X.Subcomplex | KanComplex (A : SSet.{u})} (core X) := by
  refine ⟨kanComplex_core_of_innerHorns X, fun A hA Δ s hs e ↦ ?_⟩
  have : KanComplex (A : SSet.{u}) := hA
  exact (isInvertibleEdge_of_kanComplex
    (Edge.mk' ((A : SSet.{u}).map e.op (⟨s, hs⟩ : (A : SSet.{u}).obj Δ)))).map A.ι

end Checks.InfinityCore
