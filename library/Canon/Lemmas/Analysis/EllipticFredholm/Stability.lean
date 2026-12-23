/-
The index is constant on segments of Fredholm operators.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# The index on segments

A segment of Fredholm operators between Banach spaces has constant index.

## Main results

* `EllipticFredholm.index_eq_of_segment`: constancy on a segment.
-/

open Filter Topology
open ContinuousLinearMap (IsFredholm)

namespace EllipticFredholm

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- In a segment of Fredholm operators the index is constant. -/
theorem index_eq_of_segment {A B : X →L[𝕜] Y}
    (h : ∀ t : unitInterval, IsFredholm (A + ((t : ℝ) : 𝕜) • (B - A))) :
    A.toLinearMap.index = B.toLinearMap.index := by
  have hcont : Continuous fun t : unitInterval => A + ((t : ℝ) : 𝕜) • (B - A) := by fun_prop
  obtain ⟨-, h2⟩ := FloerAnalysis.isFredholm_index_eq_of_preconnected hcont
    (fun t => ⟨(h t).finite_ker, (h t).isClosed_range⟩) (h 0) 1
  simpa using h2.symm

end EllipticFredholm
