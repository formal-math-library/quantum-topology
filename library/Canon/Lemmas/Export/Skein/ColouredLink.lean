import Canon.Export.Skein.ColouredLink

/-!
# Coloured framed links as sums of cables

The bands of a framed link with coloured components give the sum of its cables.

## Main results

* `Export.colouredLink_eq_threadFamily`.
-/

open scoped Manifold ContDiff
open Polynomial

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]

/-- The element given by a coloured framed link is the combination of its cables. -/
theorem colouredLink_eq_threadFamily (o : Manifold.Orientation I M) (A : Rˣ) {n : ℕ}
    (P : Fin n → R[X]) {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) :
    colouredLink o A P b = Skein.threadFamily o A P b :=
  if_pos hb

end Export
