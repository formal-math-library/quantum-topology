import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Product bands of the strata of a link

The free coordinates at a cone point of codimension `i + 1` hold the strata of the link and those
of the wall along the stratum.  For every `m < i` a projection takes the coordinates of the
stratum of codimension `m + 1`, and a radial coordinate measures the distance from it.  A family
of strata is a product in the bands when, near the hyperplane of the radial coordinate `m`, one
may replace the component in these coordinates of a point by a point of the stratum `m + 1`.

## Main definitions

* `CobordismSingularities.Extend.BandCoords F i`: the projections and radial coordinates.
* `CobordismSingularities.Extend.BandCoords.IsProduct w c S T`: in the bands of relative width
  `c` the strata `S` project to deeper ones, and those of `T` lie in their coordinates.

## Main results

* `CobordismSingularities.Extend.BandCoords.radial_replace`: replacing keeps the radial coordinate.
-/

open scoped ContDiff

namespace CobordismSingularities.Extend

/-- The coordinates of the strata below the codimension `i + 1`: nested projections and radial
coordinates, the deeper ones kept by the projections. -/
structure BandCoords (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (i : ℕ) where
  /-- The projection onto the coordinates of the stratum of codimension `m + 1`. -/
  proj : Fin i → F →L[ℝ] F
  /-- The radial coordinate of codimension `m + 1`. -/
  radial : Fin i → F →L[ℝ] ℝ
  proj_proj : ∀ {m m' : Fin i}, m ≤ m' → ∀ x,
    proj m' (proj m x) = proj m' x ∧ proj m (proj m' x) = proj m' x
  radial_proj : ∀ {m m' : Fin i} (x : F),
    radial m' (proj m x) = if m < m' then radial m' x else 0

namespace BandCoords

variable {F Q : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {i : ℕ} (B : BandCoords F i)

/-- Widths of the bands: positive smooth functions of the coordinates of the deeper stratum. -/
structure IsWidth (w : Fin i → F × Q → ℝ) : Prop where
  contDiff : ∀ m, ContDiff ℝ ∞ (w m)
  pos : ∀ m q, 0 < w m q
  proj : ∀ m q, w m (B.proj m q.1, q.2) = w m q

/-- The band of relative width `c` of the radial coordinate `m`. -/
def band (w : Fin i → F × Q → ℝ) (c : ℝ) (m : Fin i) : Set (F × Q) :=
  {q | |B.radial m q.1| < c * w m q}

/-- The component in the coordinates of the stratum `m + 1` replaced by the point `y`. -/
def replace (m : Fin i) (x y : F) : F :=
  x + (y - B.proj m x)

/-- In the bands of relative width `c` the family `S` projects to its deeper strata, and the
deeper strata of `T` lie in their coordinates. -/
structure IsProduct (w : Fin i → F × Q → ℝ) (c : ℝ) (S T : Fin (i + 1) → Set (F × Q)) : Prop where
  proj_mem : ∀ (m : Fin i) (j : Fin (i + 1)), j ≤ m.castSucc → ∀ q ∈ S j, q ∈ B.band w c m →
    (B.proj m q.1, q.2) ∈ S m.succ
  support : ∀ (m : Fin i), ∀ q ∈ T m.succ, B.proj m q.1 = q.1

variable {B} {w : Fin i → F × Q → ℝ} {c c' : ℝ} {S T : Fin (i + 1) → Set (F × Q)}
  {h g : Fin (i + 1) → F × Q → F}

/-- The replaced component. -/
theorem proj_replace (m : Fin i) (x : F) {y : F} (hy : B.proj m y = y) :
    B.proj m (B.replace m x y) = y := by
  rw [replace, map_add, map_sub, hy, (B.proj_proj le_rfl x).1, add_sub_cancel]

/-- Replacing twice. -/
theorem replace_replace (m : Fin i) (x : F) {y : F} (hy : B.proj m y = y) (y' : F) :
    B.replace m (B.replace m x y) y' = B.replace m x y' := by
  unfold replace
  rw [show B.proj m (x + (y - B.proj m x)) = y from proj_replace m x hy]
  abel

/-- Replacing keeps the radial coordinate of the band. -/
theorem radial_replace (m : Fin i) (x : F) {y : F} (hy : B.proj m y = y) :
    B.radial m (B.replace m x y) = B.radial m x := by
  rw [replace, map_add, map_sub, B.radial_proj, if_neg (lt_irrefl m), ← hy, B.radial_proj,
    if_neg (lt_irrefl m), sub_zero, add_zero]

end BandCoords

end CobordismSingularities.Extend
