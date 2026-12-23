import Canon.Bridge.Proofs.Diagram.PretzelCode
import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Knot.Pretzel

/-!
# Pretzel knots with three bands in the two parts of the library

A pretzel knot of the 3-sphere with three bands, none empty, is isotopic to the image of a knot
of space that is the same pretzel knot in period one.

## Main results

* `Knot.IsPretzel.exists_isotopicB_toSphere`
* `Knot.IsPretzel.exists_isotopicB_two_three`: the knots `P(-2, 3, n)`, `n` not zero.
-/

open scoped Manifold

namespace Knot

variable {a b c : ℤ} {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A pretzel knot of the sphere with three bands, none empty, comes from one of period one in
space. -/
theorem IsPretzel.exists_isotopicB_toSphere (h : IsPretzel [a, b, c] K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K₀.toSphere ∧ K₀.toPeriodOneKnot.IsPretzel [a, b, c] := by
  obtain ⟨o, L, hL, hd⟩ := h
  exact ⟨L, hL, hd.represents_toUnoriented
    (Diagram.isIso_pretzel_three_toUnoriented ha hb hc)⟩

/-- The pretzel knots `P(-2, 3, n)` of the sphere come from knots of period one in space. -/
theorem IsPretzel.exists_isotopicB_two_three {n : ℤ} (h : IsPretzel [-2, 3, n] K) (hn : n ≠ 0) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K₀.toSphere ∧ K₀.toPeriodOneKnot.IsPretzel [-2, 3, n] :=
  h.exists_isotopicB_toSphere (by decide) (by decide) hn

end Knot
