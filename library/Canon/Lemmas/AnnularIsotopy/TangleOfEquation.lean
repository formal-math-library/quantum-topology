/-
Annular Temperley–Lieb tangles in the plane given by real equations.
-/
import Canon.Lemmas.AnnularIsotopy.LocalEquation
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle

/-!
# Annular tangles given by real equations

* `ComparisonTheorems.AnnularIsotopy.Examples.ofSign`, `ComparisonTheorems.AnnularIsotopy.Examples.ofZeros`:
  the zeros of a real function in the annulus, as a tangle whose shading is the sign of the
  function.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

variable {a b : ShadedObj}

/-- The zeros in the annulus of a real function `G`, as an annular Temperley–Lieb tangle.  Near each
zero the function agrees in the annulus with a smooth function `g` that is regular there, its zeros
on the boundary are the marked points, and there `g` changes in the horizontal direction.  A region
is shaded when `G` is positive there. -/
def ofSign (G : ℂ → ℝ) (hG : ContinuousOn G (annulus a.weight b.weight))
    (hfr : ∀ p ∈ frontier (annulus a.weight b.weight),
      G p = 0 ↔ p ∈ annulusMarks a.weight b.weight)
    (hreg : ∀ p ∈ annulus a.weight b.weight, G p = 0 → ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ (p ∈ annulusMarks a.weight b.weight → fderiv ℝ g p 1 ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, q ∈ annulus a.weight b.weight → G q = g q)
    (ha : decide (0 < G 0) = markShade a) (hb : decide (0 < G ⟨-1 / 2, -1 / 2⟩) = markShade b) :
    GeometricTangle a b where
  curve := {z ∈ annulus a.weight b.weight | G z = 0}
  smooth := by
    refine exists_isSubmanifold_of_equations ?_ fun p hp => ?_
    · ext p
      constructor
      · exact fun hp => (hfr p hp.2).1 hp.1.2
      · intro hp
        have hpf := annulusMarks_subset_frontier hp
        exact ⟨⟨(isClosed_annulus _ _).frontier_subset hpf, (hfr p hpf).2 hp⟩, hpf⟩
    · obtain ⟨g, hg, hd, hm, hGg⟩ := hreg p hp.1 hp.2
      refine ⟨g, hg, hd, hm, ?_⟩
      filter_upwards [hGg] with q hq
      exact and_congr_right fun hqA => by rw [hq hqA]
  shaded := ⟨_, isShading_sign hG (fun p hp => (hfr p hp).1) hreg, ha, hb⟩
  isCompact := by
    have h := hG.preimage_isClosed_of_isClosed (isClosed_annulus a.weight b.weight)
      (isClosed_singleton (x := (0 : ℝ)))
    exact (isCompact_annulus _ _).of_isClosed_subset h inter_subset_left

/-- The zeros in the annulus of a smooth real function that is regular at each of them, as an
annular Temperley–Lieb tangle.  The zeros on the boundary are the marked points, where the function
changes in the horizontal direction.  A region is shaded when the function is positive there. -/
def ofZeros (F : ℂ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hfr : ∀ p ∈ frontier (annulus a.weight b.weight),
      F p = 0 ↔ p ∈ annulusMarks a.weight b.weight)
    (hreg : ∀ p ∈ annulus a.weight b.weight, F p = 0 → fderiv ℝ F p ≠ 0 ∧
      (p ∈ annulusMarks a.weight b.weight → fderiv ℝ F p 1 ≠ 0))
    (ha : decide (0 < F 0) = markShade a) (hb : decide (0 < F ⟨-1 / 2, -1 / 2⟩) = markShade b) :
    GeometricTangle a b :=
  ofSign F hF.continuous.continuousOn hfr
    (fun p hp h0 => ⟨F, hF, (hreg p hp h0).1, (hreg p hp h0).2, Filter.Eventually.of_forall
      fun _ _ => rfl⟩) ha hb

end ComparisonTheorems.AnnularIsotopy.Examples
