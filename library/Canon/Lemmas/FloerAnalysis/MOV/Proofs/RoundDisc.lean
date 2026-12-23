/-
Tube coordinates about the unit circle of the horizontal plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The tube about the unit circle

The horizontal plane of space and the position of a point in the meridian discs of its unit
circle.

## Main definitions

* `FloerAnalysis.MOV.planePoint`, `FloerAnalysis.MOV.tubeVec`: the plane of the tube and the
  position in the meridian discs.
-/

noncomputable section

open Set Filter Function Metric Topology Complex
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MOV

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of the horizontal plane with complex coordinate `z`. -/
def planePoint (z : ℂ) : E3 :=
  !₂[z.re, z.im, 0]

/-- The position of a point in the meridian disc of the unit circle: the inward distance from the
circle and the depth. -/
def tubeVec (p : E3) : ℂ :=
  ⟨1 - √(p 0 ^ 2 + p 1 ^ 2), -p 2⟩

theorem tubeVec_planePoint (z : ℂ) : tubeVec (planePoint z) = ((1 - ‖z‖ : ℝ) : ℂ) := by
  have : √(z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  apply Complex.ext <;> simp [tubeVec, planePoint, this]

theorem norm_tubeVec_planePoint (z : ℂ) : ‖tubeVec (planePoint z)‖ = |‖z‖ - 1| := by
  rw [tubeVec_planePoint, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

theorem contDiff_planePoint : ContDiff ℝ ∞ planePoint :=
  contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [planePoint]
    exacts [Complex.reCLM.contDiff, Complex.imCLM.contDiff, contDiff_const]

/-- The distance from the axis of a point close to the circle is positive. -/
theorem axis_pos {p : E3} (hp : ‖tubeVec p‖ < 1) : 0 < √(p 0 ^ 2 + p 1 ^ 2) := by
  have := (Complex.abs_re_le_norm (tubeVec p)).trans_lt hp
  linarith [(abs_lt.1 (show |1 - √(p 0 ^ 2 + p 1 ^ 2)| < 1 from this)).2]

theorem contDiffAt_tubeVec {p : E3} (hp : 0 < √(p 0 ^ 2 + p 1 ^ 2)) :
    ContDiffAt ℝ ∞ tubeVec p := by
  have hi : ∀ i, ContDiffAt ℝ ∞ (fun q : E3 => q i) p := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun q : E3 => 1 - √(q 0 ^ 2 + q 1 ^ 2)) p :=
    contDiffAt_const.sub ((((hi 0).pow 2).add ((hi 1).pow 2)).sqrt (Real.sqrt_pos.1 hp).ne')
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p (ha.prodMk (hi 2).neg) :)

theorem continuous_tubeVec : Continuous tubeVec :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : E3 => (1 - √(p 0 ^ 2 + p 1 ^ 2), -p 2)) (by fun_prop)

end FloerAnalysis.MOV

end
