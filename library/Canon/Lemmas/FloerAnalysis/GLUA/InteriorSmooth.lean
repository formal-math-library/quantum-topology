/-
Interior smoothness of weak solutions of quasilinear Cauchy-Riemann systems.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.LocalGain

/-!
# Interior smoothness

A continuous solution of class `W^{1,p}`, `p > 2`, of `∂ₛu + A(z, u) ∂ₜu = B(z, u)`, with smooth
coefficients and `A² = -1`, is smooth and solves the equation classically.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace FloerAnalysis

/-- **Interior smoothness**: a continuous `W^{1,p}` solution of a quasilinear Cauchy-Riemann
system with smooth coefficients is smooth and solves the equation at every point. -/
theorem contDiffOn_of_weak_quasilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {O : Set ((ℝ × ℝ) × E)} (hO : IsOpen O) {A : (ℝ × ℝ) × E → E →L[ℝ] E}
    {B : (ℝ × ℝ) × E → E} (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hA2 : ∀ x ∈ O, ∀ v, A x (A x v) = -v) {u gs gt : ℝ × ℝ → E} (hu : ContinuousOn u U)
    (hmem : ∀ z ∈ U, (z, u z) ∈ O)
    (hgs : ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial U (1, 0) u gs) (hwt : HasWeakPartial U (0, 1) u gt)
    (heq : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z)) :
    ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U,
      fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z) :=
  GLUA.contDiffOn_of_gain (GLUA.localGain hp hp') hU hO hA hB hA2 hu hmem hgs hgt hws hwt heq

end FloerAnalysis
