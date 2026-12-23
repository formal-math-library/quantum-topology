/-
Lemmas only: the almost complex structure of a tube near the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.PhaseBrane
import Canon.Lemmas.Manifold.FramePush

/-!
# The structure of a tube near the shifted conormal

At the end of the path of almost complex structures the curves in the cotangent bundle of
three-space lie near a knot, where the structure is that of a tube, with the fibres scaled.

## Main definitions

* `BareCurves.IsParameter K b φ K₁ β`: another parameter of a knot, for which the shift is constant.
* `BareCurves.tubeDomain δ`, `BareCurves.IsTubeRadius K N N' δ`: the tubes of radius `δ`.
* `BareCurves.scaledTube K N N' s`: the coordinates of a tube, with the fibres scaled.
* `BareCurves.IsTubeStructure K N N' s δ J V`: structures that are multiplication by `i` there.
* `BareCurves.IsTubeTest`: tests of frames that are pulled back to the tube.

This file contains definitions for lemmas only.
-/

open KnotContact Manifold Set SkeinCount
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The knot `K₁` is the knot `K` with another parameter, for which the shift `b` is `β`. -/
structure IsParameter (K : SpaceKnot) (b φ : ℝ → ℝ) (K₁ : SpaceKnot) (β : ℝ) : Prop where
  pos : 0 < β
  contDiff : ContDiff ℝ ∞ φ
  deriv_pos : ∀ t, 0 < deriv φ t
  add_period : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi
  mul_deriv : ∀ t, b (φ t) * deriv φ t = β
  apply_eq : ∀ t, K₁ 0 t = K 0 (φ t)

/-- The domain of the coordinates of a tube of radius `δ`. -/
def tubeDomain (δ : ℝ) : Set (Fin 3 → ℂ) :=
  {z | z 0 ≠ 0 ∧ |(z 1).re| < δ ∧ |(z 2).re| < δ}

variable (K : SpaceKnot) (N N' : ℝ → Space)

/-- The tube of radius `δ` around the knot is embedded.  In its coordinates the symplectic form and
the two threefolds are those of the standard tube. -/
structure IsTubeRadius (δ : ℝ) : Prop where
  pos : 0 < δ
  contDiffOn : ContDiffOn ℝ ∞ (tubePoint K N N' 1) (tubeDomain δ)
  injOn : InjOn (tubePoint K N N' 1) (tubeDomain δ)
  isOpen_image : ∀ O ⊆ tubeDomain δ, IsOpen O → IsOpen (tubePoint K N N' 1 '' O)
  phaseForm_eq : ∀ z ∈ tubeDomain δ, ∀ v w, phaseForm ![fderiv ℝ (tubePoint K N N' 1) z v,
    fderiv ℝ (tubePoint K N N' 1) z w] = (conj (v 0) * w 0).im / ‖z 0‖ ^ 2 +
      ((conj (v 1) * w 1).im + (conj (v 2) * w 2).im)
  snd_eq_zero_iff : ∀ z ∈ tubeDomain δ, (tubePoint K N N' 1 z).2 = 0 ↔
    ‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0
  mem_knotConormal_iff : ∀ b : ℝ → ℝ, b.Periodic (2 * Real.pi) → ∀ z ∈ tubeDomain δ,
    tubePoint K N N' 1 z ∈ knotConormal K b ↔
      Real.log ‖z 0‖ = b (z 0).arg ∧ (z 1).re = 0 ∧ (z 2).re = 0

/-- The coordinates of a tube around the knot `K`, with the fibres divided by `s`. -/
def scaledTube (s : ℝ) (z : Fin 3 → ℂ) : Phase :=
  ((tubePoint K N N' 1 z).1, s⁻¹ • (tubePoint K N N' 1 z).2)

/-- All points of `V` have coordinates in a tube with the fibres scaled, and there the almost
complex structure `J` is multiplication by `i`. -/
def IsTubeStructure (s δ : ℝ) (J : EndoField Phase Phase) (V : Set Phase) : Prop :=
  ∀ q ∈ V, ∃ z ∈ tubeDomain δ, scaledTube K N N' s z = q ∧
    ∀ v, (show Phase from J q (fderiv ℝ (scaledTube K N N' s) z v)) =
      fderiv ℝ (scaledTube K N N' s) z (Complex.I • v)

/-- The test `closes'` of loops of frames of the standard tube is the pull-back of the test
`closes`, for all scales `s` and radii `δ`. -/
def IsTubeTest (b g φ : ℝ → ℝ) (K₁ : SpaceKnot) (β : ℝ)
    (closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop)
    (closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop) : Prop :=
  ∀ s > 0, ∀ δ > 0, ∀ (ψ : thickening tubeRegion → thickening phaseRegion)
    (hψ : ContMDiff (𝓡 3) (𝓡 3) 1 ψ)
    (ho : (thickeningOrientation tubeRegion).Preserves (thickeningOrientation phaseRegion) ψ),
    (∀ m, phaseBrane K b g N N' (ψ m) = tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ (tubeBrane m)) →
      ∀ c, closes' c ↔ closes ((OrientedFrameBundle.pushMap ho hψ rfl).comp c)

end BareCurves
