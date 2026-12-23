/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/Convolution.lean
  Copyright (c) 2022 Floris van Doorn. Authors: Floris van Doorn
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace MeasureTheory

variable {G 𝕜 E E' F : Type*} [MeasurableSpace G] [Group G] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- The *convolution product* of two functions `f₁ : G → E` and `f₂ : G → E'` on a group `G`,
taken with respect to a measure `μ` and a bilinear pairing `L` of the values:
`(f₁ * f₂)(h) = ∫_G L (f₁ g) (f₂ (g⁻¹ h)) dμ(g)`. In the source, `G` is a locally compact group,
`μ` a Haar measure, the functions are compactly supported and `L` is multiplication. Those are
hypotheses of the statements; when the integrand is not integrable the Bochner integral is `0`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.4, unnumbered, eq. (32) (p. 67).
Catalogue: rt-def-convolution-product. -/
noncomputable def mconvolution (f₁ : G → E) (f₂ : G → E') (L : E →L[𝕜] E' →L[𝕜] F)
    (μ : Measure G) : G → F :=
  fun h ↦ ∫ g, L (f₁ g) (f₂ (g⁻¹ * h)) ∂μ

/-- The value of the convolution product at `h`, by definition.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.4, unnumbered, eq. (32) (p. 67).
Catalogue: rt-def-convolution-product. -/
@[simp]
theorem mconvolution_apply (f₁ : G → E) (f₂ : G → E') (L : E →L[𝕜] E' →L[𝕜] F)
    (μ : Measure G) (h : G) :
    mconvolution f₁ f₂ L μ h = ∫ g, L (f₁ g) (f₂ (g⁻¹ * h)) ∂μ :=
  rfl

end MeasureTheory
