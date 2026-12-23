/-
Polar coordinates on the sphere.
-/
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Polar coordinates on the sphere

* `EmbeddedContact.StandardTube.polar`: the number with given radius and angle.
* `EmbeddedContact.StandardTube.contMDiffAt_of_coe`,
  `EmbeddedContact.StandardTube.hasMFDerivAt_of_coe`: smoothness in the coordinate `z` is smoothness
  on the sphere.
-/

open scoped Manifold ContDiff
open Manifold3
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace EmbeddedContact.StandardTube

open RadialForm (Space3)

/-- The basis vector of index `i`. -/
def basisVec (i : Fin 3) : Space3 := EuclideanSpace.single i 1

/-- The standard structure at a point upstairs. -/
def structureUpstairs (p : Space3) : Space3 →L[ℝ] Space3 :=
  (-EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (basisVec 0) +
    (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (basisVec 1) +
    ((-(p 1 / 2)) • (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (basisVec 2) +
      (-(p 0 / 2)) • (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (basisVec 2))

section Sphere

attribute [local instance] sphereChartedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A derivative in the coordinate `z` is one on the sphere. -/
theorem hasMFDerivAt_of_coe {g : OnePoint ℂ → N} {w₀ : ℂ} {L : ℂ →L[ℝ] F}
    (h : HasMFDerivAt 𝓘(ℝ, ℂ) I (fun w : ℂ => g w) w₀ L) :
    HasMFDerivAt 𝓘(ℝ, ℂ) I g (w₀ : OnePoint ℂ) L := by
  refine ⟨OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 h.1, ?_⟩
  have e : chartAt ℂ (w₀ : OnePoint ℂ) = chartZero := rfl
  have h2 := h.2
  simp [writtenInExtChartAt, extChartAt, e, Function.comp_def, chartAt_self_eq] at h2 ⊢
  exact h2

/-- Smoothness in the coordinate `z` is smoothness on the sphere. -/
theorem contMDiffAt_of_coe {g : OnePoint ℂ → N} {w₀ : ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (fun w : ℂ => g w) w₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g (w₀ : OnePoint ℂ) := by
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 h.1, ?_⟩
  have e : chartAt ℂ (w₀ : OnePoint ℂ) = chartZero := rfl
  simpa [extChartAt, e, Function.comp_def, chartAt_self_eq] using h.2

end Sphere

attribute [local instance] sphereChartedSpace

/-- The non-zero complex number at radius `r` and angle `2 π t`. -/
def polar (r t : ℝ) : ℂ := (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- The norm of a polar point. -/
theorem norm_polar {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖polar r t‖ = r := by
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
    Real.norm_of_nonneg hr.le]

/-- The coordinate circle of radius `r` round infinity, run backwards, is a polar circle. -/
theorem chartInfty_symm_polar {r : ℝ} (hr : 0 < r) (t : ℝ) :
    chartInfty.symm (chartInfty OnePoint.infty +
      (r : ℂ) * Complex.exp (-(2 * Real.pi * t : ℝ) * Complex.I)) = (polar r⁻¹ t : OnePoint ℂ) := by
  rw [chartInfty_apply, sphereInv_infty, chartZero_coe, zero_add, chartInfty_symm_apply,
    sphereInv_coe_of_ne (by simp [hr.ne'])]
  congr 1
  rw [polar, mul_inv, ← Complex.exp_neg]
  push_cast
  ring_nf

/-- The coordinate circle of radius `r` round the origin is a polar circle. -/
theorem chartZero_symm_polar (r t : ℝ) :
    chartZero.symm (chartZero ((0 : ℂ) : OnePoint ℂ) +
      (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) = (polar r t : OnePoint ℂ) := by
  rw [chartZero_coe, zero_add, chartZero_symm_apply, polar]

end EmbeddedContact.StandardTube
