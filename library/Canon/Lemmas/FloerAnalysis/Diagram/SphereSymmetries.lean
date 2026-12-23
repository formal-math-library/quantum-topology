/-
Linear symmetries of the Riemann sphere and diagrams exchanged by them.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Symmetries of the Riemann sphere

A real linear automorphism of the plane that commutes with inversion, for instance complex
conjugation or `z ↦ -z`, extends to a diffeomorphism of the sphere `OnePoint ℂ`, which in the
charts at every point is the linear map itself.  A small diagram of genus zero is given together
with its image under `z ↦ -z` and with a variant that differs in one basepoint.

## Main definitions and results

* `FloerAnalysis.SphereSymmetries.sphereExtend`: the extension and its derivative.
* `FloerAnalysis.SphereSymmetries.conjSphere`, `negSphere`: conjugation and `z ↦ -z`.
* `FloerAnalysis.SphereSymmetries.crossedDiagram`, `mirroredDiagram`, `shiftedBasepointDiagram`.
-/

open Set Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace SphereSymmetries

open PlaneCircles SphereDiagrams

variable (L : ℂ ≃L[ℝ] ℂ) (hL : ∀ z, L z⁻¹ = (L z)⁻¹)

/-- The extension of a linear map of the plane to the sphere, fixing `∞`. -/
def extend (x : OnePoint ℂ) : OnePoint ℂ := OnePoint.map L x

/-- The extension at a point of the plane. -/
theorem extend_coe (z : ℂ) : extend L z = ((L z : ℂ) : OnePoint ℂ) := rfl

/-- The extension fixes `∞`. -/
theorem extend_infty : extend L (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := rfl

include hL in
/-- The extension commutes with inversion. -/
theorem extend_sphereInv (x : OnePoint ℂ) : extend L (sphereInv x) = sphereInv (extend L x) := by
  induction x using OnePoint.rec with
  | infty => simp [extend_coe, extend_infty]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp [extend_coe, extend_infty]
    · have hz' : L z ≠ 0 := by simpa using hz
      rw [sphereInv_coe_of_ne hz, extend_coe, extend_coe, sphereInv_coe_of_ne hz', hL]

include hL in
/-- In the charts at any point the extension is the linear map. -/
theorem writtenInExtChartAt_extend (x : OnePoint ℂ) (w : ℂ) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x (extend L) w = L w := by
  induction x using OnePoint.rec with
  | infty =>
    change chartInfty (extend L (chartInfty.symm w)) = L w
    rw [chartInfty_symm_apply, chartInfty_apply, extend_sphereInv L hL, sphereInv_sphereInv,
      extend_coe, chartZero_coe]
  | coe z =>
    change chartZero (extend L (chartZero.symm w)) = L w
    rw [chartZero_symm_apply, extend_coe, chartZero_coe]

/-- The extension is continuous. -/
theorem continuous_extend : Continuous (extend L) :=
  L.toHomeomorph.onePointCongr.continuous

include hL in
/-- The extension is smooth. -/
theorem contMDiff_extend : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extend L) := fun x => by
  rw [contMDiffAt_iff]
  exact ⟨(continuous_extend L).continuousAt, L.contDiff.contDiffWithinAt.congr
    (fun w _ => writtenInExtChartAt_extend L hL x w) (writtenInExtChartAt_extend L hL x _)⟩

include hL in
/-- The derivative of the extension is the linear map at every point. -/
theorem mfderiv_extend (x : OnePoint ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extend L) x : ℂ →L[ℝ] ℂ) = (L : ℂ →L[ℝ] ℂ) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extend L) x (L : ℂ →L[ℝ] ℂ) :=
    ⟨(continuous_extend L).continuousAt, (L : ℂ →L[ℝ] ℂ).hasFDerivWithinAt.congr
      (fun w _ => writtenInExtChartAt_extend L hL x w) (writtenInExtChartAt_extend L hL x _)⟩
  exact h.mfderiv

include hL in
/-- The inverse of a linear map that commutes with inversion does so too. -/
theorem symm_inv (z : ℂ) : L.symm z⁻¹ = (L.symm z)⁻¹ :=
  L.injective (by simp [hL])

/-- A linear automorphism of the plane that commutes with inversion, as a diffeomorphism of the
sphere. -/
def sphereExtend (hL : ∀ z, L z⁻¹ = (L z)⁻¹) : OnePoint ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ where
  toFun := extend L
  invFun := extend L.symm
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => simp [extend_coe]
  right_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => simp [extend_coe]
  contMDiff_toFun := contMDiff_extend L hL
  contMDiff_invFun := contMDiff_extend L.symm (symm_inv L hL)

/-- Complex conjugation of the sphere. -/
def conjSphere : OnePoint ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ :=
  sphereExtend Complex.conjCLE fun z => map_inv₀ (starRingEnd ℂ) z

/-- The half turn `z ↦ -z` of the sphere. -/
def negSphere : OnePoint ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ :=
  sphereExtend (ContinuousLinearEquiv.neg ℝ) fun z => by simp

/-- The extension carries round circles to round circles when the linear map is an isometry. -/
theorem range_sphereExtend_comp (hiso : ∀ z, ‖L z‖ = ‖z‖) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    range (sphereExtend L hL ∘ planeCircle c r) = range (planeCircle (L c) r) := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨?_, fun h => absurd h (infty_notMem_range_planeCircle _ r)⟩
    rintro ⟨u, hu⟩
    exact absurd hu (OnePoint.coe_ne_infty _)
  | coe z =>
    obtain ⟨y, rfl⟩ := L.surjective z
    have e : ((L y : ℂ) : OnePoint ℂ) = sphereExtend L hL ((y : ℂ) : OnePoint ℂ) := rfl
    rw [coe_mem_range_planeCircle hr, ← map_sub, hiso, ← coe_mem_range_planeCircle hr, e,
      range_comp]
    exact (show Function.Injective (sphereExtend L hL) from
      (sphereExtend L hL).injective).mem_set_image

/-- Circles of radius `1` about `0` and `1 / 2`, basepoints `1 / 4` and `3`. -/
abbrev crossedDiagram : PointedDiagram :=
  twoPointed 0 (1 / 2) 1 1 (1 / 4) 3 one_pos one_pos (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)

/-- The image of `crossedDiagram` under `z ↦ -z`. -/
abbrev mirroredDiagram : PointedDiagram :=
  twoPointed 0 (-(1 / 2)) 1 1 (-(1 / 4)) (-3) one_pos one_pos (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)

/-- The circles of `crossedDiagram` with the basepoints `1 / 4` and `4`. -/
abbrev shiftedBasepointDiagram : PointedDiagram :=
  twoPointed 0 (1 / 2) 1 1 (1 / 4) 4 one_pos one_pos (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)

end SphereSymmetries

end FloerAnalysis
