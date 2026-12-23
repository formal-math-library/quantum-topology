/-
The column beside the new core in which the core and the marked point show parallel strands.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.CoreChart
import Canon.DGGPR.Proofs.Local.CubeFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The column beside the new core

Space is mapped to the coordinates about the new core so that the vertical line over `(1/2, 1/4)`
follows the core, the one over `(1/2, 3/4)` the vertical over the marked point of the band, both
upwards, and the first coordinate direction goes to the direction away from the core.

## Main definitions

* `DGGPR.Spanning.planeShear`, `DGGPR.Spanning.columnMap`.
* `DGGPR.Spanning.BandSurgery.columnChart`.

## Main results

* `DGGPR.Spanning.BandSurgery.injOn_columnChart`.
* `DGGPR.Spanning.BandSurgery.preservesAt_columnChart`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function BordismB

noncomputable section

universe u

namespace DGGPR.Spanning

/-- A shear of the plane carrying `(1/2, 1/4)` to `0` and `(1/2, 3/4)` to `(1/2, 0)`, with the
first coordinate direction fixed at both points. -/
def planeShear (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + q.2 - 3 / 4, Real.sin (4 * π * (q.1 + q.2 - 3 / 4)) / (4 * π) - (q.1 - 1 / 2))

theorem injective_planeShear : Injective planeShear := fun q q' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' : q.1 + q.2 - 3 / 4 = q'.1 + q'.2 - 3 / 4 := h1
  have h2' : Real.sin (4 * π * (q.1 + q.2 - 3 / 4)) / (4 * π) - (q.1 - 1 / 2) =
      Real.sin (4 * π * (q'.1 + q'.2 - 3 / 4)) / (4 * π) - (q'.1 - 1 / 2) := h2
  rw [h1'] at h2'
  exact Prod.ext (by linarith) (by linarith)

theorem planeShear_low : planeShear (1 / 2, 1 / 4) = 0 := by
  refine Prod.ext ?_ ?_ <;> norm_num [planeShear]

theorem planeShear_high : planeShear (1 / 2, 3 / 4) = (1 / 2, 0) := by
  refine Prod.ext ?_ ?_
  · norm_num [planeShear]
  · show Real.sin (4 * π * (1 / 2 + 3 / 4 - 3 / 4)) / (4 * π) - (1 / 2 - 1 / 2) = 0
    rw [show 4 * π * (1 / 2 + 3 / 4 - 3 / 4) = 2 * π by ring, Real.sin_two_pi]
    norm_num

/-- The angle along the core at a height of the column. -/
def columnAngle (z : ℝ) : ℝ :=
  π / 4 + (z - 1 / 2) * (π / 16)

/-- The region of space of the column chart. -/
def columnRegion : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (-2 : ℝ) 3}

theorem isOpen_columnRegion : IsOpen columnRegion :=
  isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)

theorem column_subset_columnRegion : column ⊆ columnRegion := fun _ h =>
  ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

theorem columnAngle_mem {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 3) : columnAngle z ∈ Ioo 0 (π / 2) := by
  obtain ⟨h1, h2⟩ := hz
  constructor <;> simp only [columnAngle] <;> nlinarith [Real.pi_pos]

theorem strictMono_columnAngle : StrictMono columnAngle := fun a b h => by
  have : (a - 1 / 2) * (π / 16) < (b - 1 / 2) * (π / 16) :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  simp only [columnAngle]
  linarith

theorem cos_columnAngle_pos {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 3) : 0 < Real.cos (columnAngle z) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(columnAngle_mem hz).1, Real.pi_pos],
    (columnAngle_mem hz).2⟩

/-- The angle and the sheared position, scaled so that the vertical lines go to lines over fixed
heights of the band. -/
def columnMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (columnAngle p.2.2, (planeShear (p.1, p.2.1)).1 / Real.cos (columnAngle p.2.2),
    (planeShear (p.1, p.2.1)).2 / Real.cos (columnAngle p.2.2))

theorem injOn_columnMap : InjOn columnMap columnRegion := fun p hp p' hp' h => by
  obtain ⟨h1, h2, h3⟩ := (by simpa [columnMap, Prod.ext_iff] using h :
    columnAngle p.2.2 = columnAngle p'.2.2 ∧ _ ∧ _)
  have hz := strictMono_columnAngle.injective h1
  rw [← hz] at h2 h3
  have hc := (cos_columnAngle_pos hp).ne'
  have e := injective_planeShear (Prod.ext ((div_left_inj' hc).1 h2) ((div_left_inj' hc).1 h3))
  exact Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext (Prod.ext_iff.1 e).2 hz)

/-- The shear with the height moved to the first place. -/
def shearMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (columnAngle p.2.2, planeShear (p.1, p.2.1))

/-- The division of the plane coordinates by the cosine of the first. -/
def scaleMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 / Real.cos p.1, p.2.2 / Real.cos p.1)

theorem contDiff_shearMap : ContDiff ℝ ∞ shearMap := by
  unfold shearMap columnAngle planeShear
  fun_prop

theorem contDiffAt_scaleMap {p : ℝ × ℝ × ℝ} (hp : Real.cos p.1 ≠ 0) :
    ContDiffAt ℝ ∞ scaleMap p := by
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos p.1) p := by fun_prop
  exact contDiffAt_fst.prodMk (((contDiffAt_fst.comp p contDiffAt_snd).div hc hp).prodMk
    ((contDiffAt_snd.comp p contDiffAt_snd).div hc hp))

theorem contDiffOn_columnMap : ContDiffOn ℝ ∞ columnMap columnRegion := fun p hp =>
  ((contDiffAt_scaleMap (p := shearMap p) (cos_columnAngle_pos hp).ne').comp p
    contDiff_shearMap.contDiffAt).contDiffWithinAt

theorem preservesAt_shearMap (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) shearMap p := by
  refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set s : ℝ := 4 * π * (p.1 + p.2.1 - 3 / 4)
  have hX : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) X p := X.hasFDerivAt
  have hY : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) Y p := Y.hasFDerivAt
  have hZ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) Z p := Z.hasFDerivAt
  have h : HasFDerivAt shearMap (((π / 16) • Z).prod
      ((X + Y).prod ((4 * π)⁻¹ • (Real.cos s • (4 * π) • (X + Y)) - X))) p :=
    (((hZ.sub_const (1 / 2)).mul_const (π / 16)).const_add (π / 4)).prodMk
      (((hX.add hY).sub_const (3 / 4)).prodMk
        ((((((hX.add hY).sub_const (3 / 4)).const_mul (4 * π)).sin).mul_const _).sub
          (hX.sub_const (1 / 2))))
  rw [h.fderiv]
  simp [RibbonGraphB.det3, X, Y, Z]
  exact mul_lt_mul_of_pos_right (sub_lt_self _ one_pos) (by positivity)

theorem preservesAt_scaleMap {p : ℝ × ℝ × ℝ} (hp : Real.cos p.1 ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) scaleMap p := by
  refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hX : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) X p := X.hasFDerivAt
  have hY : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) Y p := Y.hasFDerivAt
  have hZ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) Z p := Z.hasFDerivAt
  have hd := (hasDerivAt_inv hp).comp_hasFDerivAt p hX.cos
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ =>
      (q.1, q.2.1 * (Real.cos q.1)⁻¹, q.2.2 * (Real.cos q.1)⁻¹)) _ p :=
    hX.prodMk ((hY.mul hd).prodMk (hZ.mul hd))
  rw [show scaleMap = fun q => (q.1, q.2.1 * (Real.cos q.1)⁻¹, q.2.2 * (Real.cos q.1)⁻¹) from
    funext fun q => by simp [scaleMap, div_eq_mul_inv], h.fderiv]
  simp [RibbonGraphB.det3, X, Y, Z]
  positivity

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The chart of the column. -/
def columnChart : ℝ × ℝ × ℝ → B.manifold.carrier :=
  B.coreMap ∘ columnMap

theorem contMDiffOn_columnChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.columnChart columnRegion :=
  B.contMDiff_coreMap.comp_contMDiffOn contDiffOn_columnMap.contMDiffOn

theorem injOn_columnChart : InjOn B.columnChart columnRegion := fun p hp p' hp' h => by
  obtain ⟨⟨m, hm⟩, h2⟩ := B.coreMap_eq_iff.1 h
  refine injOn_columnMap hp hp' (Prod.ext ?_ h2)
  obtain ⟨a1, a2⟩ := columnAngle_mem hp
  obtain ⟨b1, b2⟩ := columnAngle_mem hp'
  change B.sense * columnAngle p.2.2 = B.sense * columnAngle p'.2.2 + m * (2 * π) at hm
  have hs : B.sense * (columnAngle p.2.2 - columnAngle p'.2.2) = m * (2 * π) := by linarith
  have hm0 : m = 0 := by
    have habs : |(m : ℝ) * (2 * π)| < 2 * π := by
      rw [← hs, abs_mul]
      have : |B.sense| = 1 := by
        rcases Int.units_eq_one_or B.sign with h | h <;> simp [sense, h]
      rw [this, one_mul, abs_lt]
      constructor <;> linarith [Real.pi_pos]
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at habs
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
  rw [hm0, Int.cast_zero, zero_mul] at hs
  exact sub_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left B.sense_ne_zero)

theorem preservesAt_columnChart {p : ℝ × ℝ × ℝ} (hp : p ∈ columnRegion) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      B.manifold.orientation B.columnChart p := by
  have hc : Real.cos (shearMap p).1 ≠ 0 := (cos_columnAngle_pos hp).ne'
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) columnMap p :=
    ((contDiffOn_columnMap.contDiffAt (isOpen_columnRegion.mem_nhds hp)).differentiableAt
      (by simp)).mdifferentiableAt
  exact (B.preservesAt_coreMap _).comp
    (((preservesAt_scaleMap hc).comp (preservesAt_shearMap p)
      ((contDiffAt_scaleMap hc).differentiableAt (by simp)).mdifferentiableAt
      (contDiff_shearMap.differentiable (by simp) p).mdifferentiableAt))
    (B.contMDiff_coreMap.mdifferentiableAt (by simp)) hd

end BandSurgery

end DGGPR.Spanning

end
