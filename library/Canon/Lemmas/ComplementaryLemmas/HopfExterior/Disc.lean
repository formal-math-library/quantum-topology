/-
The closed unit disc as a smooth manifold with boundary.
-/
import Canon.EulerStructure.RelativeVectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The closed unit disc as a manifold with boundary

The closed unit disc of the complex plane is a convex set with interior points, so its inclusion in
the plane is a model with corners, and the disc is a manifold over itself with one chart.  Its
tangent spaces are the complex plane and its boundary is the unit circle.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.discModel`: the model with corners.
* `ComplementaryLemmas.HopfExterior.norm_eq_one_of_mem_boundary`: boundary points have modulus one.
* `ComplementaryLemmas.HopfExterior.isOutward_disc`: at a boundary point the radial vector is directed
  outwards.
* `ComplementaryLemmas.HopfExterior.continuous_discSection`: a continuous complex function is a continuous
  vector field.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The closed unit disc of the complex plane. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

/-- The radial retraction of the complex plane onto the closed unit disc. -/
def discRetraction (w : ℂ) : Disc :=
  ⟨(max 1 ‖w‖)⁻¹ • w, by
    have h : 0 < max 1 ‖w‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

/-- The retraction fixes the points of the disc. -/
theorem discRetraction_coe (d : Disc) : discRetraction d = d :=
  Subtype.ext (by
    show (max 1 ‖(d : ℂ)‖)⁻¹ • (d : ℂ) = d
    rw [max_eq_left (mem_closedBall_zero_iff.1 d.2), inv_one, one_smul])

/-- The closed unit disc as a model with corners: its chart is the inclusion in the plane. -/
def discModel : ModelWithCorners ℝ ℂ Disc :=
  .ofConvexRange
    { toFun := Subtype.val
      invFun := discRetraction
      source := univ
      target := closedBall 0 1
      map_source' := fun d _ => d.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun d _ => discRetraction_coe d
      right_inv' := fun w hw => congrArg Subtype.val (discRetraction_coe ⟨w, hw⟩) }
    rfl (convex_closedBall 0 1) continuous_subtype_val
    (Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun w =>
      (zero_lt_one.trans_le (le_max_left 1 ‖w‖)).ne').smul continuous_id) _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

/-- The chart of the disc is the inclusion in the plane. -/
theorem discModel_apply (d : Disc) : discModel d = (d : ℂ) := rfl

/-- The range of the chart of the disc. -/
theorem range_discModel : range discModel = closedBall (0 : ℂ) 1 := Subtype.range_coe

/-- The inclusion of the disc in the plane is smooth. -/
theorem contMDiff_coe_disc : ContMDiff discModel 𝓘(ℝ, ℂ) ∞ ((↑) : Disc → ℂ) :=
  discModel.contMDiff

/-- The differential of the inclusion of the disc in the plane is the identity. -/
theorem hasMFDerivAt_coe_disc (d : Disc) :
    HasMFDerivAt discModel 𝓘(ℝ, ℂ) ((↑) : Disc → ℂ) d (ContinuousLinearMap.id ℝ ℂ) :=
  discModel.hasMFDerivAt

/-- The preferred chart of the disc at every point is the inclusion in the plane. -/
theorem extChartAt_disc (d d' : Disc) : extChartAt discModel d d' = (d' : ℂ) := by
  simp only [mfld_simps]
  rfl

/-- A boundary point of the disc has modulus one. -/
theorem norm_eq_one_of_mem_boundary {d : Disc} (hd : d ∈ discModel.boundary Disc) :
    ‖(d : ℂ)‖ = 1 := by
  have h : extChartAt discModel d d ∈ frontier (range discModel) := hd
  rw [extChartAt_disc, range_discModel, frontier_closedBall _ one_ne_zero] at h
  exact mem_sphere_zero_iff_norm.1 h

/-- At a point of modulus one the radial vector is directed out of the disc. -/
theorem isOutward_disc {d : Disc} (hd : ‖(d : ℂ)‖ = 1) :
    SmoothEulerStructure.IsOutward discModel d (d : ℂ) := by
  unfold SmoothEulerStructure.IsOutward
  rw [extChartAt_disc, range_discModel, interior_closedBall _ one_ne_zero]
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  have h : (d : ℂ) - t • (d : ℂ) = (1 - t) • (d : ℂ) := by rw [sub_smul, one_smul]
  rw [h, mem_ball_zero_iff, norm_smul, hd, mul_one, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- A continuous complex function along a map into the disc is a continuous family of tangent
vectors. -/
theorem continuous_discSection {Y : Type*} [TopologicalSpace Y] {p : Y → Disc} {f : Y → ℂ}
    (hp : Continuous p) (hf : Continuous f) :
    Continuous fun y => (⟨p y, f y⟩ : TangentBundle discModel Disc) :=
  (tangentBundleModelSpaceHomeomorph discModel).symm.continuous.comp (hp.prodMk hf)

end ComplementaryLemmas.HopfExterior
