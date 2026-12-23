import Canon.AlgebraicTopology.InstantonFloer.Cobordism.CylindricalEnd
import Canon.Lemmas.InstantonFloer.TorusConeCylinder

/-!
# Tests for metrics with cylindrical ends

The example is the product `[0, 1] × (T³, K)`, for a coordinate circle `K` of the flat torus and
a metric `g` of the torus with cone angle `π` along `K`: the metric `dt² + g` with
`t = log (s / (1 - s))` has two cylindrical ends.  Scaled by a factor other than one the ends run
at the wrong speed, and a metric that is bad in the middle is no orbifold metric.
-/

namespace InstantonFloer.Cobordism.CylindricalEndSanity

open Set Filter Topology TorusConeCylinder
open scoped Manifold ContDiff

/-- The incoming collar of the product. -/
theorem isCylindricalCollar_inCollar :
    IsCylindricalCollar (Ico 0 1) (fun y => TorusAxis.cylinder.incl (.inl y))
      {p : Cyl | side p ∈ axisCircle} axisCircle (cylinderMetric coneMetric) coneMetric inCollar :=
  ⟨contMDiffOn_collarMap contDiffOn_inLevel mapsTo_inLevel, injOn_inCollar, isOpen_image_inCollar,
    bijective_mfderivWithin_inCollar, inCollar_zero,
    fun p _ => iff_of_eq (congrArg (· ∈ axisCircle) (side_collarMap p)),
    fun _ hr h0 y _ v w => cylinderMetric_inCollar coneMetric hr h0 y v w⟩

/-- The outgoing collar of the product. -/
theorem isCylindricalCollar_outCollar :
    IsCylindricalCollar (Ioc (-1) 0) (fun y => TorusAxis.cylinder.incl (.inr y))
      {p : Cyl | side p ∈ axisCircle} axisCircle (cylinderMetric coneMetric) coneMetric outCollar :=
  ⟨contMDiffOn_collarMap contDiffOn_outLevel mapsTo_outLevel, injOn_outCollar,
    isOpen_image_outCollar, bijective_mfderivWithin_outCollar, outCollar_zero,
    fun p _ => iff_of_eq (congrArg (· ∈ axisCircle) (side_collarMap p)),
    fun _ hr h0 y _ v w => cylinderMetric_outCollar coneMetric hr h0 y v w⟩

/-- The product of the knotted torus with an interval has the cylindrical-end metric
`dt² + g`. -/
theorem isCylindricalEndMetric_torus :
    IsCylindricalEndMetric productCobordism coneMetric coneMetric isConeAnglePiMetric_coneMetric
      isConeAnglePiMetric_coneMetric (cylinderMetric coneMetric) :=
  ⟨connectedSpace_cylinder,
    isConeAnglePiMetric_cylinderMetric axisCircle_isClosed isConeAnglePiMetric_coneMetric,
    inCollar, outCollar, isCylindricalCollar_inCollar, isCylindricalCollar_outCollar,
    disjoint_collars⟩

/-- A scaled product metric has no cylindrical end, as there `dt² = dr² / r²`. -/
theorem eq_one_of_isCylindricalEndMetric_smul (c : ℝ) (hc : 0 < c)
    (h : IsCylindricalEndMetric productCobordism (fun q => c • coneMetric q)
      (fun q => c • coneMetric q) (isConeAnglePiMetric_smul_coneMetric hc)
      (isConeAnglePiMetric_smul_coneMetric hc) (fun p => c • cylinderMetric coneMetric p)) :
    c = 1 := by
  obtain ⟨j, -, ⟨hs, -, -, hbij, hz, -, hmet⟩, -, -⟩ := h.exists_collars
  have hy := proj_half_notMem_axisCircle
  have ht := (tendsto_collar (contDiffAt_coneMetric_chart hy) hs
    (hbij _ ⟨⟨le_rfl, one_pos⟩, trivial⟩).2 hz).const_mul c
  rw [mul_one] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with r hr
  have e := hmet r ⟨hr.1.le, hr.2⟩ hr.1.ne' _ hy (1, 0) (1, 0)
  refine (Eq.trans ?_ (congrArg (r ^ 2 * ·) e).symm).trans ?_
  · change _ = r ^ 2 * (1 * 1 / r ^ 2 +
      c * (show E3 →L[ℝ] E3 →L[ℝ] ℝ from coneMetric _) 0 0)
    rw [map_zero, mul_zero, add_zero, mul_one]
    field_simp [hr.1.ne']
  · exact mul_left_comm _ _ _

/-- Scaled by a quarter, the product metric has no cylindrical end. -/
theorem not_isCylindricalEndMetric_quarter :
    ¬ IsCylindricalEndMetric productCobordism (fun q => (1 / 4 : ℝ) • coneMetric q)
      (fun q => (1 / 4 : ℝ) • coneMetric q) isConeAnglePiMetric_quarter_coneMetric
      isConeAnglePiMetric_quarter_coneMetric
      (fun p => (1 / 4 : ℝ) • cylinderMetric coneMetric p) :=
  fun h => by
    have := eq_one_of_isCylindricalEndMetric_smul _ (by norm_num) h
    norm_num at this

/-- A metric that vanishes over the middle level is no cylindrical-end metric, though it is
cylindrical near both ends. -/
theorem not_isCylindricalEndMetric_middle :
    ¬ IsCylindricalEndMetric productCobordism coneMetric coneMetric isConeAnglePiMetric_coneMetric
      isConeAnglePiMetric_coneMetric (middleMetric coneMetric) := by
  intro h
  have hp := h.isConeAnglePiMetric.pos middlePoint
    ⟨middlePoint_mem_interior, fun hm => middlePoint_notMem hm⟩
    (EuclideanSpace.single 0 1 : E4) (fun h0 => by
      have h1 : (EuclideanSpace.single 0 1 : E4) = 0 := h0
      simpa using congrArg (fun v : E4 => v 0) h1)
  exact hp.ne' (middleMetric_middlePoint _ _ _)

/-- The sheared cone metric is not the metric of the incoming end of the product: the ends are
identified with the boundary by the given maps. -/
theorem not_isCylindricalEndMetric_sheared :
    ¬ IsCylindricalEndMetric productCobordism (shearConeMetric 1) coneMetric
      isConeAnglePiMetric_shearOne isConeAnglePiMetric_coneMetric
      (cylinderMetric coneMetric) := by
  intro h
  obtain ⟨j, -, ⟨hs, -, -, -, hz, -, hmet⟩, -, -⟩ := h.exists_collars
  have hy := proj_half_notMem_axisCircle
  set u : E3 := WithLp.toLp 2 ![-1, 1, 0]
  have hle := le_of_collar (u := u) (A := (shearConeMetric 1 (Manifold.FlatTorus.proj
      (EuclideanSpace.single 1 (1 / 2))) : E3 →L[ℝ] E3 →L[ℝ] ℝ) u u)
    (contDiffAt_coneMetric_proj hy) hs hz fun r hr => by
      refine (hmet r ⟨hr.1.le, hr.2⟩ hr.1.ne' _ hy (0, u) (0, u)).trans ?_
      simp
      rfl
  have h2 := (coneMetric_eq.symm.trans_le hle).trans_eq shearConeMetric_one_eq
  norm_num at h2

/-- Half a neighbourhood of an inner slice is no collar of it, whatever the metric. -/
theorem not_isCylindricalCollar_slice :
    ¬ IsCylindricalCollar (Ico 0 1) (fun y => sliceCollar (0, y))
      {p : Cyl | side p ∈ axisCircle} axisCircle (sliceMetric coneMetric) coneMetric sliceCollar :=
  fun h => not_isOpen_image_sliceCollar h.2.2.1

end InstantonFloer.Cobordism.CylindricalEndSanity
