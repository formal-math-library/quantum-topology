/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The quotient of punctured space by a scaling

The quotient of `ℝ³ ∖ 0` by multiplication with `exp (2π)` is `S¹ × S²`, by the map
`y ↦ (exp (i log |y|), y / |y|)`.  The local inverses of this map are charts, whose changes are
multiplications with constants, so a tangent vector divided by the length of the point that it
stands at is independent of the chart: the tangent bundle is trivial.

## Main definitions

* `ScalingQuotient.Space`, `ScalingQuotient.proj`: the closed three-manifold and the projection.
* `ScalingQuotient.coord`, `ScalingQuotient.vector`: the trivialisation of its tangent bundle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace ScalingQuotient

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of three-space. -/
abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The product of a circle and a two-sphere, as the quotient of punctured space. -/
def Space : Type := Circle × S2

instance : TopologicalSpace Space := inferInstanceAs (TopologicalSpace (Circle × S2))

instance : T2Space Space := inferInstanceAs (T2Space (Circle × S2))

instance : CompactSpace Space := inferInstanceAs (CompactSpace (Circle × S2))

instance : ConnectedSpace Space := by
  have : ConnectedSpace S2 := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact inferInstanceAs (ConnectedSpace (Circle × S2))

/-- A vector of unit length. -/
def north : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The direction of a vector. -/
def direction (y : E3) : S2 :=
  if h : y = 0 then north else
    ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The projection of punctured space. -/
def proj (y : E3) : Space := (Circle.exp (Real.log ‖y‖), direction y)

/-- The circle coordinate. -/
def angle (z : Space) : Circle := Prod.fst (α := Circle) (β := S2) z

/-- The sphere coordinate. -/
def axis (z : Space) : S2 := Prod.snd (α := Circle) (β := S2) z

/-- The direction of a positive multiple of a unit vector. -/
theorem direction_exp_smul (s : ℝ) (n : S2) : direction (Real.exp s • n.1) = n := by
  have hn : ‖n.1‖ = 1 := norm_eq_of_mem_sphere n
  rw [direction, dif_neg (smul_ne_zero (Real.exp_pos s).ne' (ne_zero_of_mem_unit_sphere n))]
  refine Subtype.ext ?_
  simp [norm_smul, hn, smul_smul, (Real.exp_pos s).ne']

/-- The projection in polar coordinates. -/
theorem proj_exp_smul (s : ℝ) (n : S2) : proj (Real.exp s • n.1) = (Circle.exp s, n) := by
  rw [proj, direction_exp_smul, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_exp]

/-- The polar coordinates of a vector. -/
theorem exp_log_smul_direction {y : E3} (hy : y ≠ 0) :
    Real.exp (Real.log ‖y‖) • (direction y).1 = y := by
  rw [Real.exp_log (norm_pos_iff.2 hy), direction, dif_neg hy]
  exact smul_inv_smul₀ (norm_ne_zero_iff.2 hy) y

/-- Punctured space. -/
def punctured : TopologicalSpace.Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- Punctured space in polar coordinates. -/
def polar : punctured ≃ₜ ℝ × S2 where
  toFun y := (Real.log ‖y.1‖, direction y.1)
  invFun p := ⟨Real.exp p.1 • p.2.1, smul_ne_zero (Real.exp_pos _).ne'
    (ne_zero_of_mem_unit_sphere p.2)⟩
  left_inv y := Subtype.ext (exp_log_smul_direction y.2)
  right_inv p := by
    refine Prod.ext ?_ (direction_exp_smul p.1 p.2)
    show Real.log ‖Real.exp p.1 • p.2.1‖ = p.1
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_exp]
  continuous_toFun := by
    refine (continuous_subtype_val.norm.log fun y => norm_ne_zero_iff.2 y.2).prodMk
      (continuous_induced_rng.2 ?_)
    refine ((continuous_subtype_val.norm.inv₀ fun y : punctured => norm_ne_zero_iff.2 y.2).smul
      continuous_subtype_val).congr fun y => ?_
    show ‖y.1‖⁻¹ • y.1 = (direction y.1).1
    rw [direction, dif_neg (show y.1 ≠ 0 from y.2)]
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The projection is a local homeomorphism of punctured space. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph fun y : punctured => proj y.1 := by
  have h : IsLocalHomeomorph fun p : ℝ × S2 => (Circle.exp p.1, p.2) := by
    refine IsLocalHomeomorph.mk _ fun p => ?_
    obtain ⟨e, hp, he⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph p.1
    refine ⟨e.prod (OpenPartialHomeomorph.refl S2), ⟨hp, mem_univ _⟩, fun q _ => ?_⟩
    simp [← he]
  exact h.comp polar.isLocalHomeomorph

/-- The projection is continuous at a vector that is not zero. -/
theorem continuousAt_proj {y : E3} (hy : y ≠ 0) : ContinuousAt proj y :=
  (continuousOn_iff_continuous_domRestrict.2 isLocalHomeomorph_proj.continuous).continuousAt
    (punctured.isOpen.mem_nhds hy)

/-- A point over a point of the quotient. -/
def lift (z : Space) : E3 := Real.exp (Complex.arg (angle z : ℂ)) • (axis z).1

/-- It is not zero. -/
theorem lift_ne_zero (z : Space) : lift z ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere _)

/-- It lies over the point. -/
theorem proj_lift (z : Space) : proj (lift z) = z := by
  rw [lift, proj_exp_smul, Circle.exp_arg]
  rfl

/-- The chart at a point: the local inverse of the projection. -/
def chart (z : Space) : OpenPartialHomeomorph Space E3 :=
  (isLocalHomeomorph_proj.localInverseAt ⟨lift z, lift_ne_zero z⟩).trans
    (punctured.openPartialHomeomorphSubtypeCoe ⟨⟨lift z, lift_ne_zero z⟩⟩)

/-- The domain of a chart contains its point. -/
theorem mem_chart_source (z : Space) : z ∈ (chart z).source := by
  refine ⟨?_, mem_univ _⟩
  have h : proj (lift z) ∈ (isLocalHomeomorph_proj.localInverseAt
      (⟨lift z, lift_ne_zero z⟩ : punctured)).source :=
    isLocalHomeomorph_proj.apply_self_mem_localInverseAt_source
  rw [proj_lift] at h
  exact h

instance : ChartedSpace E3 Space where
  atlas := range chart
  chartAt := chart
  mem_chart_source := mem_chart_source
  chart_mem_atlas z := ⟨z, rfl⟩

/-- A chart takes values off the origin over its argument. -/
theorem chart_apply {x w : Space} (hw : w ∈ (chart x).source) :
    chart x w ≠ 0 ∧ proj (chart x w) = w :=
  ⟨(isLocalHomeomorph_proj.localInverseAt ⟨lift x, lift_ne_zero x⟩ w).2,
    isLocalHomeomorph_proj.apply_localInverseAt_of_mem hw.1⟩

/-- The chart at a point takes the chosen value there. -/
theorem chart_self (z : Space) : chart z z = lift z := by
  have h := isLocalHomeomorph_proj.localInverseAt_apply_self
    (x := (⟨lift z, lift_ne_zero z⟩ : punctured))
  simp only [proj_lift] at h
  exact congrArg Subtype.val h

/-- Vectors over one point differ by a scaling with a power of `exp (2π)`. -/
theorem exists_int_of_proj_eq {a b : E3} (h : proj a = proj b) :
    ∃ k : ℤ, Real.log ‖b‖ = Real.log ‖a‖ + k * (2 * Real.pi) ∧ direction b = direction a := by
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1.symm
  exact ⟨k, hk, h2.symm⟩

/-- Near a point, two continuous lifts of one map differ by a constant factor. -/
theorem eventuallyEq_smul {X : Type*} [TopologicalSpace X] {f g : X → E3} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hfa : f a ≠ 0) (hga : g a ≠ 0)
    (he : ∀ᶠ b in 𝓝 a, proj (f b) = proj (g b)) :
    f =ᶠ[𝓝 a] fun b => (‖f a‖ / ‖g a‖) • g b := by
  obtain ⟨k₀, hk₀, -⟩ := exists_int_of_proj_eq he.self_of_nhds.symm
  have hc : ContinuousAt (fun b => Real.log ‖f b‖ - Real.log ‖g b‖) a :=
    (hf.norm.log (norm_ne_zero_iff.2 hfa)).sub (hg.norm.log (norm_ne_zero_iff.2 hga))
  filter_upwards [he, hg.eventually_ne hga, hf.eventually_ne hfa,
    hc.eventually (ball_mem_nhds _ Real.two_pi_pos)] with b hb hgb hfb hlt
  obtain ⟨k, hk, hdb⟩ := exists_int_of_proj_eq hb.symm
  have hkk : k = k₀ := by
    rw [Real.dist_eq, hk, hk₀] at hlt
    have h1 : |((k - k₀ : ℤ) : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [one_mul]
      refine lt_of_eq_of_lt ?_ hlt
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
      push_cast
      ring_nf
    have h2 : |k - k₀| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    have h3 := abs_nonneg (k - k₀)
    exact sub_eq_zero.1 (abs_eq_zero.1 (by omega))
  subst hkk
  rw [← exp_log_smul_direction hfb, hdb, ← Real.exp_log (norm_pos_iff.2 hfa),
    ← Real.exp_log (norm_pos_iff.2 hga), ← Real.exp_sub, hk₀,
    show Real.log ‖g a‖ + k * (2 * Real.pi) - Real.log ‖g a‖ = k * (2 * Real.pi) by ring, hk,
    add_comm, Real.exp_add, ← smul_smul, exp_log_smul_direction hgb]

/-- A change of charts is a scaling near each point. -/
theorem eventuallyEq_change {x x' w : Space} (hx : w ∈ (chart x).source)
    (hx' : w ∈ (chart x').source) :
    (fun b => chart x' ((chart x).symm b)) =ᶠ[𝓝 (chart x w)]
      fun b => (‖chart x' w‖ / ‖chart x w‖) • b := by
  have ht : chart x w ∈ (chart x).target := (chart x).map_source hx
  have hs := (chart x).continuousAt_symm ht
  have h := eventuallyEq_smul (f := fun b => chart x' ((chart x).symm b)) (g := fun b => b)
    (((chart x').continuousAt (by rwa [(chart x).left_inv hx])).comp hs) continuousAt_id
    (by rw [(chart x).left_inv hx]; exact (chart_apply hx').1) (chart_apply hx).1
    (by
      filter_upwards [(chart x).open_target.mem_nhds ht, hs.preimage_mem_nhds
        ((chart x').open_source.mem_nhds (by rwa [(chart x).left_inv hx]))] with b hb hb'
      rw [(chart_apply hb').2]
      conv_rhs => rw [← (chart x).right_inv hb, (chart_apply ((chart x).map_target hb)).2])
  rwa [(chart x).left_inv hx] at h

instance : IsManifold (𝓡 3) ∞ Space := by
  refine isManifold_of_contDiffOn (𝓡 3) ∞ Space ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, CompTriple.comp_eq]
  intro b hb
  obtain ⟨hb, hb'⟩ := hb
  have h := eventuallyEq_change ((chart x).map_target hb) hb'
  rw [(chart x).right_inv hb] at h
  exact (ContDiffAt.congr_of_eventuallyEq (contDiff_const_smul _).contDiffAt h).contDiffWithinAt

/-- The coordinate change of tangent vectors is a scaling. -/
theorem tangentCoordChange_eq {x x' w : Space} (hx : w ∈ (chart x).source)
    (hx' : w ∈ (chart x').source) (v : E3) :
    tangentCoordChange (𝓡 3) x x' w v = (‖chart x' w‖ / ‖chart x w‖) • v := by
  rw [tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have h : HasFDerivAt (fun b => chart x' ((chart x).symm b))
      ((‖chart x' w‖ / ‖chart x w‖) • ContinuousLinearMap.id ℝ E3) (chart x w) :=
    ((hasFDerivAt_id (chart x w)).const_smul (‖chart x' w‖ / ‖chart x w‖)).congr_of_eventuallyEq
      (eventuallyEq_change hx hx')
  exact DFunLike.congr_fun h.fderiv v

/-- Near a point the chart of the image inverts the projection up to a scaling. -/
theorem eventuallyEq_chart_proj {y : E3} (hy : y ≠ 0) :
    (fun b => chart (proj y) (proj b)) =ᶠ[𝓝 y] fun b => (‖lift (proj y)‖ / ‖y‖) • b := by
  have hs := mem_chart_source (proj y)
  have h := eventuallyEq_smul (f := fun b => chart (proj y) (proj b)) (g := fun b => b)
    (((chart (proj y)).continuousAt hs).comp (continuousAt_proj hy)) continuousAt_id
    (chart_apply hs).1 hy
    (Filter.Eventually.mono ((continuousAt_proj hy).preimage_mem_nhds
      ((chart (proj y)).open_source.mem_nhds hs)) fun b hb => (chart_apply hb).2)
  rwa [chart_self] at h

/-- The differential of the projection is a scaling. -/
theorem hasMFDerivAt_proj {y : E3} (hy : y ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, E3) (𝓡 3) proj y
      ((‖lift (proj y)‖ / ‖y‖) • ContinuousLinearMap.id ℝ E3) := by
  refine ⟨continuousAt_proj hy, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe, range_id, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    Function.id_comp, Function.comp_id, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.refl_symm, id]
  exact (((hasFDerivAt_id y).const_smul (‖lift (proj y)‖ / ‖y‖)).congr_of_eventuallyEq
    (eventuallyEq_chart_proj hy)).hasFDerivWithinAt

/-- The projection is smooth off the origin. -/
theorem contMDiffAt_proj {y : E3} (hy : y ≠ 0) : ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ proj y := by
  refine contMDiffAt_iff.2 ⟨continuousAt_proj hy, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, range_id,
    chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    OpenPartialHomeomorph.refl_symm, id]
  exact (((contDiff_const_smul (‖lift (proj y)‖ / ‖y‖)).contDiffAt).congr_of_eventuallyEq
    (eventuallyEq_chart_proj hy)).contDiffWithinAt

/-! ### The trivialisation of the tangent bundle -/

/-- A tangent vector over the length of its point. -/
def coord {z : Space} (v : TangentSpace (𝓡 3) z) : E3 := ‖lift z‖⁻¹ • (show E3 from v)

/-- The tangent vector with a given coordinate. -/
def vector (z : Space) (a : E3) : TangentSpace (𝓡 3) z := ‖lift z‖ • (show E3 from a)

/-- The coordinate of the vector. -/
theorem coord_vector (z : Space) (a : E3) : coord (vector z a) = a :=
  inv_smul_smul₀ (norm_ne_zero_iff.2 (lift_ne_zero z)) a

/-- The vector of the coordinate. -/
theorem vector_coord {z : Space} (v : TangentSpace (𝓡 3) z) : vector z (coord v) = v :=
  smul_inv_smul₀ (norm_ne_zero_iff.2 (lift_ne_zero z)) (show E3 from v)

/-- The coordinate depends continuously on the vector. -/
theorem continuous_coord :
    Continuous fun v : TangentBundle (𝓡 3) Space => coord v.2 := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have h := ((FiberBundle.continuousAt_totalSpace (F := E3)
    (fun w : TangentBundle (𝓡 3) Space => w) (x₀ := v)).1 continuousAt_id).2
  have hp := (FiberBundle.continuous_proj E3 (TangentSpace (𝓡 3) (M := Space))).continuousAt
    (x := v)
  have hs := mem_chart_source v.proj
  refine ((((chart v.proj).continuousAt hs).norm.inv₀
    (norm_ne_zero_iff.2 (chart_apply hs).1)).comp hp |>.smul h).congr ?_
  filter_upwards [hp.preimage_mem_nhds ((chart v.proj).open_source.mem_nhds hs)] with w hw
  show ‖chart v.proj w.proj‖⁻¹ • tangentCoordChange (𝓡 3) w.proj v.proj w.proj w.2 = _
  erw [tangentCoordChange_eq (mem_chart_source _) hw]
  rw [chart_self, coord]
  erw [smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.2 (chart_apply hw).1]

/-- The vector depends continuously on the point and the coordinate. -/
theorem continuous_vector :
    Continuous fun p : Space × E3 => (⟨p.1, vector p.1 p.2⟩ : TangentBundle (𝓡 3) Space) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  have hs := mem_chart_source p.1
  refine ⟨continuousAt_fst, ((((chart p.1).continuousAt hs).comp continuousAt_fst).norm.smul
    continuousAt_snd).congr ?_⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds ((chart p.1).open_source.mem_nhds hs)]
    with q hq
  show ‖chart p.1 q.1‖ • q.2 = tangentCoordChange (𝓡 3) q.1 p.1 q.1 (vector q.1 q.2)
  erw [tangentCoordChange_eq (mem_chart_source _) hq]
  rw [chart_self, vector, smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.2 (lift_ne_zero q.1)]

/-- The coordinate of the image of a vector of punctured space. -/
theorem coord_mfderiv_proj {y : E3} (hy : y ≠ 0) (v : E3) :
    coord (mfderiv 𝓘(ℝ, E3) (𝓡 3) proj y v) = ‖y‖⁻¹ • v := by
  rw [(hasMFDerivAt_proj hy).mfderiv]
  show ‖lift (proj y)‖⁻¹ • ((‖lift (proj y)‖ / ‖y‖) • v) = ‖y‖⁻¹ • v
  rw [smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.2 (lift_ne_zero (proj y))]

end ScalingQuotient
