/-
Tests for compatible structures, holomorphic curves and currents.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.EmbeddedContact.BranchedCylinder
import Canon.Lemmas.EmbeddedContact.CurveEnds
import Canon.Lemmas.EmbeddedContact.CurveImage
import Canon.Lemmas.EmbeddedContact.DiscMap
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.StandardTube
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Canon.Lemmas.Manifold.DoubledPoint

/-!
# Tests for holomorphic currents

* On the solid tube the standard structure is compatible with `dz + (x dy - y dx) / 2`; zero, the
  negative of the standard structure, one that is not zero on the Reeb vector and one with a jump
  are not. On every manifold a compatible structure is a smooth section of the bundle of
  endomorphisms.
* The cylinder over the axis is a curve from the axis to itself; read with the height reversed it
  is not holomorphic, and covered twice, with or without a branch point, or with one more puncture
  it is holomorphic but no curve.
* The disc `x + i y ↦ (|x + i y|² / 4, (x, y, 0))` is holomorphic, and is not holomorphic for the
  negative of the standard structure, so the turn of the differential is tested off the Reeb
  vector. It is no curve, as its domain is not closed.
* The cylinder with a jump at one point, beside a sphere that is mapped to a point, on the sphere
  with infinity doubled, or on the sphere with the conjugate coordinate as one more chart is no
  curve.
* With one puncture the ends tell plus infinity from minus infinity; the sign, orbit and
  multiplicity of an end are determined. A puncture where the height or the point converges along
  every ray and not uniformly is no end, and neither is a half-line over one point of the orbit.
* In the symplectisation of a closed contact manifold a curve is determined by its image, up to a
  holomorphic change of parameter, and a current determines the orbit sets that it joins.
* The cylinder with multiplicity `d` is a current between the axis taken `d` times, fixed by
  translations; the empty current joins only the empty orbit sets.
-/

namespace EmbeddedContact.CurrentSanity

open scoped Manifold ContDiff Topology
open Set Filter Bundle Manifold3 EmbeddedContact.StandardTube

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

open Classical in
/-- The cylinder over the axis, covered `k` times. -/
noncomputable def cylinder (k : ℕ) : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  map := cylinderMap k

open Classical in
/-- The punctured sphere is the plane less the origin. -/
theorem mem_interior_cylinder_iff {k : ℕ} {x : OnePoint ℂ} :
    x ∈ (cylinder k).interior ↔ ∃ w : ℂ, w ≠ 0 ∧ (w : OnePoint ℂ) = x := by
  show x ∈ ((({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ)) :
    Set (OnePoint ℂ))ᶜ) ↔ _
  induction x using OnePoint.rec with
  | infty => simp
  | coe w => simp

/-- A point of the cylinder lies over the axis. -/
theorem map_coe (k : ℕ) (w : ℂ) : (cylinder k).map (w : OnePoint ℂ) =
    (k / (2 * Real.pi) * Real.log ‖w‖, SaddleTube.axis (k / (2 * Real.pi) * w.arg)) := rfl

/-- The differential of the height of the cylinder. -/
theorem heightDeriv_cylinder (k : ℕ) {w : ℂ} (h₀ : w ≠ 0) :
    (cylinder k).heightDeriv (w : OnePoint ℂ) = heightLinear k w :=
  (hasMFDerivAt_cylinderMap_fst k h₀).mfderiv

/-- The differential of the point of the cylinder. -/
theorem projDeriv_cylinder (k : ℕ) {w : ℂ} (h₀ : w ≠ 0) :
    (cylinder k).projDeriv (w : OnePoint ℂ) = projLinear k w :=
  (hasMFDerivAt_cylinderMap_snd k h₀).mfderiv

/-- The cylinder is holomorphic at every point other than the punctures. -/
theorem isHolomorphicAt_cylinder (k : ℕ) {w : ℂ} (h₀ : w ≠ 0) :
    (cylinder k).IsHolomorphicAt (SaddleTube.saddleForm 0) structureMap (w : OnePoint ℂ) := by
  intro h
  rw [heightDeriv_cylinder k h₀, projDeriv_cylinder k h₀]
  exact ⟨heightLinear_mul_I k w h, extDeriv_projLinear_mul_I k w h⟩

/-- The cylinder has a positive end at infinity. -/
theorem isEnd_infty {k : ℕ} (hk : 0 < k) :
    (cylinder k).IsEnd (SaddleTube.saddleForm 0) OnePoint.infty 1 (range SaddleTube.axis) k := by
  have e : ∀ r t : ℝ, 0 < r → (cylinder k).map ((cylinder k).endPoint OnePoint.infty 1 (r, t)) =
      (-(k / (2 * Real.pi) * Real.log r), SaddleTube.axis (k * t)) := fun r t hr => by
    have he : (cylinder k).endPoint OnePoint.infty 1 (r, t) = (polar r⁻¹ t : OnePoint ℂ) := by
      refine Eq.trans ?_ (chartInfty_symm_polar hr t)
      show Canon.Models.RiemannSphereOnePoint.chartInfty.symm _ = _
      congr 3
      simp
    rw [he]
    refine (map_polar k (inv_pos.2 hr) t).trans ?_
    rw [Real.log_inv, mul_neg]
  refine ⟨hk, SaddleTube.axis, 1, 0, isReebOrbit_axis, rfl, ?_, fun W hW => ?_⟩
  · refine (tendsto_height hk).congr' ?_
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, e q.1 q.2 hq]
    simp
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) t
    refine subset_of_mem_nhdsSet hW ?_
    rw [e r t hr]
    simp

/-- The cylinder has a negative end at the origin. -/
theorem isEnd_zero {k : ℕ} (hk : 0 < k) :
    (cylinder k).IsEnd (SaddleTube.saddleForm 0) ((0 : ℂ) : OnePoint ℂ) (-1)
      (range SaddleTube.axis) k := by
  have e : ∀ r t : ℝ, 0 < r →
      (cylinder k).map ((cylinder k).endPoint ((0 : ℂ) : OnePoint ℂ) (-1) (r, t)) =
        (k / (2 * Real.pi) * Real.log r, SaddleTube.axis (k * t)) := fun r t hr => by
    have he : (cylinder k).endPoint ((0 : ℂ) : OnePoint ℂ) (-1) (r, t) =
        (polar r t : OnePoint ℂ) := by
      refine Eq.trans ?_ (chartZero_symm_polar r t)
      show Canon.Models.RiemannSphereOnePoint.chartZero.symm _ = _
      congr 3
      simp
    rw [he]
    exact map_polar k hr t
  refine ⟨hk, SaddleTube.axis, 1, 0, isReebOrbit_axis, rfl, ?_, fun W hW => ?_⟩
  · refine (tendsto_height hk).congr' ?_
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, e q.1 q.2 hq]
    simp
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) t
    refine subset_of_mem_nhdsSet hW ?_
    rw [e r t hr]
    simp

/-- Example: the standard structure is compatible. -/
theorem isCompatibleStructure_standard :
    IsCompatibleStructure (SaddleTube.saddleForm 0) structureMap :=
  ⟨contDiffOn_structureMap, structureMap_eq_zero, saddleForm_structureMap, fun q v hv =>
    ⟨structureMap_structureMap q v hv, extDeriv_structureMap_pos q v hv⟩⟩

/-- The vector `∂/∂x` at the origin is in the contact plane. -/
theorem saddleForm_basisVec_zero :
    SaddleTube.saddleForm 0 (SaddleTube.axis 0) (fun _ => basisVec 0) = 0 := by
  refine (SaddleTube.saddleForm_apply 0 _ _).trans ?_
  simp [SaddleTube.axis, basisVec]

/-- Non-example: the zero field is no compatible structure. -/
theorem not_isCompatibleStructure_zero :
    ¬ IsCompatibleStructure (SaddleTube.saddleForm 0) fun _ => 0 := fun h => by
  have h1 : (0 : RadialForm.Space3) = -basisVec 0 :=
    (h.2.2.2 (SaddleTube.axis 0) (basisVec 0) saddleForm_basisVec_zero).1
  have h2 := congrArg (fun u : RadialForm.Space3 => u 0) h1
  simp [basisVec] at h2

/-- Non-example: the negative of the standard structure is not positive. -/
theorem not_isCompatibleStructure_neg :
    ¬ IsCompatibleStructure (SaddleTube.saddleForm 0) fun q => -structureMap q := fun h => by
  have hne : (basisVec 0 : RadialForm.Space3) ≠ 0 := by simp [basisVec]
  have h1 := (h.2.2.2 (SaddleTube.axis 0) (basisVec 0) saddleForm_basisVec_zero).2 hne
  have e : ((-structureMap (SaddleTube.axis 0)) (basisVec 0) : RadialForm.Space3) =
      !₂[0, -1, 0] := by
    refine (congrArg Neg.neg (structureMap_apply _ (basisVec 0))).trans ?_
    show -(!₂[_, _, _] : RadialForm.Space3) = _
    ext i
    fin_cases i <;> simp [basisVec, SaddleTube.axis]
  have h2 := SaddleTube.extDeriv_saddleForm 0 (SaddleTube.axis 0) (basisVec 0) !₂[0, -1, 0]
  erw [e, h2] at h1
  simp [basisVec] at h1
  linarith

/-- Non-example: the standard structure shifted by the form times a vector of the contact plane
agrees with it on the contact planes and does not vanish on the Reeb vector. -/
theorem not_isCompatibleStructure_shifted :
    ¬ IsCompatibleStructure (SaddleTube.saddleForm 0) shiftedStructure := fun h =>
  shiftedStructure_reeb_ne_zero (h.2.1 _ (basisVec 2)
    ⟨(SaddleTube.saddleForm_apply 0 _ _).trans (by simp [SaddleTube.axis, basisVec]), fun w =>
      (SaddleTube.extDeriv_saddleForm 0 _ _ _).trans (by simp [SaddleTube.axis, basisVec])⟩)

open Classical in
/-- The standard structure, at one point of the axis replaced by the turn of the contact plane that
stretches `∂/∂x` by `1 / 2` and `∂/∂y` by `2`. -/
noncomputable def jumpStructure (q : SolidTube) :
    TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q :=
  if q = SaddleTube.axis 0 then
    (show RadialForm.Space3 →L[ℝ] RadialForm.Space3 from
      ((-2 : ℝ) • (EuclideanSpace.proj (1 : Fin 3) : RadialForm.Space3 →L[ℝ] ℝ)).smulRight
        (basisVec 0) +
      ((1 / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) : RadialForm.Space3 →L[ℝ] ℝ)).smulRight
        (basisVec 1)) else structureMap q

/-- Non-example: a structure with a jump is not compatible. -/
theorem not_isCompatibleStructure_jump :
    ¬ IsCompatibleStructure (SaddleTube.saddleForm 0) jumpStructure := fun h => by
  let c (L : RadialForm.Space3 →L[ℝ] RadialForm.Space3) : ℝ := L (basisVec 0) 1
  have c₀ : c (jumpStructure (SaddleTube.axis 0)) = 1 / 2 := by
    refine (congrArg c (if_pos rfl : jumpStructure (SaddleTube.axis 0) = _)).trans ?_
    simp [c, basisVec]
  have c₁ : ∀ q, q ≠ SaddleTube.axis 0 → c (jumpStructure q) = 1 := fun q hq => by
    refine (congrArg c (if_neg hq : jumpStructure q = structureMap q)).trans ?_
    refine (congrArg (fun v : RadialForm.Space3 => v 1)
      (structureMap_apply q (basisVec 0))).trans ?_
    simp [basisVec]
  set x₀ : SolidTube := SaddleTube.axis 0 with hx₀
  set z₀ : RadialForm.Space3 := extChartAt (𝓡 3) x₀ x₀
  have hT : (extChartAt (𝓡 3) x₀).target ∈ 𝓝 z₀ := extChartAt_target_mem_nhds x₀
  have hp₀ : SolidTube.proj z₀ = x₀ :=
    (SolidTube.extChartAt_symm_apply x₀ z₀).symm.trans (extChartAt_to_inv x₀)
  have hpath : Tendsto (fun t : ℝ => z₀ + t • basisVec 0) (𝓝[≠] 0) (𝓝 z₀) := by
    have : Continuous fun t : ℝ => z₀ + t • basisVec 0 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have key : ∀ z ∈ (extChartAt (𝓡 3) x₀).target, ∀ w : SolidTube,
      w = (extChartAt (𝓡 3) x₀).symm z →
      c ((tangentCoordChange (𝓡 3) w x₀ w).comp
        ((show RadialForm.Space3 →L[ℝ] RadialForm.Space3 from jumpStructure w).comp
          (tangentCoordChange (𝓡 3) x₀ w w))) = c (jumpStructure w) := by
    rintro z hz w rfl
    have hq := (extChartAt (𝓡 3) x₀).map_target hz
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) hq,
      SolidTube.tangentCoordChange_eq_id hq (mem_extChartAt_source _)]
    rfl
  have hev : Continuous c := by fun_prop
  have hc := (hev.tendsto _).comp (((h.1 x₀).continuousOn.continuousAt hT).tendsto.comp hpath)
  have h1 := tendsto_nhds_unique_of_eventuallyEq hc (tendsto_const_nhds (x := (1 : ℝ))) <| by
    filter_upwards [hpath.eventually hT, self_mem_nhdsWithin] with t ht ht0
    refine (key _ ht _ rfl).trans (c₁ _ fun he => ht0 ?_)
    rw [SolidTube.extChartAt_symm_apply, ← hp₀] at he
    simpa [SolidTube.proj, basisVec] using congrArg (fun q : SolidTube => q.1.1) he
  have h2 := (key z₀ (mem_extChartAt_target x₀) _ rfl).symm.trans h1
  rw [SolidTube.extChartAt_symm_apply, hp₀, c₀] at h2
  norm_num at h2

/-- A compatible structure is a smooth section of the bundle of endomorphisms of the tangent
spaces. -/
theorem contMDiff_of_isCompatibleStructure {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (h : IsCompatibleStructure α J) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) ∞
      fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (E := fun x : M => TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) x (J x) := by
  intro x₀
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  refine (((h.1 x₀).contDiffAt (extChartAt_target_mem_nhds x₀)).contMDiffAt.comp x₀
    contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
  have hx' : x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
    rwa [extChartAt_source] at hx
  let F (y : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (tangentCoordChange (𝓡 3) y x₀ y).comp
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J y).comp
        (tangentCoordChange (𝓡 3) x₀ y y))
  exact (inTangentCoordinates_eq (I := 𝓡 3) (I' := 𝓡 3) id id (fun x => J x) hx' hx').trans
    (congrArg F ((extChartAt (𝓡 3) x₀).left_inv hx)).symm

/-- The disc over the plane, with no puncture. -/
noncomputable def disc : Parametrisation SolidTube where
  Domain := ℂ
  punctures := ∅
  map := discMap

/-- The differential of the height of the disc. -/
theorem heightDeriv_disc (w : ℂ) : disc.heightDeriv w = discHeight w :=
  (hasMFDerivAt_discMap_fst w).mfderiv

/-- The differential of the point of the disc. -/
theorem projDeriv_disc (w : ℂ) : disc.projDeriv w = discPoint :=
  (hasMFDerivAt_discMap_snd w).mfderiv

/-- Example: the disc is holomorphic everywhere. -/
theorem isHolomorphicAt_disc (w : ℂ) :
    disc.IsHolomorphicAt (SaddleTube.saddleForm 0) structureMap w := fun h => by
  rw [heightDeriv_disc, projDeriv_disc]
  exact ⟨discHeight_mul_I w h, extDeriv_discPoint_mul_I w h⟩

/-- Non-example: the disc is not holomorphic for the negative of the standard structure. -/
theorem not_isHolomorphicAt_disc_neg :
    ¬ disc.IsHolomorphicAt (SaddleTube.saddleForm 0) (fun q => -structureMap q) (0 : ℂ) :=
  fun h => by
  have h2 := (h 1).2 (basisVec 0)
  rw [projDeriv_disc] at h2
  refine extDeriv_discPoint_add (Eq.trans ?_ h2)
  exact congrArg (fun u : RadialForm.Space3 => Manifold.extDeriv (𝓡 3)
    (SaddleTube.saddleForm 0) (discMap 0).2 ![u, basisVec 0]) (sub_neg_eq_add _ _).symm

/-- Non-example: a disc without punctures is no curve, as its domain is not compact. -/
theorem not_isCurve_disc : ¬ disc.IsCurve (SaddleTube.saddleForm 0) structureMap := fun h =>
  noncompact_univ ℂ (h.1.isCompact_univ)

/-- The angle of an end is read backwards at the other sign. -/
theorem endPoint_flip {M : Type*} (u : Parametrisation M) (p : u.Domain) (σ : ℤˣ) (q : ℝ × ℝ) :
    u.endPoint p σ q = u.endPoint p (-σ) (q.1, -q.2) := by
  simp [Parametrisation.endPoint]

/-- A puncture is not both a positive and a negative end. -/
theorem not_isEnd_both {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {u : Parametrisation M} {p : u.Domain}
    {C C' : Set M} {m m' : ℕ} : ¬ (u.IsEnd α p 1 C m ∧ u.IsEnd α p (-1) C' m') := by
  rintro ⟨⟨-, -, -, -, -, -, ht, -⟩, -, -, -, -, -, -, ht', -⟩
  have hmap : Tendsto (fun q : ℝ × ℝ => (q.1, -q.2)) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝[>] (0 : ℝ) ×ˢ ⊤) :=
    tendsto_fst.prodMk tendsto_top
  obtain ⟨q, hq, hq'⟩ := ((ht.eventually_gt_atTop 0).and
    ((ht'.comp hmap).eventually_gt_atTop 0)).exists
  simp only [Function.comp_apply, ← endPoint_flip u p 1 q, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hq hq'
  linarith

open Classical in
/-- The cylinder over the axis, changed by `f` over the line `Im w = 1`. -/
noncomputable def creased (f : ℝ × SolidTube → ℝ × SolidTube) : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  map x := if x ∈ ((↑) : ℂ → OnePoint ℂ) '' {w | w.im = 1} then f (cylinderMap 1 x)
    else cylinderMap 1 x

/-- Every small circle round infinity meets the line `Im w = 1`. -/
theorem exists_map_endPoint_creased (f : ℝ × SolidTube → ℝ × SolidTube) (σ : ℤˣ) {r : ℝ}
    (h₀ : 0 < r) (h₁ : r < 1) :
    ∃ t a, (creased f).map ((creased f).endPoint OnePoint.infty σ (r, t)) = f a := by
  have key : ∀ t, (2 * Real.pi * t : ℝ) = Real.arcsin r →
      ∃ a, (creased f).map ((creased f).endPoint OnePoint.infty 1 (r, t)) = f a := fun t ht => by
    have he : (creased f).endPoint OnePoint.infty 1 (r, t) = (polar r⁻¹ t : OnePoint ℂ) := by
      refine Eq.trans ?_ (chartInfty_symm_polar h₀ t)
      show Canon.Models.RiemannSphereOnePoint.chartInfty.symm _ = _
      congr 3
      simp
    refine ⟨_, (congrArg _ he).trans (if_pos ⟨_, ?_, rfl⟩)⟩
    show (polar r⁻¹ t).im = 1
    rw [polar, ht, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Real.sin_arcsin (by linarith) h₁.le, inv_mul_cancel₀ h₀.ne']
  rcases Int.units_eq_one_or σ with rfl | rfl
  · obtain ⟨a, ha⟩ := key (Real.arcsin r / (2 * Real.pi)) (by field_simp)
    exact ⟨_, a, ha⟩
  · obtain ⟨a, ha⟩ := key (Real.arcsin r / (2 * Real.pi)) (by field_simp)
    refine ⟨-(Real.arcsin r / (2 * Real.pi)), a, (congrArg _ ?_).trans ha⟩
    exact (endPoint_flip _ _ _ _).trans (by simp)

/-- Non-example: where the height tends to infinity along every ray and not uniformly there is no
end. -/
theorem not_isEnd_flattened {σ : ℤˣ} {C : Set SolidTube} {m : ℕ} :
    ¬ (creased fun q => (0, q.2)).IsEnd (SaddleTube.saddleForm 0) OnePoint.infty σ C m := by
  rintro ⟨-, γ, T, c, -, -, ht, -⟩
  rw [← principal_univ] at ht
  obtain ⟨r, hr, h₀, h₁⟩ := ((eventually_prod_principal_iff.1 (ht.eventually_gt_atTop 0)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨t, a, ha⟩ := exists_map_endPoint_creased _ σ h₀ h₁
  have := hr t (mem_univ _)
  rw [ha, mul_zero] at this
  exact lt_irrefl _ this

/-- Non-example: where the point tends to the orbit along every ray and not uniformly there is no
end. -/
theorem not_isEnd_displaced {σ : ℤˣ} {m : ℕ} :
    ¬ (creased fun q => (q.1, ((1, 0), 0))).IsEnd (SaddleTube.saddleForm 0) OnePoint.infty σ
      (range SaddleTube.axis) m := by
  rintro ⟨-, γ, T, c, -, hγ, -, hW⟩
  have hU : {q : SolidTube × SolidTube | |q.1.1.1 - q.2.1.1| < 1} ∈ 𝓝ˢ (diagonal SolidTube) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2 fun q hq => by
      simp [mem_diagonal_iff.1 hq]
  obtain ⟨r, hr, h₀, h₁⟩ := ((hW _ hU).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨t, a, ha⟩ := exists_map_endPoint_creased _ σ h₀ h₁
  have := hr t
  rw [ha] at this
  obtain ⟨s, hs⟩ := hγ ▸ mem_range_self (c + m * T * t)
  rw [← hs] at this
  simp [SaddleTube.axis] at this

/-- The plane with the height of the cylinder over one point of the axis. -/
noncomputable def needle : Parametrisation SolidTube where
  Domain := (cylinder 1).Domain
  punctures := {OnePoint.infty}
  map x := (((cylinder 1).map x).1, SaddleTube.axis 0)

/-- Non-example: a half-line over one point of an orbit is no end at a cover of the orbit. -/
theorem not_isEnd_needle {σ : ℤˣ} {C : Set SolidTube} {m : ℕ} :
    ¬ needle.IsEnd (SaddleTube.saddleForm 0) OnePoint.infty σ C m := by
  rintro ⟨hm, γ, T, c, ⟨hT, -, -, hinj⟩, -, -, hW⟩
  have h : ∀ t, SaddleTube.axis 0 = γ (c + m * T * t) := fun t => by
    by_contra hne
    obtain ⟨r, hr⟩ := (hW {(SaddleTube.axis 0, γ (c + m * T * t))}ᶜ
      (isOpen_compl_singleton.mem_nhdsSet.2 fun q hq h => hne <| by
        rw [mem_singleton_iff.1 h] at hq
        exact hq)).exists
    exact hr t rfl
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h' : ∀ s, γ s = SaddleTube.axis 0 := fun s => by
    rw [h ((s - c) / (m * T))]
    congr 1
    field_simp
    ring
  have := hinj ⟨le_rfl, hT⟩ ⟨(half_pos hT).le, half_lt_self hT⟩ ((h' _).trans (h' _).symm)
  linarith

/-- Example: the cylinder over the axis is a holomorphic curve. -/
theorem isCurve_cylinder : (cylinder 1).IsCurve (SaddleTube.saddleForm 0) structureMap := by
  refine ⟨inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    inferInstanceAs (ConnectedSpace (OnePoint ℂ)),
    Canon.Models.RiemannSphereOnePoint.sphere_isManifold, (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := mem_interior_cylinder_iff.1 hx
      exact (contMDiffAt_cylinderMap 1 hw).contMDiffWithinAt),
    fun x hx => ?_, fun x hx => ?_, ((1 : ℂ) : OnePoint ℂ),
    mem_interior_cylinder_iff.2 ⟨1, one_ne_zero, rfl⟩, fun x hx he => ?_, fun h h1 h2 => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_interior_cylinder_iff.1 hx
    exact isHolomorphicAt_cylinder 1 hw
  · have hx' : x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by
      by_contra hne
      push Not at hne
      exact (show x ∈ (cylinder 1).interior by
        induction x using OnePoint.rec with
        | infty => exact absurd rfl hne.2
        | coe w => exact mem_interior_cylinder_iff.2 ⟨w, by rintro rfl; exact hne.1 rfl, rfl⟩) hx
    rcases hx' with rfl | rfl
    exacts [⟨-1, _, 1, isEnd_zero one_pos⟩, ⟨1, _, 1, isEnd_infty one_pos⟩]
  · obtain ⟨w, hw, rfl⟩ := mem_interior_cylinder_iff.1 hx
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (eq_one_of_cylinderMap_eq hw he)
  · rw [heightDeriv_cylinder 1 one_ne_zero, heightLinear_apply] at h1
    rw [projDeriv_cylinder 1 one_ne_zero, projLinear_apply] at h2
    simp [basisVec, Real.pi_ne_zero] at h1 h2
    exact Complex.ext h1 h2

/-- Non-example: the cylinder covered twice is not somewhere injective. -/
theorem not_isCurve_cylinder_two :
    ¬ (cylinder 2).IsCurve (SaddleTube.saddleForm 0) structureMap := by
  rintro ⟨-, -, -, -, -, -, -, x, hx, hinj, -⟩
  obtain ⟨w, hw, rfl⟩ := mem_interior_cylinder_iff.1 hx
  have he : (cylinder 2).map ((-w : ℂ) : OnePoint ℂ) = (cylinder 2).map (w : OnePoint ℂ) := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp [map_coe]
    · obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (show ((-w).arg : Real.Angle) = ((w.arg + Real.pi : ℝ) : Real.Angle) by
          rw [Complex.arg_neg_coe_angle hw, Real.Angle.coe_add])
      show ((((2 : ℕ) : ℝ) / (2 * Real.pi) * (-w).arg : ℝ) : UnitAddCircle) =
        ((((2 : ℕ) : ℝ) / (2 * Real.pi) * w.arg : ℝ) : UnitAddCircle)
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨2 * n + 1, ?_⟩
      simp
      field_simp
      linear_combination (-1 : ℝ) * hn
  have := hinj _ (mem_interior_cylinder_iff.2 ⟨-w, neg_ne_zero.2 hw, rfl⟩) he
  exact hw (CharZero.neg_eq_self_iff.1 (OnePoint.coe_injective this))

open Classical in
/-- The cylinder over the axis, covered twice by `w ↦ 1 + w²`, which is branched at `0`. -/
noncomputable def branched : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {(Complex.I : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ), OnePoint.infty}
  map := branchedMap

/-- Non-example: a double cover of the cylinder is no curve, although its branch point is the only
point with its image. -/
theorem not_isCurve_branched : ¬ branched.IsCurve (SaddleTube.saddleForm 0) structureMap := by
  classical
  rintro ⟨-, -, -, -, -, -, -, x, hx, hinj, hd⟩
  have mem : ∀ y : OnePoint ℂ, y ∈ branched.interior ↔
      y ≠ (Complex.I : OnePoint ℂ) ∧ y ≠ ((-Complex.I : ℂ) : OnePoint ℂ) ∧ y ≠ OnePoint.infty :=
    fun y => by
      show y ∈ ((({_, _, _} : Finset (OnePoint ℂ)) : Set (OnePoint ℂ))ᶜ) ↔ _
      simp
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ((mem x).1 hx).2.2
  have hw := hinj ((-w : ℂ) : OnePoint ℂ) ((mem _).2 ?_) (branchedMap_neg w)
  · obtain rfl : w = 0 := CharZero.neg_eq_self_iff.1 (OnePoint.coe_injective hw)
    have h0 : (1 + (0 : ℂ) ^ 2) ≠ 0 := by simp
    have hs : squareLinear 0 1 = 0 := by simp [squareLinear_apply]
    exact one_ne_zero (hd 1
      ((congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (hasMFDerivAt_branchedMap_fst h0).mfderiv).trans
        ((congrArg (heightLinear 1 _) hs).trans (map_zero _)))
      ((congrArg (fun L : ℂ →L[ℝ] RadialForm.Space3 => L 1)
        (hasMFDerivAt_branchedMap_snd h0).mfderiv).trans
        ((congrArg (projLinear 1 _) hs).trans (map_zero _))))
  · have h := (mem _).1 hx
    simp only [ne_eq, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, not_false_eq_true,
      and_true] at h ⊢
    exact ⟨fun e => h.2 (neg_eq_iff_eq_neg.1 e), fun e => h.1 (neg_injective e)⟩

/-- The zeros of `1 + w²` are negative ends of the double cover, covered once. -/
theorem isEnd_branched {p : ℂ} (hp : 1 + p ^ 2 = 0) (h₀ : 2 * p ∈ Complex.slitPlane) :
    branched.IsEnd (SaddleTube.saddleForm 0) (p : OnePoint ℂ) (-1) (range SaddleTube.axis) 1 := by
  have he : ∀ r t, branched.endPoint (p : OnePoint ℂ) (-1) (r, t) =
      ((p + polar r t : ℂ) : OnePoint ℂ) := fun r t => by
    show Canon.Models.RiemannSphereOnePoint.chartZero.symm
      (Canon.Models.RiemannSphereOnePoint.chartZero (p : OnePoint ℂ) + _) = _
    rw [Canon.Models.RiemannSphereOnePoint.chartZero_coe,
      Canon.Models.RiemannSphereOnePoint.chartZero_symm_apply]
    simp [polar]
  exact ⟨one_pos, SaddleTube.axis, 1, _, isReebOrbit_axis, rfl,
    tendsto_end_root hp h₀ fun r t => congrArg branchedMap (he r t)⟩

/-- Infinity is a positive end of the double cover, covered twice. -/
theorem isEnd_branched_infty :
    branched.IsEnd (SaddleTube.saddleForm 0) OnePoint.infty 1 (range SaddleTube.axis) 2 := by
  have he : ∀ r t, 0 < r → branched.endPoint OnePoint.infty 1 (r, t) =
      (polar r⁻¹ t : OnePoint ℂ) := fun r t hr => by
    refine Eq.trans ?_ (chartInfty_symm_polar hr t)
    show Canon.Models.RiemannSphereOnePoint.chartInfty.symm _ = _
    congr 3
    simp
  exact ⟨two_pos, SaddleTube.axis, 1, _, isReebOrbit_axis, rfl,
    tendsto_end_infty fun r t hr => congrArg branchedMap (he r t hr)⟩

/-- The ends at one orbit count together: the double cover runs from the axis taken twice, one end,
to the axis taken twice, two ends. -/
theorem hasEnds_branched :
    branched.HasEnds (SaddleTube.saddleForm 0) (Finsupp.single (range SaddleTube.axis) 2)
      (Finsupp.single (range SaddleTube.axis) 2) := by
  classical
  have hne : (Complex.I : OnePoint ℂ) ≠ ((-Complex.I : ℂ) : OnePoint ℂ) := fun h =>
    Complex.I_ne_zero (CharZero.neg_eq_self_iff.1 (OnePoint.coe_injective h).symm)
  refine ⟨fun x : OnePoint ℂ => if x = OnePoint.infty then 1 else -1,
    fun _ => range SaddleTube.axis, fun x : OnePoint ℂ => if x = OnePoint.infty then 2 else 1,
    fun x hx => ?_, ?_, ?_⟩
  · beta_reduce
    rcases Finset.mem_insert.1 hx with rfl | hx
    · erw [if_neg (OnePoint.coe_ne_infty _), if_neg (OnePoint.coe_ne_infty _)]
      exact isEnd_branched (by simp) (by simp [Complex.mem_slitPlane_iff])
    rcases Finset.mem_insert.1 hx with rfl | hx
    · erw [if_neg (OnePoint.coe_ne_infty _), if_neg (OnePoint.coe_ne_infty _)]
      exact isEnd_branched (by simp) (by simp [Complex.mem_slitPlane_iff])
    · obtain rfl := Finset.mem_singleton.1 hx
      erw [if_pos rfl, if_pos rfl]
      exact isEnd_branched_infty
  all_goals
    rw [Finset.sum_filter]
    refine ((Finset.sum_insert (M := Set SolidTube →₀ ℕ) (by simp [hne])).trans
      (congrArg₂ (· + ·) rfl (Finset.sum_pair (M := Set SolidTube →₀ ℕ)
        (OnePoint.coe_ne_infty _))) |>.trans ?_).symm
    simp [(by decide : (-1 : ℤˣ) ≠ 1), (by decide : (1 : ℤˣ) ≠ -1), ← Finsupp.single_add]

open Classical in
/-- The cylinder over the axis with one more puncture. -/
noncomputable def pricked : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty, ((2 : ℂ) : OnePoint ℂ)}
  map := cylinderMap 1

/-- Non-example: a puncture across which the map extends is no end at a Reeb orbit. -/
theorem not_isCurve_pricked : ¬ pricked.IsCurve (SaddleTube.saddleForm 0) structureMap := by
  classical
  rintro ⟨-, -, -, -, -, -, h, -⟩
  obtain ⟨σ, C, m, -, γ, T, c, -, -, ht, -⟩ := h ((2 : ℂ) : OnePoint ℂ)
    (by show _ ∈ ({_, _, _} : Finset (OnePoint ℂ)); simp)
  have hr : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ ⊤, q.1 ∈ Ioo (0 : ℝ) 1 :=
    tendsto_fst.eventually (Ioo_mem_nhdsGT one_pos)
  obtain ⟨q, hq, h0, h1⟩ := ((ht.eventually_gt_atTop 1).and hr).exists
  set v : ℂ := q.1 * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I) with hv
  have hn : ‖v‖ = q.1 := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le,
      show -((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I =
        (-((σ : ℤ) : ℝ) * (2 * Real.pi * q.2) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have e : (pricked.map (pricked.endPoint ((2 : ℂ) : OnePoint ℂ) σ q)).1 =
      1 / (2 * Real.pi) * Real.log ‖2 + v‖ := by
    show (cylinderMap 1 (Canon.Models.RiemannSphereOnePoint.chartZero.symm
      (Canon.Models.RiemannSphereOnePoint.chartZero ((2 : ℂ) : OnePoint ℂ) + v))).1 = _
    rw [Canon.Models.RiemannSphereOnePoint.chartZero_coe,
      Canon.Models.RiemannSphereOnePoint.chartZero_symm_apply]
    simp [cylinderMap]
  have hlo : 1 ≤ ‖2 + v‖ := by
    have := norm_sub_le_norm_add (2 : ℂ) v
    rw [hn] at this
    norm_num at this
    linarith
  have hhi : ‖2 + v‖ ≤ 3 := by
    have := norm_add_le (2 : ℂ) v
    rw [hn] at this
    norm_num at this
    linarith
  have hl0 := Real.log_nonneg hlo
  have hl1 := Real.log_le_sub_one_of_pos (one_pos.trans_le hlo)
  have hc : 1 / (2 * Real.pi) * Real.log ‖2 + v‖ ≤ 1 / 4 * 2 :=
    mul_le_mul (one_div_le_one_div_of_le (by norm_num) (by linarith [Real.two_le_pi]))
      (by linarith) hl0 (by norm_num)
  have hc0 : 0 ≤ 1 / (2 * Real.pi) * Real.log ‖2 + v‖ := by positivity
  rw [e] at hq
  generalize 1 / (2 * Real.pi) * Real.log ‖2 + v‖ = H at hq hc hc0
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num at hq hc <;> linarith

open Classical in
/-- The cylinder over the axis with the value at `2` moved off the axis. -/
noncomputable def dented : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  map := Function.update (cylinderMap 1) ((2 : ℂ) : OnePoint ℂ) (0, ((1, 0), 0))

/-- Non-example: a map with a jump is no curve. -/
theorem not_isCurve_dented : ¬ dented.IsCurve (SaddleTube.saddleForm 0) structureMap := by
  classical
  rintro ⟨-, -, -, -, h, -⟩
  have : T1Space dented.Domain := inferInstanceAs (T1Space (OnePoint ℂ))
  have h2 : ((2 : ℂ) : OnePoint ℂ) ∈ dented.interior := by
    show _ ∉ ((({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ))) : Set (OnePoint ℂ))
    simp
  have hf : Continuous fun q : ℝ × SolidTube => q.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have hp : ContinuousAt (fun w : ℂ => (dented.map (w : OnePoint ℂ)).2.1.1) 2 :=
    hf.continuousAt.comp (ContinuousAt.comp (g := dented.map)
      (h.continuousOn.continuousAt ((Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds h2))
      OnePoint.continuous_coe.continuousAt)
  have h0 : ∀ w : ℂ, (dented.map (w : OnePoint ℂ)).2.1.1 = if w = 2 then 1 else 0 := fun w => by
    show (Function.update (cylinderMap 1) ((2 : ℂ) : OnePoint ℂ) _ (w : OnePoint ℂ)).2.1.1 = _
    rw [Function.update_apply]
    split_ifs <;> simp_all [cylinderMap, SaddleTube.axis]
  simp only [h0] at hp
  have := tendsto_nhds_unique_of_eventuallyEq (hp.mono_left (nhdsWithin_le_nhds (s := {2}ᶜ)))
    (tendsto_const_nhds (x := (0 : ℝ))) (by
      filter_upwards [self_mem_nhdsWithin] with w hw using if_neg hw)
  simp at this

/-- The cylinder over the axis beside a sphere that is mapped to a point. -/
noncomputable def accompanied : Parametrisation SolidTube where
  Domain := OnePoint ℂ ⊕ OnePoint ℂ
  punctures := (cylinder 1).punctures.map ⟨Sum.inl, Sum.inl_injective⟩
  map := Sum.elim (cylinder 1).map fun _ => (0, ((1, 0), 0))

/-- Non-example: a surface of two components is the domain of no curve. -/
theorem not_isCurve_accompanied :
    ¬ accompanied.IsCurve (SaddleTube.saddleForm 0) structureMap := by
  rintro ⟨-, -, h, -⟩
  have h' : ConnectedSpace (OnePoint ℂ ⊕ OnePoint ℂ) := h
  rcases isClopen_iff.1 (isClopen_range_inl (X := OnePoint ℂ) (Y := OnePoint ℂ)) with h0 | h1
  · exact (range_nonempty _).ne_empty h0
  · obtain ⟨x, hx⟩ := h1 ▸ mem_univ (Sum.inr OnePoint.infty : OnePoint ℂ ⊕ OnePoint ℂ)
    exact Sum.inl_ne_inr hx

open Classical in
/-- The cylinder over the axis, on the sphere with infinity doubled. -/
noncomputable def doubled : Parametrisation SolidTube where
  Domain := DoubledPoint (OnePoint ℂ) OnePoint.infty
  punctures := {DoubledPoint.copy _ false ((0 : ℂ) : OnePoint ℂ),
    DoubledPoint.copy _ false OnePoint.infty, DoubledPoint.copy _ true OnePoint.infty}
  map x := cylinderMap 1 x.proj

/-- Non-example: a surface that is not Hausdorff is the domain of no curve. -/
theorem not_isCurve_doubled : ¬ doubled.IsCurve (SaddleTube.saddleForm 0) structureMap := fun h =>
  DoubledPoint.not_t2Space (T := OnePoint ℂ) (N := OnePoint.infty) (not_isOpen_singleton _) h.2.1

open Classical in
/-- The cylinder over the axis, on the sphere with the conjugate coordinate as one more chart. -/
noncomputable def conjugated : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace :=
    { Canon.Models.RiemannSphereOnePoint.sphereChartedSpace with
      atlas := insert (Canon.Models.RiemannSphereOnePoint.chartZero.trans
          Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph)
        (Canon.Models.RiemannSphereOnePoint.sphereChartedSpace.atlas)
      chart_mem_atlas := fun x => Or.inr (chart_mem_atlas ℂ x) }
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  map := cylinderMap 1

/-- Non-example: a surface with a change of charts that is not holomorphic is the domain of no
curve. -/
theorem not_isCurve_conjugated :
    ¬ conjugated.IsCurve (SaddleTube.saddleForm 0) structureMap := by
  rintro ⟨-, -, -, h, -⟩
  let e : OpenPartialHomeomorph ℂ ℂ := Canon.Models.RiemannSphereOnePoint.chartZero.symm.trans
    (Canon.Models.RiemannSphereOnePoint.chartZero.trans
      Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph)
  have hc : ContDiffOn ℂ ω (𝓘(ℂ) ∘ e ∘ 𝓘(ℂ).symm) (𝓘(ℂ).symm ⁻¹' e.source ∩ range 𝓘(ℂ)) :=
    (mem_groupoid_of_pregroupoid.1
      (h.compatible (Or.inr Canon.Models.RiemannSphereOnePoint.chartZero_mem_atlas)
        (Or.inl rfl))).1
  have hd : DifferentiableAt ℂ (starRingEnd ℂ) 0 := by
    refine ((hc.contDiffAt (univ_mem' fun w => ⟨?_, w, rfl⟩)).differentiableAt
      (by simp)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    · simp [e, Canon.Models.RiemannSphereOnePoint.chartZero_source,
        Canon.Models.RiemannSphereOnePoint.chartZero_target]
    · simp [e]
  have h1 := hd.hasFDerivAt.restrictScalars ℝ
  have h2 := h1.unique Complex.conjCLE.hasFDerivAt
  have e₁ := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h2
  have e₂ := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h2
  simp at e₁ e₂
  simp [e₁, Complex.ext_iff] at e₂
  linarith

/-- The cylinder read with the height reversed. -/
noncomputable def reversed : Parametrisation SolidTube where
  Domain := (cylinder 1).Domain
  punctures := (cylinder 1).punctures
  map x := (-((cylinder 1).map x).1, ((cylinder 1).map x).2)

/-- Non-example: with the height reversed the cylinder is not holomorphic. -/
theorem not_isHolomorphicAt_reversed :
    ¬ reversed.IsHolomorphicAt (SaddleTube.saddleForm 0) structureMap ((1 : ℂ) : OnePoint ℂ) :=
  fun h => by
  have hh : reversed.heightDeriv ((1 : ℂ) : OnePoint ℂ) = -heightLinear 1 1 :=
    (hasMFDerivAt_cylinderMap_fst 1 one_ne_zero).neg.mfderiv
  have hp : reversed.projDeriv ((1 : ℂ) : OnePoint ℂ) = projLinear 1 1 :=
    projDeriv_cylinder 1 one_ne_zero
  have h1 := (h Complex.I).1
  rw [hh, hp] at h1
  have key : (-heightLinear 1 1) (Complex.I * Complex.I) =
      -SaddleTube.saddleForm 0 (reversed.map ((1 : ℂ) : OnePoint ℂ)).2
        (fun _ => projLinear 1 1 Complex.I) := h1
  rw [SaddleTube.saddleForm_apply] at key
  simp [heightLinear_apply, projLinear_apply, basisVec, reversed, map_coe,
    SaddleTube.axis] at key
  linarith [inv_pos.2 Real.pi_pos]

/-- The image of a cylinder of positive degree is the line times the axis. -/
theorem image_cylinder {k : ℕ} (hk : k ≠ 0) :
    (cylinder k).image = univ ×ˢ range SaddleTube.axis := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, -, rfl⟩ := mem_interior_cylinder_iff.1 hx
    exact ⟨mem_univ _, _, rfl⟩
  · obtain ⟨a, y⟩ := q
    rintro ⟨-, t, rfl⟩
    refine ⟨_, mem_interior_cylinder_iff.2
      ⟨polar (Real.exp (a * (2 * Real.pi) / k)) (t / k), polar_ne_zero (Real.exp_pos _), rfl⟩, ?_⟩
    refine (map_polar k (Real.exp_pos _) _).trans ?_
    rw [Real.log_exp]
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    refine Prod.ext ?_ (congrArg SaddleTube.axis ?_) <;> field_simp

/-- The cylinder covered `k` times runs from the axis taken `k` times to itself. -/
theorem hasEnds_cylinder {k : ℕ} (hk : 0 < k) :
    (cylinder k).HasEnds (SaddleTube.saddleForm 0) (Finsupp.single (range SaddleTube.axis) k)
      (Finsupp.single (range SaddleTube.axis) k) := by
  classical
  refine ⟨fun x : OnePoint ℂ => if x = OnePoint.infty then 1 else -1,
    fun _ => range SaddleTube.axis, fun _ => k, fun x hx => ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · beta_reduce
      erw [if_neg (OnePoint.coe_ne_infty (0 : ℂ))]
      exact isEnd_zero hk
    · obtain rfl := Finset.mem_singleton.1 hx
      beta_reduce
      erw [if_pos rfl]
      exact isEnd_infty hk
  all_goals
    rw [Finset.sum_filter]
    refine ((Finset.sum_pair (M := Set SolidTube →₀ ℕ)
      (OnePoint.coe_ne_infty (0 : ℂ))).trans ?_).symm
    simp [(by decide : (-1 : ℤˣ) ≠ 1), (by decide : (1 : ℤˣ) ≠ -1)]

/-- Example: a sphere with two punctures parametrises a curve from the axis to itself. -/
theorem exists_isCurve_hasEnds :
    ∃ u : Parametrisation SolidTube, u.IsCurve (SaddleTube.saddleForm 0) structureMap ∧
      u.image = univ ×ˢ range SaddleTube.axis ∧
      u.HasEnds (SaddleTube.saddleForm 0) (Finsupp.single (range SaddleTube.axis) 1)
        (Finsupp.single (range SaddleTube.axis) 1) :=
  ⟨cylinder 1, isCurve_cylinder, image_cylinder one_ne_zero, hasEnds_cylinder one_pos⟩

/-- In a Hausdorff manifold the sign, the orbit and the multiplicity of an end are determined. -/
theorem isEnd_unique {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {u : Parametrisation M} {p : u.Domain}
    {σ σ' : ℤˣ} {C C' : Set M} {m m' : ℕ} (h : u.IsEnd α p σ C m) (h' : u.IsEnd α p σ' C' m') :
    σ = σ' ∧ C = C' ∧ m = m' :=
  h.unique h'

/-- The cylinder covered `k` times has no other ends. -/
theorem hasEnds_cylinder_iff {k : ℕ} (hk : 0 < k) (P N : Set SolidTube →₀ ℕ) :
    (cylinder k).HasEnds (SaddleTube.saddleForm 0) P N ↔
      P = Finsupp.single (range SaddleTube.axis) k ∧
        N = Finsupp.single (range SaddleTube.axis) k :=
  ⟨fun h => h.unique (hasEnds_cylinder hk), fun h => h.1 ▸ h.2 ▸ hasEnds_cylinder hk⟩

/-- The cylinder punctured at infinity alone. -/
noncomputable def plane (k : ℕ) : Parametrisation SolidTube where
  Domain := (cylinder k).Domain
  punctures := {OnePoint.infty}
  map := (cylinder k).map

/-- An end at plus infinity counts at the positive side. -/
theorem hasEnds_plane {k : ℕ} (hk : 0 < k) :
    (plane k).HasEnds (SaddleTube.saddleForm 0) (Finsupp.single (range SaddleTube.axis) k) 0 := by
  classical
  refine ⟨fun _ => 1, fun _ => range SaddleTube.axis, fun _ => k, fun x hx => ?_, ?_, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hx
    exact isEnd_infty hk
  all_goals
    rw [Finset.sum_filter]
    refine ((Finset.sum_singleton (M := Set SolidTube →₀ ℕ) _ OnePoint.infty).trans ?_).symm
    simp [(by decide : (1 : ℤˣ) ≠ -1)]

/-- An end at plus infinity does not count at the negative side. -/
theorem not_hasEnds_plane_reversed {k : ℕ} (hk : 0 < k) :
    ¬ (plane k).HasEnds (SaddleTube.saddleForm 0) 0 (Finsupp.single (range SaddleTube.axis) k) := by
  classical
  rintro ⟨σ, C, m, hend, hp, -⟩
  have h := hend OnePoint.infty (Finset.mem_singleton_self _)
  rcases Int.units_eq_one_or (σ OnePoint.infty) with hσ | hσ
  · rw [Finset.sum_filter] at hp
    have h0 : (0 : Set SolidTube →₀ ℕ) =
        Finsupp.single (C OnePoint.infty) (m OnePoint.infty) :=
      hp.trans ((Finset.sum_singleton (M := Set SolidTube →₀ ℕ) _ OnePoint.infty).trans
        (by simp [hσ]))
    exact h.1.ne' (Finsupp.single_eq_zero.1 h0.symm)
  · exact not_isEnd_both ⟨isEnd_infty hk, hσ ▸ h⟩

/-- A curve with its ends is a current of multiplicity one. -/
theorem isCurrent_single_of_isCurve {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {u : Parametrisation M}
    {P N : Set M →₀ ℕ} (hu : u.IsCurve α J) (he : u.HasEnds α P N) (d : ℕ) (hd : d ≠ 0) :
    IsCurrent α J (d • P) (d • N) (Finsupp.single u.image d) := by
  have hs : (Finsupp.single u.image d).support = {u.image} := Finsupp.support_single _ hd
  refine ⟨fun _ => u, ⟨fun _ => hu, fun k => ?_,
    fun _ => P, fun _ => N, fun _ => he, ?_, ?_⟩⟩
  · exact (Finset.mem_singleton.1 (hs ▸ k.2)).symm
  all_goals
    refine ((Finset.sum_coe_sort (Finsupp.single u.image d).support
      fun S => (Finsupp.single u.image d) S • _).trans ?_).symm
    rw [hs, Finset.sum_singleton, Finsupp.single_eq_same]

/-- The cylinder parametrises the current that it carries, and no other image. -/
theorem parametrises_cylinder {d : ℕ} (hd : d ≠ 0) :
    Parametrises (SaddleTube.saddleForm 0) structureMap (Finsupp.single (range SaddleTube.axis) d)
        (Finsupp.single (range SaddleTube.axis) d)
        (Finsupp.single (univ ×ˢ range SaddleTube.axis) d) (fun _ => cylinder 1) ∧
      ¬ Parametrises (SaddleTube.saddleForm 0) structureMap
        (Finsupp.single (range SaddleTube.axis) d) (Finsupp.single (range SaddleTube.axis) d)
        (Finsupp.single ∅ d) (fun _ => cylinder 1) := by
  have hs : ∀ S : Set (ℝ × SolidTube), (Finsupp.single S d).support = {S} := fun S =>
    Finsupp.support_single S hd
  refine ⟨⟨fun _ => isCurve_cylinder, fun k => (image_cylinder one_ne_zero).trans
    (Finset.mem_singleton.1 (hs _ ▸ k.2)).symm, fun _ => Finsupp.single (range SaddleTube.axis) 1,
    fun _ => Finsupp.single (range SaddleTube.axis) 1, fun _ => hasEnds_cylinder one_pos, ?_, ?_⟩,
    fun h => ?_⟩
  iterate 2
    refine ((Finset.sum_coe_sort (Finsupp.single (univ ×ˢ range SaddleTube.axis) d).support
      fun S => (Finsupp.single (univ ×ˢ range SaddleTube.axis) d) S • _).trans ?_).symm
    rw [hs, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  have h1 := (h.image_eq ⟨∅, by simp [hs]⟩).symm.trans (image_cylinder one_ne_zero)
  have h2 : ((0 : ℝ), SaddleTube.axis 0) ∈ univ ×ˢ range SaddleTube.axis := ⟨mem_univ _, 0, rfl⟩
  rw [← h1] at h2
  exact h2

/-- The cylinder, counted `d` times, parametrises a current with one component just if this is the
line times the axis, and the current joins the axis taken `d` times to itself. -/
theorem parametrises_cylinder_iff {d : ℕ} (hd : d ≠ 0) (p m : Set SolidTube →₀ ℕ)
    (S : Set (ℝ × SolidTube)) :
    Parametrises (SaddleTube.saddleForm 0) structureMap p m (Finsupp.single S d)
        (fun _ => cylinder 1) ↔
      S = univ ×ˢ range SaddleTube.axis ∧ p = Finsupp.single (range SaddleTube.axis) d ∧
        m = Finsupp.single (range SaddleTube.axis) d := by
  have hs : (Finsupp.single S d).support = {S} := Finsupp.support_single S hd
  constructor
  · intro h
    refine ⟨(h.image_eq ⟨S, by simp [hs]⟩).symm.trans (image_cylinder one_ne_zero), ?_⟩
    obtain ⟨P, N, he, hp, hm⟩ := h.exists_ends
    have hk : ∀ k, P k = Finsupp.single (range SaddleTube.axis) 1 ∧
        N k = Finsupp.single (range SaddleTube.axis) 1 := fun k =>
      (hasEnds_cylinder_iff one_pos _ _).1 (he k)
    simp only [(hk _).1] at hp
    simp only [(hk _).2] at hm
    have hsum : ∑ k : ↥(Finsupp.single S d).support,
        (Finsupp.single S d) (k : Set (ℝ × SolidTube)) • Finsupp.single (range SaddleTube.axis) 1 =
          Finsupp.single (range SaddleTube.axis) d := by
      refine (Finset.sum_coe_sort (Finsupp.single S d).support fun T =>
        (Finsupp.single S d) T • Finsupp.single (range SaddleTube.axis) 1).trans ?_
      rw [hs, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    exact ⟨hp.trans hsum, hm.trans hsum⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact (parametrises_cylinder hd).1

/-- Example: the cylinder with multiplicity `d` is a current between the axis taken `d` times. -/
theorem isCurrent_cylinder {d : ℕ} (hd : d ≠ 0) :
    IsCurrent (SaddleTube.saddleForm 0) structureMap
      (Finsupp.single (range SaddleTube.axis) d) (Finsupp.single (range SaddleTube.axis) d)
      (Finsupp.single (univ ×ˢ range SaddleTube.axis) d) := by
  have h := isCurrent_single_of_isCurve isCurve_cylinder (hasEnds_cylinder one_pos) d hd
  rwa [image_cylinder one_ne_zero, Finsupp.smul_single, smul_eq_mul, mul_one] at h

/-- The empty current joins the empty orbit set to itself and nothing else. -/
theorem isCurrent_zero_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (p m : Set M →₀ ℕ) :
    IsCurrent α J p m 0 ↔ p = 0 ∧ m = 0 := by
  constructor
  · rintro ⟨u, -, -, P, N, -, hp, hm⟩
    exact ⟨hp.trans (Finset.sum_eq_zero fun k _ => by simp),
      hm.trans (Finset.sum_eq_zero fun k _ => by simp)⟩
  · rintro ⟨rfl, rfl⟩
    have h : ∀ k : ↥(0 : Set (ℝ × M) →₀ ℕ).support, False := fun k =>
      Finsupp.notMem_support_iff.2 rfl k.2
    refine ⟨fun k => (h k).elim, fun k => (h k).elim, fun k => (h k).elim, fun _ => 0, fun _ => 0,
      fun k => (h k).elim, ?_, ?_⟩ <;> simp

/-- The empty set is no component. -/
theorem not_isCurrent_empty_component {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (p m : Set M →₀ ℕ) :
    ¬ IsCurrent α J p m (Finsupp.single ∅ 1) := by
  rintro ⟨u, hu, him, -⟩
  obtain ⟨-, -, -, -, -, -, -, z, hz, -⟩ :=
    hu ⟨∅, by simp⟩
  have h := mem_image_of_mem (u _).map hz
  rw [← Parametrisation.image, him] at h
  exact h

/-- Over a closed contact manifold a curve is determined by its image: two curves with one image
differ by a holomorphic change of parameter. So the components of a current may be recorded as
sets. -/
theorem exists_reparametrisation {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J) {u v : Parametrisation M}
    (hu : u.IsCurve α J) (hv : v.IsCurve α J) (h : u.image = v.image) :
    ∃ (Φ : v.Domain → u.Domain) (Ψ : u.Domain → v.Domain),
      (∀ b ∈ v.interior, Φ b ∈ u.interior ∧ Ψ (Φ b) = b ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ b ∧
        u.map (Φ b) = v.map b) ∧
      ∀ a ∈ u.interior, Ψ a ∈ v.interior ∧ Φ (Ψ a) = a ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ a := by
  obtain ⟨Φ, Ψ, h⟩ := exists_isPuncturedReparametrisation hα hJ hu hv h
  exact ⟨Φ, Ψ, fun b hb => ⟨h.mem b hb, h.left_inv b hb, h.mdifferentiableAt b hb, h.map_eq b hb⟩,
    fun a ha => ⟨h.mem' a ha, h.right_inv a ha, h.mdifferentiableAt' a ha⟩⟩

/-- The cylinder is fixed by translations. -/
theorem translate_cylinder (c : ℝ) (d : ℕ) :
    translate c (Finsupp.single (univ ×ˢ range SaddleTube.axis) d) =
      Finsupp.single (univ ×ˢ range SaddleTube.axis) d := by
  rw [translate, Finsupp.mapDomain_single]
  congr 1
  ext ⟨a, y⟩
  constructor
  · rintro ⟨⟨b, z⟩, ⟨-, hz⟩, h⟩
    exact ⟨mem_univ _, (congrArg Prod.snd h) ▸ hz⟩
  · exact fun h => ⟨(a - c, y), ⟨mem_univ _, h.2⟩, by simp⟩

/-- Translations compose by addition. -/
theorem translate_translate {M : Type*} (c c' : ℝ) (𝒞 : Set (ℝ × M) →₀ ℕ) :
    translate c (translate c' 𝒞) = translate (c' + c) 𝒞 := by
  rw [translate, translate, ← Finsupp.mapDomain_comp]
  congr 1
  funext S
  simp [Set.image_image, add_assoc]

/-- A current on a closed contact manifold determines the orbit sets that it joins. -/
theorem ends_unique {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {p m p' m' : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
    (h : IsCurrent α J p m 𝒞) (h' : IsCurrent α J p' m' 𝒞) : p = p' ∧ m = m' :=
  h.ends_unique hα hJ h'

end EmbeddedContact.CurrentSanity
