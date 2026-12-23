import Canon.Lemmas.CassonGordon.ZeroSurgery.Degree
import Canon.Knot.ZeroSurgeryOfLift

/-!
# The first homology of the zero surgery along the lift of a knot

The zero surgery `N` of a cyclic branched cover `M` along the lift of the knot has
`H₁(N; ℤ) ≅ H₁(M; ℤ) × ℤ`: both groups are quotients of the first homology of the complement of
the lift, the one by the longitude, which is null, the other by the meridian, on which the degree
is one.

## Main results

* `Knot.IsZeroSurgeryOfLift.IsZeroFramedTube.chainClass_parallel_eq_zero`: the longitude is null.
* `Knot.IsSmoothCyclicBranchedCover.exists_addEquiv_zeroSurgery`: the splitting of `H₁(N; ℤ)`.
* `Knot.IsSmoothCyclicBranchedCover.exists_addEquiv_zeroSurgery_degree`: with the degree.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set Topology
open SingularHomology CassonGordon

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- The open tube got from a chart on `S¹ × D` by spreading the disc over the plane. -/
def squeezedTube (e : OpenPartialHomeomorph (Circle × ℂ) X)
    (he : e.source = univ ×ˢ ball 0 1) : C(Circle × ℂ, X) :=
  ⟨fun q => e (q.1, OpenPartialHomeomorph.univUnitBall q.2),
    e.continuousOn.comp_continuous (continuous_fst.prodMk
      ((continuousOn_univ.1 OpenPartialHomeomorph.univUnitBall.continuousOn).comp continuous_snd))
      fun q => he.symm.subset ⟨mem_univ _,
        OpenPartialHomeomorph.univUnitBall.map_source (x := q.2) (mem_univ _)⟩⟩

/-- The spread tube is an open embedding. -/
theorem isOpenEmbedding_squeezedTube (e : OpenPartialHomeomorph (Circle × ℂ) X)
    (he : e.source = univ ×ˢ ball 0 1) : IsOpenEmbedding (squeezedTube e he) := by
  refine (((OpenPartialHomeomorph.refl Circle).prod
    OpenPartialHomeomorph.univUnitBall).trans e).isOpenEmbedding ?_
  refine eq_univ_of_forall fun q => ⟨⟨mem_univ _, mem_univ _⟩, ?_⟩
  exact he.symm.subset ⟨mem_univ _,
    OpenPartialHomeomorph.univUnitBall.map_source (x := q.2) (mem_univ _)⟩

/-- The radius to which the circle of radius one is squeezed. -/
def squeezedRadius : ℝ := (√2)⁻¹

/-- The squeezed radius lies strictly between zero and one. -/
theorem squeezedRadius_mem_Ioo : squeezedRadius ∈ Ioo (0 : ℝ) 1 := by
  have h : (1 : ℝ) < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  exact ⟨inv_pos.2 (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩

/-- The spreading map on the circle of radius one. -/
theorem univUnitBall_coe_circle (v : Circle) :
    OpenPartialHomeomorph.univUnitBall (v : ℂ) = squeezedRadius • (v : ℂ) := by
  rw [OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe]
  norm_num [squeezedRadius]

/-- The spreading map keeps the axis. -/
theorem univUnitBall_eq_zero_iff {w : ℂ} : OpenPartialHomeomorph.univUnitBall w = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  swap
  · rw [h, OpenPartialHomeomorph.univUnitBall_apply_zero]
  rw [← OpenPartialHomeomorph.univUnitBall.left_inv (x := w) (mem_univ _), h,
    OpenPartialHomeomorph.univUnitBall_symm_apply_zero]

end CassonGordon

namespace Knot

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M N : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oN : Manifold.Orientation (𝓡 3) N}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

namespace IsZeroSurgeryOfLift.IsZeroFramedTube

/-- The tube, its disc spread over the plane. -/
abbrev openTube (hν : IsZeroFramedTube K o p ν) : C(Circle × ℂ, M) :=
  squeezedTube ν.toOpenPartialHomeomorph hν.1

/-- The open tube meets the preimage of the knot in its core. -/
theorem openTube_mem_iff (hν : IsZeroFramedTube K o p ν) (q : Circle × ℂ) :
    hν.openTube q ∈ (p ⁻¹' K.carrier)ᶜ ↔ q.2 ≠ 0 := by
  refine ⟨fun hq h0 => hq ?_, fun h0 => ?_⟩
  · change p (ν (q.1, OpenPartialHomeomorph.univUnitBall q.2)) ∈ K.carrier
    rw [h0, OpenPartialHomeomorph.univUnitBall_apply_zero, ← Circle.exp_arg q.1, hν.2.1]
    exact K.carrier_fin_one ▸ mem_range_self _
  · exact hν.2.2.2.1 (q.1, OpenPartialHomeomorph.univUnitBall q.2)
      (hν.1.symm.subset ⟨mem_univ _,
        OpenPartialHomeomorph.univUnitBall.map_source (x := q.2) (mem_univ _)⟩)
      fun h => h0 (univUnitBall_eq_zero_iff.1 h)

/-- The core is all of the preimage of the knot. -/
theorem mem_range_openTube (hν : IsZeroFramedTube K o p ν)
    (h : IsSmoothCyclicBranchedCover n K o p) (x : M) (hx : x ∉ (p ⁻¹' K.carrier)ᶜ) :
    x ∈ range hν.openTube := by
  have hxK : p x ∈ K.carrier := not_not.1 hx
  obtain ⟨s, hs⟩ : p x ∈ range (K 0) := K.carrier_fin_one ▸ hxK
  have hval : p (hν.openTube (Circle.exp s, 0)) = K 0 s := by
    change p (ν (Circle.exp s, OpenPartialHomeomorph.univUnitBall 0)) = _
    rw [OpenPartialHomeomorph.univUnitBall_apply_zero, hν.2.1]
  exact ⟨_, h.injOn_preimage_carrier
    (show p _ ∈ K.carrier from hval ▸ K.carrier_fin_one ▸ mem_range_self s) hxK (hval.trans hs)⟩

/-- A curve beside the core in the tube, at a positive height. -/
def sideCurve (hν : IsZeroFramedTube K o p ν) (c : Ioo (0 : ℝ) 1) :
    C(Circle, ↥((p ⁻¹' K.carrier)ᶜ)) :=
  ⟨fun u => ⟨ν (u, ((c : ℝ) : ℂ)), hν.2.2.2.1 (u, ((c : ℝ) : ℂ))
      (hν.1.symm.subset ⟨mem_univ _, by simp [abs_of_pos c.2.1, c.2.2]⟩)
      (Complex.ofReal_ne_zero.2 c.2.1.ne')⟩,
    (ν.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun u =>
      hν.1.symm.subset ⟨mem_univ _, by simp [abs_of_pos c.2.1, c.2.2]⟩).subtype_mk _⟩

/-- A circle around the core in the tube. -/
def roundCurve (hν : IsZeroFramedTube K o p ν) (c : Ioo (0 : ℝ) 1) :
    C(Circle, ↥((p ⁻¹' K.carrier)ᶜ)) :=
  ⟨fun v => ⟨ν (1, (c : ℝ) • (v : ℂ)), hν.2.2.2.1 (1, (c : ℝ) • (v : ℂ))
      (hν.1.symm.subset ⟨mem_univ _, by simp [abs_of_pos c.2.1, Circle.norm_coe, c.2.2]⟩)
      (smul_ne_zero c.2.1.ne' (Circle.coe_ne_zero v))⟩,
    (ν.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun u =>
      hν.1.symm.subset ⟨mem_univ _,
        by simp [abs_of_pos c.2.1, Circle.norm_coe, c.2.2]⟩).subtype_mk _⟩

/-- Two heights are joined inside the tube. -/
theorem segment_mem_Ioo (c d : Ioo (0 : ℝ) 1) (t : unitInterval) :
    (1 - (t : ℝ)) * c + t * d ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · nlinarith [c.2.1, d.2.1, t.2.1, t.2.2, le_min c.2.1.le d.2.1.le,
      mul_le_mul_of_nonneg_left (min_le_left (c : ℝ) d) (sub_nonneg.2 t.2.2),
      mul_le_mul_of_nonneg_left (min_le_right (c : ℝ) d) t.2.1, lt_min c.2.1 d.2.1]
  · nlinarith [max_lt c.2.2 d.2.2,
      mul_le_mul_of_nonneg_left (le_max_left (c : ℝ) d) (sub_nonneg.2 t.2.2),
      mul_le_mul_of_nonneg_left (le_max_right (c : ℝ) d) t.2.1]

/-- The curves beside the core are homotopic to each other. -/
theorem homotopic_sideCurve (hν : IsZeroFramedTube K o p ν) (c d : Ioo (0 : ℝ) 1) :
    (hν.sideCurve c).Homotopic (hν.sideCurve d) := by
  refine ⟨⟨⟨fun q => hν.sideCurve ⟨_, segment_mem_Ioo c d q.1⟩ q.2, ?_⟩,
    fun u => ?_, fun u => ?_⟩⟩
  · refine Continuous.subtype_mk (ν.contMDiffOn_toFun.continuousOn.comp_continuous
      (by fun_prop) fun q => hν.1.symm.subset ⟨mem_univ _, ?_⟩) _
    have h := segment_mem_Ioo c d q.1
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h.1.le]
    exact h.2
  · exact Subtype.ext (by simp [sideCurve])
  · exact Subtype.ext (by simp [sideCurve])

/-- The circles around the core are homotopic to each other. -/
theorem homotopic_roundCurve (hν : IsZeroFramedTube K o p ν) (c d : Ioo (0 : ℝ) 1) :
    (hν.roundCurve c).Homotopic (hν.roundCurve d) := by
  refine ⟨⟨⟨fun q => hν.roundCurve ⟨_, segment_mem_Ioo c d q.1⟩ q.2, ?_⟩,
    fun u => ?_, fun u => ?_⟩⟩
  · refine Continuous.subtype_mk (ν.contMDiffOn_toFun.continuousOn.comp_continuous
      (by fun_prop) fun q => hν.1.symm.subset ⟨mem_univ _, ?_⟩) _
    have h := segment_mem_Ioo c d q.1
    rw [mem_ball_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h.1.le]
    exact h.2
  · exact Subtype.ext (by simp [roundCurve])
  · exact Subtype.ext (by simp [roundCurve])

/-- The parallel of the open tube. -/
theorem parallelCurve_eq (hν : IsZeroFramedTube K o p ν) :
    parallelCurve hν.openTube_mem_iff = hν.sideCurve ⟨_, squeezedRadius_mem_Ioo⟩ :=
  ContinuousMap.ext fun u => Subtype.ext (congrArg (fun w => ν (u, w)) (by
    refine (univUnitBall_coe_circle 1).trans ?_
    simp [Complex.real_smul]))

/-- The meridian of the open tube. -/
theorem meridianCurve_eq (hν : IsZeroFramedTube K o p ν) :
    meridianCurve hν.openTube_mem_iff = hν.roundCurve ⟨_, squeezedRadius_mem_Ioo⟩ :=
  ContinuousMap.ext fun v => Subtype.ext
    (congrArg (fun w => ν ((1 : Circle), w)) (univUnitBall_coe_circle v))

/-- **The longitude is null in the complement of the lift.** -/
theorem chainClass_parallel_eq_zero (hν : IsZeroFramedTube K o p ν) :
    integralH1.map (parallelCurve hν.openTube_mem_iff) integralH1.circleGenerator = 0 := by
  obtain ⟨γ, c, hγ, hc⟩ := hν.2.2.2.2
  have h0 : integralH1.map γ integralH1.circleGenerator = 0 := by
    rw [← integralH1.chainClass_circleSimplex, ← hc]
    exact (congrArg (cycleClass ℤ (singularChainComplexB ℤ _) 1)
      (singularChainLinearEquivFinsupp_symm_singularChainBoundary 1 c)).trans (cycleClass_d ℤ 1 _)
  have e : γ = hν.sideCurve ⟨2⁻¹, by norm_num, by norm_num⟩ :=
    ContinuousMap.ext fun u => Subtype.ext ((hγ u).trans (by simp [sideCurve]))
  rw [parallelCurve_eq, integralH1.map_eq_of_homotopic
    (hν.homotopic_sideCurve _ ⟨2⁻¹, by norm_num, by norm_num⟩), ← e, h0]

/-- The meridian dies in the cover. -/
theorem map_inclusion_meridianCurve (hν : IsZeroFramedTube K o p ν) :
    integralH1.map (inclusion (p ⁻¹' K.carrier)ᶜ)
      (integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator) = 0 := by
  rw [← integralH1.map_comp_apply]
  refine LinearMap.congr_fun
    (integralH1.map_eq_zero_of_homotopic_const (y := hν.openTube (1, 0)) ?_) _
  refine ⟨⟨⟨fun q => hν.openTube (1, (1 - (q.1 : ℝ)) • (q.2 : ℂ)), by fun_prop⟩,
    fun v => ?_, fun v => ?_⟩⟩
  · simp [meridianCurve, punctureMap, torusIn, FundamentalGroup.sliceRight]
    rfl
  · simp

end IsZeroSurgeryOfLift.IsZeroFramedTube

namespace IsZeroSurgeryOfLift.IsZeroFramedTube

/-- **The new solid torus as an open tube**: the complement of its core is that of the lift, and
its meridian is the parallel of the lift. -/
theorem exists_openTube_surgery (hν : IsZeroFramedTube K o p ν)
    {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞} (hψ : IsZeroSurgery K o p ν oN ψ) :
    ∃ (τ' : C(Circle × ℂ, N)) (hrel' : ∀ q, τ' q ∈ ψ.target ↔ q.2 ≠ 0)
      (g : ↥((p ⁻¹' K.carrier)ᶜ) ≃ₜ ↥ψ.target),
      IsOpenEmbedding τ' ∧ (∀ x, x ∉ ψ.target → x ∈ range τ') ∧ (∀ x, (g x : N) = ψ x) ∧
        meridianCurve hrel' =
          (g : C(↥((p ⁻¹' K.carrier)ᶜ), ↥ψ.target)).comp (parallelCurve hν.openTube_mem_iff) := by
  obtain ⟨-, -, hsrc, ν', hν', htgt, -, hform⟩ := hψ
  let τ' : C(Circle × ℂ, N) := squeezedTube
    ((Homeomorph.prodComm Circle ℂ).transOpenPartialHomeomorph ν'.toOpenPartialHomeomorph)
    (by
      ext q
      change q.swap ∈ ν'.source ↔ _
      rw [hν']
      simp [and_comm])
  have hmem' : ∀ q : Circle × ℂ, (OpenPartialHomeomorph.univUnitBall q.2, q.1) ∈ ν'.source :=
    fun q => hν'.symm.subset
      ⟨OpenPartialHomeomorph.univUnitBall.map_source (x := q.2) (mem_univ _), mem_univ _⟩
  have hrel' : ∀ q, τ' q ∈ ψ.target ↔ q.2 ≠ 0 := by
    intro q
    rw [htgt, mem_compl_iff, not_iff_not]
    change ν' (OpenPartialHomeomorph.univUnitBall q.2, q.1) ∈ ν' '' _ ↔ _
    constructor
    · rintro ⟨⟨a, b⟩, ⟨rfl : a = 0, -⟩, hab⟩
      have h0 : ((0 : ℂ), b) ∈ ν'.source :=
        hν'.symm.subset ⟨mem_ball_self one_pos, mem_univ _⟩
      exact univUnitBall_eq_zero_iff.1 (congrArg Prod.fst (ν'.injOn h0 (hmem' q) hab)).symm
    · exact fun h0 => ⟨(0, q.1), ⟨rfl, mem_univ _⟩,
        by rw [h0, OpenPartialHomeomorph.univUnitBall_apply_zero]⟩
  have hcov' : ∀ x, x ∉ ψ.target → x ∈ range τ' := by
    intro x hx
    rw [htgt, mem_compl_iff, not_not] at hx
    obtain ⟨⟨a, b⟩, ⟨rfl : a = 0, -⟩, hab⟩ := hx
    exact ⟨(b, 0), (congrArg (fun w => ν' (w, b))
      OpenPartialHomeomorph.univUnitBall_apply_zero).trans hab⟩
  refine ⟨τ', hrel',
    (Homeomorph.setCongr hsrc.symm).trans ψ.toOpenPartialHomeomorph.toHomeomorphSourceTarget,
    isOpenEmbedding_squeezedTube _ _, hcov', fun _ => rfl, ?_⟩
  refine ContinuousMap.ext fun v => Subtype.ext ?_
  change ν' (OpenPartialHomeomorph.univUnitBall (v : ℂ), 1) =
    ψ (ν (v, OpenPartialHomeomorph.univUnitBall ((1 : Circle) : ℂ)))
  rw [univUnitBall_coe_circle, univUnitBall_coe_circle]
  exact (hform v 1 _ squeezedRadius_mem_Ioo).symm

end IsZeroSurgeryOfLift.IsZeroFramedTube

namespace IsSmoothCyclicBranchedCover

open IsZeroSurgeryOfLift

/-- **The first homology of the zero surgery**: it is the product of that of the cover and of an
infinite cyclic group generated by the meridian, and the first coordinate of a class of the
complement of the lift is its image in the cover; the second coordinate vanishes exactly when the
class is null downstairs. -/
theorem exists_addEquiv_zeroSurgery_degree (h : IsSmoothCyclicBranchedCover n K o p)
    {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
    (hN : IsLiftMeridian K o p oN f μ) :
    ∃ Φ : integralH1 N ≃+ integralH1 M × ℤ, Φ μ = (0, 1) ∧
      (∀ y, (Φ (integralH1.map f y)).1 =
        integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y) ∧
      ∀ y, (Φ (integralH1.map f y)).2 = 0 ↔ integralH1.map h.coverMap y = 0 := by
  obtain ⟨-, ν, ψ, γ, hν, hψ, hf, hγ, rfl⟩ := hN
  have := h.pathConnectedSpace_preimage_compl
  set mer := integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator
  obtain ⟨δ, hδ, hδ0⟩ := h.exists_degree (isOpenEmbedding_squeezedTube _ hν.1) hν.openTube_mem_iff
    hν.chainClass_parallel_eq_zero
  have hS : IsOpen ((p ⁻¹' K.carrier)ᶜ) := (K.isClosed_carrier.preimage h.1.continuous).isOpen_compl
  -- the homomorphism to the product
  let Ψ : integralH1 ↥((p ⁻¹' K.carrier)ᶜ) →+ integralH1 M × ℤ :=
    (integralH1.map (inclusion ((p ⁻¹' K.carrier)ᶜ))).toAddMonoidHom.prod δ.toAddMonoidHom
  have hΨ : Function.Bijective Ψ := by
    refine ⟨(injective_iff_map_eq_zero Ψ).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨k, rfl⟩ := exists_eq_zsmul_of_map_inclusion_eq_zero
        (isOpenEmbedding_squeezedTube _ hν.1) hS hν.openTube_mem_iff (hν.mem_range_openTube h)
        (congrArg Prod.fst hx)
      have h2 : k • δ mer = 0 := by
        rw [← map_zsmul]
        exact congrArg Prod.snd hx
      rw [hδ, smul_eq_mul, mul_one] at h2
      rw [h2, zero_zsmul]
    · obtain ⟨x, hx⟩ := surjective_map_inclusion (isOpenEmbedding_squeezedTube _ hν.1) hS
        hν.openTube_mem_iff (hν.mem_range_openTube h) y.1
      refine ⟨x + (y.2 - δ x) • mer, Prod.ext ?_ ?_⟩
      · change integralH1.map (inclusion ((p ⁻¹' K.carrier)ᶜ)) (x + (y.2 - δ x) • mer) = y.1
        rw [map_add, map_zsmul, hν.map_inclusion_meridianCurve, hx, zsmul_zero, add_zero]
      · change δ (x + (y.2 - δ x) • mer) = y.2
        rw [map_add, map_zsmul, hδ, smul_eq_mul, mul_one]
        ring
  -- the inclusion of the complement in the surgery
  obtain ⟨τ', hrel', e, hτ', hcov', he, hmer'⟩ := hν.exists_openTube_surgery hψ
  let g : C(↥((p ⁻¹' K.carrier)ᶜ), ↥ψ.target) := e
  let g' : C(↥ψ.target, ↥((p ⁻¹' K.carrier)ᶜ)) := e.symm
  have hfg : f = (inclusion ψ.target).comp g :=
    ContinuousMap.ext fun x => (hf x).trans (he x).symm
  have : PathConnectedSpace ↥ψ.target := e.surjective.pathConnectedSpace e.continuous
  have hgg : ∀ x, integralH1.map g' (integralH1.map g x) = x := fun x => by
    rw [← integralH1.map_comp_apply,
      show g'.comp g = ContinuousMap.id _ from ContinuousMap.ext e.symm_apply_apply,
      integralH1.map_id, LinearMap.id_apply]
  have hgg' : ∀ x, integralH1.map g (integralH1.map g' x) = x := fun x => by
    rw [← integralH1.map_comp_apply,
      show g.comp g' = ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply,
      integralH1.map_id, LinearMap.id_apply]
  have hF : Function.Bijective (integralH1.map f) := by
    rw [hfg]
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · rw [integralH1.map_comp_apply] at hx
      obtain ⟨k, hk⟩ := exists_eq_zsmul_of_map_inclusion_eq_zero
        hτ' ψ.open_target hrel' hcov' hx
      rw [hmer', integralH1.map_comp_apply, hν.chainClass_parallel_eq_zero, map_zero,
        zsmul_zero] at hk
      rw [← hgg x, hk, map_zero]
    · obtain ⟨x, hx⟩ := surjective_map_inclusion hτ'
        ψ.open_target hrel' hcov' y
      exact ⟨integralH1.map g' x, by rw [integralH1.map_comp_apply, hgg', hx]⟩
  let F := AddEquiv.ofBijective (integralH1.map f).toAddMonoidHom hF
  refine ⟨F.symm.trans (AddEquiv.ofBijective Ψ hΨ), ?_, fun y => ?_, fun y => ?_⟩
  · have hμ : chainClass (chainImage f (Finsupp.single (circleSimplex γ) 1)) =
        integralH1.map f (integralH1.map γ integralH1.circleGenerator) := by
      rw [chainImage, Finsupp.mapDomain_single, ← integralH1.map_comp_apply,
        ← integralH1.chainClass_circleSimplex]
      rfl
    have hγ' : γ = hν.roundCurve ⟨2⁻¹, by norm_num, by norm_num⟩ := ContinuousMap.ext fun v =>
      Subtype.ext ((hγ v).trans (congrArg (fun w => ν ((1 : Circle), w))
        (by simp [Complex.real_smul])))
    change Ψ (F.symm (chainClass (chainImage f (Finsupp.single (circleSimplex γ) 1)))) = _
    rw [hμ]
    refine (congrArg Ψ (F.symm_apply_apply (integralH1.map γ integralH1.circleGenerator))).trans ?_
    rw [hγ', integralH1.map_eq_of_homotopic (hν.homotopic_roundCurve _ ⟨_, squeezedRadius_mem_Ioo⟩),
      ← hν.meridianCurve_eq]
    exact Prod.ext hν.map_inclusion_meridianCurve hδ
  · change (Ψ (F.symm (integralH1.map f y))).1 = _
    exact congrArg Prod.fst (congrArg Ψ (F.symm_apply_apply y))
  · change (Ψ (F.symm (integralH1.map f y))).2 = 0 ↔ _
    rw [show F.symm (integralH1.map f y) = y from F.symm_apply_apply y]
    exact hδ0 y

/-- The splitting of the first homology, without the degree. -/
theorem exists_addEquiv_zeroSurgery (h : IsSmoothCyclicBranchedCover n K o p)
    {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
    (hN : IsLiftMeridian K o p oN f μ) :
    ∃ Φ : integralH1 N ≃+ integralH1 M × ℤ, Φ μ = (0, 1) ∧
      ∀ y, (Φ (integralH1.map f y)).1 =
        integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y :=
  let ⟨Φ, hμ, hf, _⟩ := h.exists_addEquiv_zeroSurgery_degree hN
  ⟨Φ, hμ, hf⟩

end IsSmoothCyclicBranchedCover

end Knot
