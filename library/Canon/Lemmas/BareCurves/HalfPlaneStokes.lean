/-
Stokes' theorem in the half-plane, for differences of Jacobians.
-/
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Jacobians in the half-plane

Let `F` and `K` be functions on the half-plane with values in a normed space and in its dual, where
`K` vanishes on the boundary.  The integral of the two-form `dK ∧ dF`, weighted with a fixed
function, depends continuously on `F` and `K` in the uniform topology, as long as their energies are
bounded: by Stokes' theorem all derivatives of the difference can be put on the weight.

## Main results

* `BareCurves.setIntegral_sub_jacobian`: Stokes' theorem.
* `BareCurves.abs_setIntegral_sub_jacobian_le`: the bound for the difference.
-/

open MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The value of the two-form `dK ∧ dF` on the frame `∂₁, ∂₀` of the plane. -/
def jacobian (K : EuclideanSpace ℝ (Fin 2) → V →L[ℝ] ℝ) (F : EuclideanSpace ℝ (Fin 2) → V)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ K z (EuclideanSpace.single 1 1) (fderiv ℝ F z (EuclideanSpace.single 0 1)) -
    fderiv ℝ K z (EuclideanSpace.single 0 1) (fderiv ℝ F z (EuclideanSpace.single 1 1))

/-- The part of the one-form `K dF - K' dF'` that is small with `K - K'` and `F - F'`. -/
def smallForm (K K' : EuclideanSpace ℝ (Fin 2) → V →L[ℝ] ℝ) (F F' : EuclideanSpace ℝ (Fin 2) → V)
    (j : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (K z - K' z) (fderiv ℝ F z (EuclideanSpace.single j 1)) -
    fderiv ℝ K' z (EuclideanSpace.single j 1) (F z - F' z)

/-- The derivatives of this one-form. -/
theorem fderiv_smallForm {K K' : EuclideanSpace ℝ (Fin 2) → V →L[ℝ] ℝ}
    {F F' : EuclideanSpace ℝ (Fin 2) → V} {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hK : ContDiffAt ℝ 2 K z) (hK' : ContDiffAt ℝ 2 K' z)
    (hF : ContDiffAt ℝ 2 F z) (hF' : ContDiffAt ℝ 2 F' z) (hh : DifferentiableAt ℝ h z) :
    fderiv ℝ (fun z => h z * smallForm K K' F F' 1 z) z (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun z => h z * smallForm K K' F F' 0 z) z (EuclideanSpace.single 1 1) =
      fderiv ℝ h z (EuclideanSpace.single 0 1) * smallForm K K' F F' 1 z -
          fderiv ℝ h z (EuclideanSpace.single 1 1) * smallForm K K' F F' 0 z -
        h z * (jacobian K F z - jacobian K' F' z) := by
  have d1 : ∀ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {G : EuclideanSpace ℝ (Fin 2) → W}, ContDiffAt ℝ 2 G z → HasFDerivAt G (fderiv ℝ G z) z :=
    fun hG => (hG.differentiableAt (by simp)).hasFDerivAt
  have d2 : ∀ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {G : EuclideanSpace ℝ (Fin 2) → W}, ContDiffAt ℝ 2 G z →
      HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z := fun hG =>
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 (j : Fin 2) : HasFDerivAt (fun z => h z * smallForm K K' F F' j z) _ z :=
    hh.hasFDerivAt.mul ((((d1 hK).sub (d1 hK')).clm_apply
      ((d2 hF).clm_apply (hasFDerivAt_const _ z))).sub
        (((d2 hK').clm_apply (hasFDerivAt_const _ z)).clm_apply ((d1 hF).sub (d1 hF'))))
  have s1 := (hF.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  have s2 := (hK'.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  rw [(h1 0).fderiv, (h1 1).fderiv]
  simp [smallForm, jacobian, s1, s2]
  ring

/-- The open half-plane. -/
theorem isOpen_halfPlane : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

theorem isClosed_closedHalfPlane : IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} :=
  isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

/-- A function with compact support that is continuous up to the boundary is integrable. -/
theorem integrableOn_halfPlane {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasureOnCompacts ν] {C N : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    (hN : C ∩ {z | 0 ≤ z 0} ⊆ N) {G G' : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : ContinuousOn G N)
    (h0 : ∀ z, 0 < z 0 → z ∉ C → G' z = 0) (he : ∀ z ∈ C, 0 < z 0 → G' z = G z) :
    IntegrableOn G' {z | 0 < z 0} ν := by
  have h1 : IntegrableOn G (C ∩ {z | 0 ≤ z 0}) ν :=
    (hG.mono hN).integrableOn_compact (hC.inter_right isClosed_closedHalfPlane)
  have h2 : IntegrableOn G' (C ∩ {z | 0 < z 0}) ν :=
    (h1.mono_set fun z hz => ⟨hz.1, (show 0 < z 0 from hz.2).le⟩).congr_fun
      (fun z hz => (he z hz.1 hz.2).symm)
        (hC.isClosed.measurableSet.inter isOpen_halfPlane.measurableSet)
  exact h2.of_forall_sdiff_eq_zero isOpen_halfPlane.measurableSet fun z hz =>
    h0 z hz.1 fun h => hz.2 ⟨h, hz.1⟩

section

variable {ν : Measure (EuclideanSpace ℝ (Fin 2))} [ν.IsAddHaarMeasure]
  {O : Set (EuclideanSpace ℝ (Fin 2))} {K K' : EuclideanSpace ℝ (Fin 2) → V →L[ℝ] ℝ}
  {F F' : EuclideanSpace ℝ (Fin 2) → V} {h : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- **Stokes' theorem** for the difference of two Jacobians. -/
theorem setIntegral_sub_jacobian (hO : IsOpen O) (hK : ContDiffOn ℝ 2 K ({z | 0 ≤ z 0} ∩ O))
    (hK' : ContDiffOn ℝ 2 K' ({z | 0 ≤ z 0} ∩ O)) (hF : ContDiffOn ℝ 2 F ({z | 0 ≤ z 0} ∩ O))
    (hF' : ContDiffOn ℝ 2 F' ({z | 0 ≤ z 0} ∩ O)) (hK0 : ∀ z ∈ O, z 0 = 0 → K z = 0)
    (hK0' : ∀ z ∈ O, z 0 = 0 → K' z = 0) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h)
    (hs : tsupport h ∩ {z | 0 ≤ z 0} ⊆ O) :
    IntegrableOn (fun z => h z * (jacobian K F z - jacobian K' F' z)) {z | 0 < z 0} ν ∧
      ∫ z in {z | 0 < z 0}, h z * (jacobian K F z - jacobian K' F' z) ∂ν =
        ∫ z in {z | 0 < z 0}, (fderiv ℝ h z (EuclideanSpace.single 0 1) * smallForm K K' F F' 1 z -
          fderiv ℝ h z (EuclideanSpace.single 1 1) * smallForm K K' F F' 0 z) ∂ν := by
  set N := {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} ∩ O with hN
  have hsN : tsupport h ∩ {z | 0 ≤ z 0} ⊆ N := fun z hz => ⟨hz.2, hs hz⟩
  have hn : ∀ z : EuclideanSpace ℝ (Fin 2), 0 < z 0 →
      {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} ∈ 𝓝 z := fun z hz =>
    Filter.mem_of_superset (isOpen_halfPlane.mem_nhds hz) fun y hy => (show 0 < y 0 from hy).le
  have hNo : ∀ z ∈ O, 0 < z 0 → N ∈ 𝓝 z := fun z hz h0 =>
    Filter.inter_mem (hn z h0) (hO.mem_nhds hz)
  have hHu : UniqueDiffOn ℝ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} :=
    uniqueDiffOn_convex ((convex_Ici (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap) ⟨EuclideanSpace.single 0 1,
        mem_interior_iff_mem_nhds.2 (hn _ (by simp))⟩
  have hNu : UniqueDiffOn ℝ N := hHu.inter hO
  -- the small one-form up to the boundary
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j z =>
    (K z - K' z) (fderivWithin ℝ F N z (EuclideanSpace.single j 1)) -
      fderivWithin ℝ K' N z (EuclideanSpace.single j 1) (F z - F' z)
  have hb1 : ∀ j, ContDiffOn ℝ 1 (b j) N := fun j =>
    ((hK.sub hK').of_le one_le_two |>.clm_apply
      ((hF.fderivWithin hNu (by norm_num)).clm_apply contDiffOn_const)).sub
        (((hK'.fderivWithin hNu (by norm_num)).clm_apply contDiffOn_const).clm_apply
          ((hF.sub hF').of_le one_le_two))
  have hb : ∀ j, ∀ z ∈ O, 0 < z 0 → b j z = smallForm K K' F F' j z := fun j z hz h0 => by
    simp only [b, smallForm, fderivWithin_of_mem_nhds (hNo z hz h0)]
  have ha : ∀ j, ContDiffOn ℝ 1 (fun z => h z * b j z) {z | 0 ≤ z 0} := fun j z hz => by
    by_cases hzs : z ∈ tsupport h
    · exact (((hh.of_le one_le_two).contDiffOn.mul (hb1 j)) z
        (hsN ⟨hzs, hz⟩)).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hs ⟨hzs, hz⟩))))
    · refine contDiffWithinAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isClosed_tsupport h).isOpen_compl.mem_nhds hzs)] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hzs, zero_mul]
  have hz0 : ∀ {z}, z ∉ tsupport h → ∀ j, h z * b j z = 0 := fun hz j => by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hwall : ∀ z, z 0 = 0 → h z * b 1 z = 0 := fun z h0 => by
    by_cases hzs : z ∈ tsupport h
    swap
    · exact hz0 hzs 1
    have hzO : z ∈ O := hs ⟨hzs, h0.ge⟩
    -- the derivative along the boundary
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => z + t • EuclideanSpace.single 1 1
    have hc0 : c 0 = z := by simp [c]
    have hcd : HasDerivAt c (EuclideanSpace.single 1 1) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 1 (1 : ℝ))).const_add z
      rwa [one_smul] at h1
    have hcO : c ⁻¹' O ∈ 𝓝 0 := hcd.continuousAt (hc0.symm ▸ hO.mem_nhds hzO)
    have hcN : MapsTo c (c ⁻¹' O) N := fun t ht => ⟨by simp [c, h0], ht⟩
    have h1 : HasFDerivWithinAt K' (fderivWithin ℝ K' N z) N (c 0) :=
      hc0.symm ▸ (hK'.differentiableOn (by simp) z ⟨h0.ge, hzO⟩).hasFDerivWithinAt
    have h2 := (h1.comp_hasDerivWithinAt 0 hcd.hasDerivWithinAt hcN).hasDerivAt hcO
    have h3 : K' ∘ c =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hcO] with t ht using hK0' _ ht (by simp [c, h0])
    have h4 := h2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h3)
    simp only [b, h4, hK0 z hzO h0, hK0' z hzO h0, sub_zero, zero_apply, mul_zero]
  have i1 := Manifold.setIntegral_fderiv_single_eq_zero (μ := ν) (ha 1) hc
    (fun z _ hz => hz0 hz 1) 0 fun _ => hwall
  have i0 := Manifold.setIntegral_fderiv_single_eq_zero (μ := ν) (ha 0) hc
    (fun z _ hz => hz0 hz 0) 1 fun h => absurd h (by simp)
  -- the integrands
  have j1 : ∀ i j, IntegrableOn (fun z => fderiv ℝ (fun z => h z * b j z) z
      (EuclideanSpace.single i 1)) {z | 0 < z 0} ν := fun i j =>
    integrableOn_halfPlane hc inter_subset_right
      (((ha j).continuousOn_fderivWithin hHu le_rfl).clm_apply continuousOn_const)
      (fun z _ hz => by
        rw [fderiv_of_notMem_tsupport ℝ fun hz' => hz (tsupport_mul_subset_left hz'), zero_apply])
      fun z _ hz => by rw [fderivWithin_of_mem_nhds (hn z hz)]
  have j2 : ∀ i j, IntegrableOn (fun z => fderiv ℝ h z (EuclideanSpace.single i 1) *
      smallForm K K' F F' j z) {z | 0 < z 0} ν := fun i j =>
    integrableOn_halfPlane (G := fun z => fderiv ℝ h z (EuclideanSpace.single i 1) * b j z) hc hsN
      (((hh.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
        (hb1 j).continuousOn) (fun z _ hz => by
          rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply, zero_mul]) fun z hz h0 => by
        rw [hb j z (hs ⟨hz, h0.le⟩) h0]
  have key : ∀ z ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0},
      h z * (jacobian K F z - jacobian K' F' z) =
        (fderiv ℝ h z (EuclideanSpace.single 0 1) * smallForm K K' F F' 1 z -
          fderiv ℝ h z (EuclideanSpace.single 1 1) * smallForm K K' F F' 0 z) -
        (fderiv ℝ (fun z => h z * b 1 z) z (EuclideanSpace.single 0 1) -
          fderiv ℝ (fun z => h z * b 0 z) z (EuclideanSpace.single 1 1)) := fun z h0 => by
    have h0' : 0 < z 0 := h0
    by_cases hz : z ∈ tsupport h
    · have hzO := hs ⟨hz, h0'.le⟩
      have h1 : ∀ j, (fun z => h z * b j z) =ᶠ[𝓝 z] fun z => h z * smallForm K K' F F' j z :=
        fun j => by
          filter_upwards [hO.mem_nhds hzO, isOpen_halfPlane.mem_nhds h0] with y hy hy0
          rw [hb j y hy hy0]
      rw [(h1 0).fderiv_eq, (h1 1).fderiv_eq, fderiv_smallForm (hK.contDiffAt (hNo z hzO h0'))
        (hK'.contDiffAt (hNo z hzO h0')) (hF.contDiffAt (hNo z hzO h0'))
        (hF'.contDiffAt (hNo z hzO h0')) (hh.differentiable (by simp) z)]
      ring
    · rw [fderiv_of_notMem_tsupport ℝ hz, fderiv_of_notMem_tsupport ℝ fun hz' => hz
        (tsupport_mul_subset_left hz'), fderiv_of_notMem_tsupport ℝ fun hz' => hz
        (tsupport_mul_subset_left hz'), image_eq_zero_of_notMem_tsupport hz]
      simp
  have j3 : IntegrableOn (fun z => fderiv ℝ h z (EuclideanSpace.single 0 1) *
    smallForm K K' F F' 1 z - fderiv ℝ h z (EuclideanSpace.single 1 1) *
      smallForm K K' F F' 0 z) {z | 0 < z 0} ν := (j2 0 1).sub (j2 1 0)
  have j4 : IntegrableOn (fun z => fderiv ℝ (fun z => h z * b 1 z) z (EuclideanSpace.single 0 1) -
    fderiv ℝ (fun z => h z * b 0 z) z (EuclideanSpace.single 1 1)) {z | 0 < z 0} ν :=
      (j1 0 1).sub (j1 1 0)
  refine ⟨(j3.sub j4).congr_fun (fun z hz => (key z hz).symm) isOpen_halfPlane.measurableSet, ?_⟩
  rw [setIntegral_congr_fun isOpen_halfPlane.measurableSet key, integral_sub j3 j4,
    integral_sub (j1 0 1) (j1 1 0), i1, i0, sub_zero, sub_zero]

/-- **The difference of two Jacobians**: the integral with a fixed weight is small if the functions
are close and their energy is bounded. -/
theorem abs_setIntegral_sub_jacobian_le (hO : IsOpen O)
    (hK : ContDiffOn ℝ 2 K ({z | 0 ≤ z 0} ∩ O)) (hK' : ContDiffOn ℝ 2 K' ({z | 0 ≤ z 0} ∩ O))
    (hF : ContDiffOn ℝ 2 F ({z | 0 ≤ z 0} ∩ O)) (hF' : ContDiffOn ℝ 2 F' ({z | 0 ≤ z 0} ∩ O))
    (hK0 : ∀ z ∈ O, z 0 = 0 → K z = 0) (hK0' : ∀ z ∈ O, z 0 = 0 → K' z = 0)
    (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) (hs : tsupport h ∩ {z | 0 ≤ z 0} ⊆ O)
    {M ε δ : ℝ} (hδ : 0 < δ) (hM : ∀ z (j : Fin 2), |fderiv ℝ h z (EuclideanSpace.single j 1)| ≤ M)
    (hε : ∀ z ∈ tsupport h, 0 < z 0 → ‖F z - F' z‖ ≤ ε ∧ ‖K z - K' z‖ ≤ ε)
    {e : EuclideanSpace ℝ (Fin 2) → ℝ} (he : IntegrableOn e (tsupport h ∩ {z | 0 < z 0}) ν)
    (hle : ∀ z ∈ tsupport h, 0 < z 0 → ‖fderiv ℝ F z (EuclideanSpace.single 0 1)‖ ^ 2 +
      ‖fderiv ℝ F z (EuclideanSpace.single 1 1)‖ ^ 2 +
      (‖fderiv ℝ K' z (EuclideanSpace.single 0 1)‖ ^ 2 +
        ‖fderiv ℝ K' z (EuclideanSpace.single 1 1)‖ ^ 2) ≤ e z) :
    |∫ z in {z | 0 < z 0}, h z * (jacobian K F z - jacobian K' F' z) ∂ν| ≤
      M * ε * (4 / δ * ν.real (tsupport h ∩ {z | 0 < z 0}) +
        δ * ∫ z in tsupport h ∩ {z | 0 < z 0}, e z ∂ν) := by
  have hfin : ν (tsupport h ∩ {z | 0 < z 0}) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hc.measure_lt_top).ne
  have h0 : ∀ z ∈ {z | 0 < z 0} \ (tsupport h ∩ {z | 0 < z 0}),
      fderiv ℝ h z (EuclideanSpace.single 0 1) * smallForm K K' F F' 1 z -
        fderiv ℝ h z (EuclideanSpace.single 1 1) * smallForm K K' F F' 0 z = 0 := fun z hz => by
    have hz' : z ∉ tsupport h := fun h => hz.2 ⟨h, hz.1⟩
    rw [fderiv_of_notMem_tsupport ℝ hz', zero_apply, zero_apply, zero_mul, zero_mul, sub_zero]
  rw [(setIntegral_sub_jacobian hO hK hK' hF hF' hK0 hK0' hh hc hs).2,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_halfPlane.measurableSet
      inter_subset_right h0]
  have hk : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => 4 / δ)
    (tsupport h ∩ {z | 0 < z 0}) ν := integrableOn_const hfin
  have h1 : IntegrableOn (fun z => M * ε * (4 / δ + δ * e z)) (tsupport h ∩ {z | 0 < z 0}) ν :=
    (hk.add (he.const_mul δ)).const_mul (M * ε)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h1 ?_).trans_eq ?_
  · refine (ae_restrict_iff' ((isClosed_tsupport h).measurableSet.inter
      isOpen_halfPlane.measurableSet)).2 (.of_forall fun z hz => ?_)
    obtain ⟨h2, h3⟩ := hε z hz.1 hz.2
    have h4 : 0 ≤ M := (abs_nonneg _).trans (hM z 0)
    have h5 : 0 ≤ ε := (norm_nonneg _).trans h2
    have h6 (j : Fin 2) : |smallForm K K' F F' j z| ≤ ε *
        (‖fderiv ℝ F z (EuclideanSpace.single j 1)‖ +
          ‖fderiv ℝ K' z (EuclideanSpace.single j 1)‖) := by
      refine (abs_sub _ _).trans ?_
      rw [mul_add]
      refine add_le_add (((K z - K' z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (((fderiv ℝ K' z _).le_opNorm _).trans ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have h7 (x : ℝ) : x ≤ 1 / δ + δ * x ^ 2 := by
      rw [div_add' _ _ _ hδ.ne', le_div_iff₀ hδ]
      nlinarith [sq_nonneg (δ * x - 1 / 2)]
    have h8 : 0 ≤ M * ε := mul_nonneg h4 h5
    calc _ ≤ |fderiv ℝ h z (EuclideanSpace.single 0 1) * smallForm K K' F F' 1 z| +
          |fderiv ℝ h z (EuclideanSpace.single 1 1) * smallForm K K' F F' 0 z| := abs_sub _ _
      _ ≤ M * (ε * (‖fderiv ℝ F z (EuclideanSpace.single 1 1)‖ +
            ‖fderiv ℝ K' z (EuclideanSpace.single 1 1)‖)) +
          M * (ε * (‖fderiv ℝ F z (EuclideanSpace.single 0 1)‖ +
            ‖fderiv ℝ K' z (EuclideanSpace.single 0 1)‖)) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hM z 0) (h6 1) (abs_nonneg _) h4)
          (mul_le_mul (hM z 1) (h6 0) (abs_nonneg _) h4)
      _ = M * ε * (‖fderiv ℝ F z (EuclideanSpace.single 1 1)‖ +
            ‖fderiv ℝ K' z (EuclideanSpace.single 1 1)‖ +
            ‖fderiv ℝ F z (EuclideanSpace.single 0 1)‖ +
            ‖fderiv ℝ K' z (EuclideanSpace.single 0 1)‖) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ h8
        have h9 := mul_le_mul_of_nonneg_left (hle z hz.1 hz.2) hδ.le
        have h10 : 4 / δ = 1 / δ + 1 / δ + 1 / δ + 1 / δ := by ring
        linarith [h7 ‖fderiv ℝ F z (EuclideanSpace.single 1 1)‖,
          h7 ‖fderiv ℝ K' z (EuclideanSpace.single 1 1)‖,
          h7 ‖fderiv ℝ F z (EuclideanSpace.single 0 1)‖,
          h7 ‖fderiv ℝ K' z (EuclideanSpace.single 0 1)‖]
  · rw [integral_const_mul, integral_add hk (he.const_mul δ), integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_comm (4 / δ)]

end

end BareCurves
