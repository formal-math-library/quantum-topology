/-
The coordinates of an end of a curve in two parametrisations.
-/
import Canon.Lemmas.FloerApplications.Taubes.Signs.Labels
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions

/-!
# The coordinates of an end in two parametrisations

In two parametrisations of a curve the coordinates of an end differ by a holomorphic function of the
point that converges at the puncture.  So the differentials of the coordinates are the same in the
limit, and functions on the cylinder that are read in the two coordinates come close.

## Main results

* `FarFloer.Taubes.tendsto_sub_of_periodic`: functions on the cylinder.
* `FarFloer.Taubes.exists_endCoordinateDeriv_comp`: the differentials.
* `FarFloer.Taubes.tendsto_endCoordinate_symm`: points of an end.
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

section Cylinder

variable {W ι : Type*} [NormedAddCommGroup W] {F : ℂ → W} {D : ℝ}

private theorem sub_floor_mem {ζ : ℂ} (h : |ζ.re| ≤ D) :
    ζ - ⌊ζ.im⌋ * I ∈ Icc (-D) D ×ℂ Icc 0 1 := by
  refine mem_reProdIm.2 ⟨by simpa using abs_le.1 h, ?_⟩
  simpa using (Int.fract_lt_one ζ.im).le

/-- Functions on the cylinder with compact support are bounded. -/
theorem exists_norm_le_of_periodic (hF : Continuous F) (hp : Function.Periodic F I)
    (hD : ∀ ζ : ℂ, D < |ζ.re| → F ζ = 0) : ∃ C, 0 ≤ C ∧ ∀ ζ, ‖F ζ‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -D) (b := D)).reProdIm (isCompact_Icc (a := 0) (b := 1))
    |>.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨|C|, abs_nonneg C, fun ζ => ?_⟩
  rcases le_or_gt |ζ.re| D with h | h
  · have h1 := hC _ (sub_floor_mem h)
    rw [hp.sub_int_mul_eq] at h1
    exact h1.trans (le_abs_self C)
  · rw [hD ζ h, norm_zero]
    exact abs_nonneg C

/-- Functions on the cylinder with compact support are uniformly continuous. -/
theorem tendsto_sub_of_periodic (hF : Continuous F) (hp : Function.Periodic F I)
    (hD : ∀ ζ : ℂ, D < |ζ.re| → F ζ = 0) {l : Filter ι} {A B : ι → ℂ}
    (h : Tendsto (fun i => exp (2 * Real.pi * (A i - B i))) l (𝓝 1)) :
    Tendsto (fun i => F (A i) - F (B i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_uniformity_dist.1
    (((isCompact_Icc (a := -D) (b := D)).reProdIm (isCompact_Icc (a := 0) (b := 1))
      ).uniformContinuousAt_of_continuousAt F (fun ζ _ => hF.continuousAt)
        (Metric.dist_mem_uniformity hε))
  have h2 (a b : ℂ) (ha : |a.re| ≤ D) (hab : dist a b < δ) : dist (F a) (F b) < ε := by
    have h3 := h1 (a := a - ⌊a.im⌋ * I) (b := b - ⌊a.im⌋ * I) (by rwa [dist_sub_right])
      (sub_floor_mem ha)
    rwa [hp.sub_int_mul_eq, hp.sub_int_mul_eq] at h3
  have h3 := (continuousAt_clog one_mem_slitPlane).tendsto.comp h
  have h4 := h3.div_const (2 * Real.pi : ℂ)
  rw [log_one, zero_div] at h4
  filter_upwards [Metric.tendsto_nhds.1 h4 δ hδ] with i hi
  rw [dist_zero_right] at hi
  obtain ⟨n, hn⟩ := log_exp_exists (2 * Real.pi * (A i - B i))
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp
  have h5 : B i + log (exp (2 * Real.pi * (A i - B i))) / (2 * Real.pi) = A i + n * I := by
    rw [hn]
    field_simp
    ring
  have h6 : F (A i) = F (A i + n * I) := (hp.int_mul n (A i)).symm
  have h7 : dist (A i + n * I) (B i) < δ := by
    rwa [← h5, dist_eq_norm, add_sub_cancel_left]
  rw [dist_zero_right, ← dist_eq_norm, h6]
  rcases le_or_gt |(A i + n * I).re| D with h8 | h8
  · exact h2 _ _ h8 h7
  · rcases le_or_gt |(B i).re| D with h9 | h9
    · rw [dist_comm]
      exact h2 _ _ h9 (by rwa [dist_comm])
    · rwa [hD _ h8, hD _ h9, dist_self]

end Cylinder

variable {M : Type u} {v v' : Parametrisation M} {f : v.Domain ≃ₜ v'.Domain}

/-- **The differentials of the coordinates** of an end in two parametrisations. -/
theorem exists_endCoordinateDeriv_comp [IsManifold 𝓘(ℂ) ω v.Domain] [IsManifold 𝓘(ℂ) ω v'.Domain]
    (h : IsReparametrisation v v' f) (p : v.Domain) (s : ℤˣ) :
    ∃ R : v.Domain → ℂ, Tendsto R (𝓝[≠] p) (𝓝 1) ∧ ∀ᶠ z in 𝓝[≠] p,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ R z ∧ ∀ a : ℂ, endCoordinateDeriv v' (f p) s (f z)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) a) =
          R z * endCoordinateDeriv v p s z a := by
  let χ := chartAt ℂ p
  let χ' := chartAt ℂ (f p)
  let G (w : ℂ) : ℂ := χ' (f (χ.symm w))
  let U : Set ℂ := χ.target ∩ (fun w => f (χ.symm w)) ⁻¹' χ'.source
  have hc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun w => f (χ.symm w)) χ.target :=
    h.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℂ)))
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage χ.open_target χ'.open_source
  have hG : ContDiffOn ℂ ω G U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℂ)) (x := f p)).comp (hc.mono fun w hw => hw.1) fun w hw => hw.2)
  have hpU : χ p ∈ U := ⟨mem_chart_target ℂ p, by
    rw [mem_preimage, χ.left_inv (mem_chart_source ℂ p)]
    exact mem_chart_source ℂ (f p)⟩
  have hs : ∀ᶠ z in 𝓝[≠] p, z ∈ χ.source :=
    nhdsWithin_le_nhds (χ.open_source.mem_nhds (mem_chart_source ℂ p))
  have hχ : Tendsto χ (𝓝[≠] p) (𝓝[≠] (χ p)) := tendsto_nhdsWithin_iff.2
    ⟨(χ.continuousAt (mem_chart_source ℂ p)).tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [hs, self_mem_nhdsWithin] with z hz hzp
      exact fun e => hzp (χ.injOn hz (mem_chart_source ℂ p) e)⟩
  have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt G (deriv G w) w :=
    ((hG.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).hasDerivAt
  have hG' : ContDiffOn ℂ ω (deriv G) U := hG.deriv_of_isOpen hU le_top
  have h0 : deriv G (χ p) ≠ 0 := by
    obtain ⟨a, ha, -, h1⟩ := exists_hasMFDerivAt_symm h.contMDiff h.contMDiff_symm (f p)
    rw [f.symm_apply_apply] at h1
    have h2 : HasFDerivAt G (a⁻¹ • ContinuousLinearMap.id ℂ ℂ) (χ p) :=
      h1.2.hasFDerivAt (by simp)
    have h3 : HasDerivAt G a⁻¹ (χ p) := by simpa using h2.hasDerivAt
    rw [h3.deriv]
    exact inv_ne_zero ha
  have h1 := (hd _ hpU).tendsto_slope.comp hχ
  have h2 : Tendsto (fun z => deriv G (χ z)) (𝓝[≠] p) (𝓝 (deriv G (χ p))) :=
    (hG'.continuousOn.continuousAt (hU.mem_nhds hpU)).tendsto.comp
      (hχ.mono_right nhdsWithin_le_nhds)
  let r (w : ℂ) : ℂ := deriv G w / ((G w - G (χ p)) / (w - χ p))
  refine ⟨fun z => r (χ z), ?_, ?_⟩
  · have h3 := h2.div h1 h0
    rw [div_self h0] at h3
    exact h3.congr fun z => by simp only [r, Function.comp_apply, slope_def_field, Pi.div_apply]
  · filter_upwards [hs, h1.eventually_ne h0, (hχ.mono_right nhdsWithin_le_nhds).eventually
      (hU.mem_nhds hpU)] with z hz hne hzU
    rw [Function.comp_apply, slope_def_field, div_ne_zero_iff] at hne
    have hwp : χ z ≠ χ p := fun e => hne.2 (sub_eq_zero.2 e)
    refine ⟨?_, fun a => ?_⟩
    · have h3 : ContDiffAt ℂ ω r (χ z) := ((hG'.contDiffAt (hU.mem_nhds hzU)).div
        (((hG.contDiffAt (hU.mem_nhds hzU)).sub contDiffAt_const).div
          (contDiffAt_id.sub contDiffAt_const) hne.2) (div_ne_zero hne.1 hne.2))
      exact ((h3.restrict_scalars ℝ).of_le le_top).contMDiffAt.comp z
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz)
    · have h3 := (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ p) hz).hasMFDerivAt
      have h4 := ((contMDiff_of_holomorphic h.contMDiff z).mdifferentiableAt
        (by simp)).hasMFDerivAt
      have h5 : f z ∈ χ'.source := by
        have h5 := hzU.2
        rwa [mem_preimage, χ.left_inv hz] at h5
      have h6 := (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ (f p)) h5).hasMFDerivAt
      have h7 := hasMFDerivAt_unique (h6.comp z h4)
        (((hd _ hzU).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp z h3
          |>.congr_of_eventuallyEq ?_)
      · let E : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ z
        let E' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ' (f z)
        let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
        have h8 : E' (L a) = E a * deriv G (χ z) := DFunLike.congr_fun h7 a
        have h9 : χ' (f z) = G (χ z) := by simp only [G, χ.left_inv hz]
        have h10 : χ' (f p) = G (χ p) := by simp only [G, χ.left_inv (mem_chart_source ℂ p)]
        change -(((s : ℤ) : ℂ) / (2 * Real.pi)) * (χ' (f z) - χ' (f p))⁻¹ * E' (L a) =
          r (χ z) * (-(((s : ℤ) : ℂ) / (2 * Real.pi)) * (χ z - χ p)⁻¹ * E a)
        rw [h8, h9, h10]
        simp only [r]
        have := hne.1
        have := hne.2
        field_simp
      · filter_upwards [χ.open_source.mem_nhds hz] with y hy
        exact congrArg (fun w => χ' (f w)) (χ.left_inv hy).symm

/-- **Points in an end** in two parametrisations. -/
theorem tendsto_endCoordinate_symm {p : v.Domain} {s : ℤˣ} {c θ : ℝ}
    (hA : Tendsto (fun z => exp (2 * Real.pi * (endCoordinate v' (f p) s (f z) -
      endCoordinate v p s z))) (𝓝[≠] p) (𝓝 (exp (2 * Real.pi * (c + θ * I))))) {κ : Type*}
    {l : Filter κ} {t x : κ → ℝ} (hx : Tendsto (fun y => (s : ℤ) * x y) l atTop)
    (ht : Tendsto (fun y => t y - x y) l (𝓝 c)) (a b : ℝ) {z : κ → v.Domain}
    (hz : ∀ y, z y = f.symm (endMap v' (f p) s ((a + t y : ℝ) + b * I))) :
    Tendsto z l (𝓝[≠] p) ∧
      Tendsto (fun y => exp (2 * Real.pi * (endCoordinate v p s (z y) - x y))) l
        (𝓝 (exp (2 * Real.pi * (a + (b - θ : ℝ) * I)))) := by
  have h1 : Tendsto (fun y => (s : ℤ) * (a + t y)) l atTop := by
    refine (hx.atTop_add ((ht.const_add a).const_mul ((s : ℤ) : ℝ))).congr fun y => ?_
    ring
  have h2 {P : v'.Domain → Prop} (hP : ∀ᶠ w in 𝓝[≠] (f p), P w) : ∀ᶠ y in l,
      chartAt ℂ (f p) (f p) + exp (-(2 * Real.pi * (s : ℤ) * ((a + t y : ℝ) + b * I))) ∈
        (chartAt ℂ (f p)).target ∧ P (endMap v' (f p) s ((a + t y : ℝ) + b * I)) := by
    obtain ⟨R, hR⟩ := exists_endMap s hP
    filter_upwards [h1.eventually_gt_atTop R] with y hy
    obtain ⟨h3, -, h4⟩ := hR ((a + t y : ℝ) + b * I) (by simpa using hy)
    exact ⟨h3, h4⟩
  have h3 : Tendsto z l (𝓝[≠] p) := by
    have h3 := (f.symm.map_punctured_nhds_eq (f p)).le
    rw [f.symm_apply_apply] at h3
    exact fun U hU => (h2 (h3 hU)).mono fun y hy => by
      rw [hz]
      exact hy.2
  refine ⟨h3, ?_⟩
  have h4 : Continuous fun r : ℝ => exp (2 * Real.pi * (a + r + b * I)) := by fun_prop
  have h5 := ((h4.tendsto c).comp ht).div (hA.comp h3) (exp_ne_zero _)
  rw [← exp_sub] at h5
  convert h5.congr' ?_ using 2
  · congr 1
    push_cast
    ring
  · filter_upwards [h2 (.of_forall fun _ => trivial)] with y hy
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap hy.1
    have h6 : f (z y) = endMap v' (f p) s ((a + t y : ℝ) + b * I) := by
      rw [hz, f.apply_symm_apply]
    simp only [Function.comp_apply, Pi.div_apply, h6, hn]
    rw [← exp_sub, exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩

end FarFloer.Taubes
