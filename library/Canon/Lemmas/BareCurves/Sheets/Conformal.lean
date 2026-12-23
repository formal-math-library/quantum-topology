/-
Maps of Riemann surfaces that preserve Green's functions.
-/
import Canon.Lemmas.BareCurves.HolomorphicParts
import Canon.Lemmas.BareCurves.HolomorphicSmooth
import Canon.Lemmas.BareCurves.Sheets.Kernel
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.ImageSlices
import Canon.Lemmas.FurtherProofs.SkeinCount.Unbordered

/-!
# Maps that preserve Green's functions

Green's function of a window is minus the logarithm of the distance from the pole, up to a function
with a limit.  So a map that preserves Green's function near the pole scales small distances there
by a number, and is conformal at the pole if it preserves the orientation.

## Main results

* `BareCurves.Sheets.exists_tendsto_of_isSubmeanAt`: isolated singularities of bounded harmonic
  functions.
* `BareCurves.Sheets.IsGreen.exists_tendsto`: Green's function near its pole.
* `BareCurves.Sheets.isHolomorphic_of_isDisc`: continuous maps that are holomorphic but at isolated
  points.
* `BareCurves.Sheets.exists_isBiholomorphism_of_green`: homeomorphisms that preserve Green's
  functions.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set SkeinCount Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

section Plane

variable {h : ℂ → ℝ} {r : ℝ}

/-- **The maximum principle** for bounded functions on a disc without its centre. -/
theorem le_zero_of_isSubmeanAt_ne (hc : ContinuousOn h (closedBall 0 r \ {0}))
    (h0 : ∀ y ∈ sphere (0 : ℂ) r, h y ≤ 0) (hs : ∀ y ∈ ball (0 : ℂ) r, y ≠ 0 → IsSubmeanAt h y)
    (hb : ∃ c, ∀ᶠ y in 𝓝[≠] (0 : ℂ), h y ≤ c) {z : ℂ} (hz : z ∈ closedBall 0 r) (hz0 : z ≠ 0) :
    h z ≤ 0 := by
  have hlog {y : ℂ} (hy : y ≠ 0) : ContinuousAt (fun y : ℂ => Real.log ‖y‖) y :=
    continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hy)
  have key (ε : ℝ) (hε : 0 < ε) : h z + ε * (Real.log ‖z‖ - Real.log r) ≤ 0 := by
    refine le_zero_of_isSubmeanAt_off (z₀ := 0)
      (w := fun y => h y + ε * (Real.log ‖y‖ - Real.log r)) (hc.add (continuousOn_const.mul
        (ContinuousOn.sub (fun y hy => (hlog hy.2).continuousWithinAt) continuousOn_const)))
      (fun y hy _ => ?_) ?_ (fun y hy hy0 _ => ?_) hz hz0
    · rw [mem_sphere_zero_iff_norm.1 hy, sub_self, mul_zero, add_zero]
      exact h0 y hy
    · obtain ⟨c, hc'⟩ := hb
      have h2 : Tendsto (fun y : ℂ => ε * Real.log ‖y‖) (𝓝[≠] 0) atBot :=
        Tendsto.const_mul_atBot hε (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
      filter_upwards [hc', h2.eventually_le_atBot (ε * Real.log r - c)] with y h3 h4
      linarith
    · have h3 : ball (0 : ℂ) r \ {0} ∈ 𝓝 y :=
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hy0⟩
      have h4 : ∀ᶠ x in 𝓝 y, ContinuousAt h x := by
        filter_upwards [eventually_mem_nhds_iff.2 h3] with x hx
        exact hc.continuousAt (mem_of_superset hx (sdiff_subset_sdiff_left ball_subset_closedBall))
      have h5 : ∀ᶠ x in 𝓝 y, ContinuousAt (fun x : ℂ => ε * Real.log ‖x - 0‖) x := by
        filter_upwards [h3] with x hx
        simp only [sub_zero]
        exact continuousAt_const.mul (hlog hx.2)
      refine (((hs y hy hy0).add (isSubmeanAt_log ε hy0) h4 h5).add
        (isSubmeanAt_const (-(ε * Real.log r))) ((h4.and h5).mono fun x hx => hx.1.add hx.2)
          (.of_forall fun x => continuousAt_const)).congr (.of_forall fun x => ?_)
      simp only [Pi.add_apply, sub_zero]
      ring
  have h1 : Tendsto (fun ε : ℝ => h z + ε * (Real.log ‖z‖ - Real.log r)) (𝓝[>] 0) (𝓝 (h z)) := by
    have : Continuous fun ε : ℝ => h z + ε * (Real.log ‖z‖ - Real.log r) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono key)

/-- **Removable singularities**: a bounded harmonic function on a disc without its centre has a
limit there. -/
theorem exists_tendsto_of_isSubmeanAt (hr : 0 < r) (hc : ContinuousOn h (closedBall 0 r \ {0}))
    (hs : ∀ y ∈ ball (0 : ℂ) r, y ≠ 0 → IsSubmeanAt h y ∧ IsSubmeanAt (fun x => -h x) y)
    (hb : ∃ c, ∀ᶠ y in 𝓝[≠] (0 : ℂ), |h y| ≤ c) : ∃ c, Tendsto h (𝓝[≠] 0) (𝓝 c) := by
  have hφ : ContinuousOn h (sphere 0 r) := hc.mono fun y hy =>
    ⟨sphere_subset_closedBall hy, ne_of_mem_sphere hy hr.ne'⟩
  obtain ⟨F, hF, hF'⟩ := exists_analyticOnNhd_poisson hφ
  have hP := continuousOn_poisson hφ
  have h0 := hP.continuousAt (closedBall_mem_nhds 0 hr)
  obtain ⟨c, hc'⟩ := hb
  have hbound : ∀ᶠ y in 𝓝[≠] (0 : ℂ), |h y - poisson h r y| ≤ c + (|poisson h r 0| + 1) := by
    filter_upwards [hc', nhdsWithin_le_nhds (h0.abs.eventually_lt continuousAt_const
      (lt_add_one |poisson h r 0|))] with y h1 h2
    exact (abs_sub _ _).trans (add_le_add h1 h2.le)
  have hnear {y : ℂ} (hy : y ∈ ball (0 : ℂ) r) (hy0 : y ≠ 0) :
      (∀ᶠ x in 𝓝 y, ContinuousAt h x) ∧ ∀ᶠ x in 𝓝 y, ContinuousAt (poisson h r) x := by
    have h3 : ball (0 : ℂ) r \ {0} ∈ 𝓝 y :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hy0⟩
    refine ⟨?_, ?_⟩ <;> filter_upwards [eventually_mem_nhds_iff.2 h3] with x hx
    · exact hc.continuousAt (mem_of_superset hx (sdiff_subset_sdiff_left ball_subset_closedBall))
    · exact hP.continuousAt (mem_of_superset hx (sdiff_subset.trans ball_subset_closedBall))
  have hre {y : ℂ} (hy : y ∈ ball (0 : ℂ) r) : (fun x => (F x).re) =ᶠ[𝓝 y] poisson h r := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx using (hF' x hx).symm
  refine ⟨poisson h r 0, (h0.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 hr)] with z
    hz0 hz
  refine le_antisymm (sub_nonpos.1 ?_) (sub_nonpos.1 ?_)
  · refine le_zero_of_isSubmeanAt_ne (h := fun y => poisson h r y - h y)
      ((hP.mono sdiff_subset).sub hc) (fun y hy => ?_) (fun y hy hy0 => ?_)
      ⟨_, hbound.mono fun y hy => (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hy)⟩ hz hz0
    · rw [poisson_of_mem_sphere hy, sub_self]
    · refine (((isSubmeanAt_re (hF y hy)).congr (hre hy)).add (hs y hy hy0).2 (hnear hy hy0).2
        ((hnear hy hy0).1.mono fun x hx => hx.neg)).congr (.of_forall fun x => ?_)
      exact (sub_eq_add_neg _ _).symm
  · refine le_zero_of_isSubmeanAt_ne (h := fun y => h y - poisson h r y)
      (hc.sub (hP.mono sdiff_subset)) (fun y hy => ?_) (fun y hy hy0 => ?_)
      ⟨_, hbound.mono fun y hy => (le_abs_self _).trans hy⟩ hz hz0
    · rw [poisson_of_mem_sphere hy, sub_self]
    · refine ((hs y hy hy0).1.add ((isSubmeanAt_re (hF y hy).neg).congr ((hre hy).mono
        fun x hx => ?_)) (hnear hy hy0).1 ((hnear hy hy0).2.mono fun x hx => hx.neg)).congr
        (.of_forall fun x => ?_)
      · exact congrArg Neg.neg hx
      · exact (sub_eq_add_neg _ _).symm

/-- Two functions with logarithmic poles that agree along a map: it scales small distances. -/
theorem exists_tendsto_norm_div {u u' : ℂ → ℝ} {τ : ℂ → ℂ}
    (h : ∃ c, Tendsto (fun z => u z + Real.log ‖z‖) (𝓝[≠] 0) (𝓝 c))
    (h' : ∃ c, Tendsto (fun z => u' z + Real.log ‖z‖) (𝓝[≠] 0) (𝓝 c))
    (hτ : Tendsto τ (𝓝[≠] 0) (𝓝[≠] 0)) (he : ∀ᶠ z in 𝓝[≠] 0, u z = u' (τ z)) :
    ∃ l, Tendsto (fun z => ‖τ z‖ / ‖z‖) (𝓝[≠] 0) (𝓝 l) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨_, ((Real.continuous_exp.tendsto _).comp ((hc'.comp hτ).sub hc)).congr' ?_⟩
  filter_upwards [he, self_mem_nhdsWithin, hτ.eventually eventually_mem_nhdsWithin] with z h1 h2 h3
  have h4 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h2
  have h5 : ‖τ z‖ ≠ 0 := norm_ne_zero_iff.2 h3
  simp only [Function.comp_apply, h1, add_sub_add_left_eq_sub]
  rw [← Real.log_div h5 h4, Real.exp_log (by positivity)]

/-- The derivative of a map that scales small distances scales all lengths. -/
theorem norm_apply_of_tendsto {τ : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} {l : ℝ} (hτ : HasFDerivAt τ D 0)
    (h0 : τ 0 = 0) (h : Tendsto (fun z => ‖τ z‖ / ‖z‖) (𝓝[≠] 0) (𝓝 l)) (v : ℂ) :
    ‖D v‖ = l * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h1 : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
      smul_ne_zero ht hv⟩
    have : Continuous fun t : ℝ => t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := ((hasLineDerivAt_iff_tendsto_slope_zero.1 (hτ.hasLineDerivAt v)).norm)
  refine tendsto_nhds_unique h2 (((h.comp h1).mul_const ‖v‖).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : |t| ≠ 0 := abs_ne_zero.2 ht
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp only [Function.comp_apply, zero_add, h0, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs]
  field_simp

/-- A linear map of the plane that scales all lengths and preserves the orientation is complex
linear. -/
theorem apply_turn_of_norm {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {l : ℝ}
    (h : ∀ v, ‖planeEquiv (L v)‖ = l * ‖planeEquiv v‖) (hL : 0 < L.det)
    (v : EuclideanSpace ℝ (Fin 2)) : L (turn v) = turn (L v) := by
  have h1 (v : EuclideanSpace ℝ (Fin 2)) :
      L v 0 ^ 2 + L v 1 ^ 2 = l ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    have hn (v : EuclideanSpace ℝ (Fin 2)) : ‖planeEquiv v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, planeEquiv_apply]
      simp
      ring
    rw [← hn, h, mul_pow, hn]
  have h2 := h1 (EuclideanSpace.single 0 1)
  have h3 := h1 (EuclideanSpace.single 1 1)
  have h4 := h1 (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have hv' : turn v =
      v 1 • EuclideanSpace.single 0 (1 : ℝ) - v 0 • EuclideanSpace.single 1 (1 : ℝ) := by
    simp [turn]
  rw [FurtherProofs.OoguriVafa.det_eq] at hL
  have hLv : L v = v 0 • L (EuclideanSpace.single 0 1) + v 1 • L (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  rw [hLv, hv', map_sub, map_smul, map_smul]
  rw [map_add] at h4
  set a := L (EuclideanSpace.single 0 1)
  set b := L (EuclideanSpace.single 1 1)
  simp only [PiLp.add_apply, PiLp.single_apply, ite_true, one_ne_zero, zero_ne_one, ite_false]
    at h2 h3 h4
  have h5 : a 0 * b 0 + a 1 * b 1 = 0 := by linear_combination (h4 - h2 - h3) / 2
  have h6 : a 0 * b 1 - b 0 * a 1 = l ^ 2 := (sq_eq_sq₀ hL.le (sq_nonneg l)).1 <| by
    linear_combination (b 0 ^ 2 + b 1 ^ 2) * h2 + l ^ 2 * h3 - (a 0 * b 0 + a 1 * b 1) * h5
  have h7 : (a 0 - b 1) ^ 2 + (a 1 + b 0) ^ 2 = 0 := by linear_combination h2 + h3 - 2 * h6
  obtain ⟨h8, h9⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h7
  replace h8 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8)
  replace h9 := eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 h9)
  ext i
  fin_cases i <;> simp [turn, h8, h9] <;> ring

end Plane

section Green

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {A V : S → ℝ} {γ : ℂ → S}

/-- **Green's function near its pole** is minus the logarithm, up to a function with a limit. -/
theorem IsGreen.exists_tendsto (hV : IsGreen A (γ 0) V) (hA : Continuous A) (hA0 : A (γ 0) < 0)
    (hγ : IsDisc γ) : ∃ c, Tendsto (fun z => V (γ z) + Real.log ‖z‖) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨c, hc⟩ := hV.pole γ hγ rfl
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 1 < V (γ z) := by
    filter_upwards [hc, (Real.tendsto_log_nhdsGT_zero.comp
      tendsto_norm_nhdsNE_zero).eventually_lt_atBot (-c - 1)] with z h2 h3
    have h4 : Real.log ‖z‖ < -c - 1 := h3
    linarith [(abs_le.1 h2).1]
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), A (γ z) < 0 ∧ (z ≠ 0 → 1 < V (γ z)) :=
    (hγ.continuousAt.self_of_nhds.eventually (hA.continuousAt.eventually_lt continuousAt_const
      hA0)).and (eventually_nhdsWithin_iff.1 h1)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨r, hr, hr0, hrε⟩ := (hγ.eventually_isDiscOn.and (Ioo_mem_nhdsGT hε)).exists
  have h0 : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr0.le
  have hoff {y : ℂ} (hy : y ∈ closedBall 0 r) (hy0 : y ≠ 0) : IsGreenAt A V (γ y) :=
    hV.off _ fun h => hy0 (hr.1 hy h0 h)
  have hlog {y : ℂ} (hy : y ≠ 0) : ContinuousAt (fun y : ℂ => Real.log ‖y‖) y :=
    continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hy)
  refine exists_tendsto_of_isSubmeanAt hr0 ((hV.continuousOn_comp hr h0 rfl).add fun y hy =>
    (hlog hy.2).continuousWithinAt) (fun y hy hy0 => ?_) ⟨c, hc⟩
  have hy' := ball_subset_closedBall hy
  have h4 : ball (0 : ℂ) r \ {0} ∈ 𝓝 y :=
    (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hy0⟩
  have h5 : ∀ᶠ x in 𝓝 y, ContinuousAt (V ∘ γ) x ∧ ContinuousAt (fun y : ℂ => Real.log ‖y‖) x := by
    filter_upwards [h4] with x hx
    have hx' := ball_subset_closedBall hx.1
    exact ⟨(hoff hx' hx.2).continuousAt.comp (hr.continuousAt hx'), hlog hx.2⟩
  have h6 := (h3 y (closedBall_subset_ball hrε hy'))
  have h7 (a : ℝ) : IsSubmeanAt (fun y : ℂ => a * Real.log ‖y‖) y := by
    simpa using isSubmeanAt_log (z₀ := 0) a hy0
  constructor
  · refine ((hr.isSubmeanAt hy' ((hoff hy' hy0).isSubAt (h6.2 hy0)).isSubmean).add (h7 1)
      (h5.mono fun x hx => hx.1) (h5.mono fun x hx => continuousAt_const.mul hx.2)).congr
      (.of_forall fun x => ?_)
    simp
  · refine ((hr.isSubmeanAt (s := fun y => -V y) hy' ((hoff hy' hy0).isSubAt_neg
      (by nlinarith [h6.1, h6.2 hy0])).isSubmean).add (h7 (-1))
      (h5.mono fun x hx => hx.1.neg) (h5.mono fun x hx => continuousAt_const.mul hx.2)).congr
      (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Function.comp_apply]
    ring

/-- A coordinate of a surface is one of its double. -/
theorem IsDisc.upper [BorderedRiemannSurface S] (hγ : IsDisc γ) :
    IsDisc (S := Unbordered (Double S)) fun z => Double.upper (γ z) := by
  have h0 := hγ.continuousAt.self_of_nhds
  have h1 := (hγ.analyticAt (chart_mem_atlas _ (γ 0)) (mem_chart_source _ _)).add
    (analyticAt_const (v := Complex.I - toComplex (chartAt (EuclideanHalfSpace 2) (γ 0) (γ 0))))
  refine isDisc_of_analyticAt (e := chartAt _ _) ?_
    (Double.isClosedEmbedding_upper.continuous.continuousAt.comp h0) (chart_mem_atlas _ _)
    (mem_chart_source _ _) (h1.congr ?_)
  · obtain ⟨⟨U, hU, hinj⟩, -⟩ := hγ
    exact ⟨U, hU, fun a ha b hb h => hinj ha hb (Double.isClosedEmbedding_upper.injective h)⟩
  · have h2 := h1.continuousAt.eventually ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds (x := _) (by simp : (0 : ℝ) < _))
    filter_upwards [h2] with z hz
    refine (toComplex_ofComplex (le_of_lt hz)).symm.trans ?_
    set e := chartAt (EuclideanHalfSpace 2) (γ 0)
    show _ = toComplex (ofComplex (Double.coord e (Double.upper (γ z)) +
      (Complex.I - Double.coord e (Double.upper (γ 0)))))
    rw [Double.coord_upper, Double.coord_upper]
    rfl

end Green

section Maps

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {φ : S → T} {p : S}

/-- The derivative of a map of surfaces in the coordinates at an inner point. -/
theorem hasFDerivAt_chartAt (hp : p ∈ (𝓡∂ 2).interior S)
    (h : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p) :
    HasFDerivAt (fun y => toComplex (chartAt (EuclideanHalfSpace 2) (φ p)
        (φ (insideParam (chartAt (EuclideanHalfSpace 2) p)
          (toComplex (chartAt (EuclideanHalfSpace 2) p p) + y)))) -
            toComplex (chartAt (EuclideanHalfSpace 2) (φ p) (φ p)))
      ((planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((surfaceDeriv φ p).comp (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))) 0 := by
  have h1 : HasFDerivAt (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p φ) (surfaceDeriv φ p)
      (extChartAt (𝓡∂ 2) p p) := h.hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hp)
  have h2 : planeEquiv.symm (toComplex (chartAt (EuclideanHalfSpace 2) p p) + 0) =
      extChartAt (𝓡∂ 2) p p := by
    rw [add_zero]
    exact planeEquiv.symm_apply_apply _
  rw [← h2] at h1
  exact (planeEquiv.hasFDerivAt.comp (0 : ℂ) (h1.comp (0 : ℂ) (planeEquiv.symm.hasFDerivAt.comp
    (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add _)))).sub_const _

variable [BorderedRiemannSurface S] [BorderedRiemannSurface T]

/-- A map that preserves Green's function near its pole, and the orientation, is conformal at the
pole. -/
theorem surfaceDeriv_turn_of_green [CompactSpace S] [CompactSpace T] (hφ : Function.Injective φ)
    (hp : p ∈ (𝓡∂ 2).interior S) (hp' : φ p ∈ (𝓡∂ 2).interior T)
    (hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p) (hd' : 0 < (surfaceDeriv φ p).det)
    {A : Unbordered (Double S) → ℝ} {A' : Unbordered (Double T) → ℝ} (hA : IsWindow A)
    (hA' : IsWindow A') (h0 : A (Double.upper p) < -1) (h0' : A' (Double.upper (φ p)) < -1)
    (hg : ∀ᶠ q in 𝓝 p, green A (Double.upper p) (Double.upper q) =
      green A' (Double.upper (φ p)) (Double.upper (φ q))) (a : EuclideanSpace ℝ (Fin 2)) :
    surfaceDeriv φ p (turn a) = turn (surfaceDeriv φ p a) := by
  have hs := mem_chart_source (EuclideanHalfSpace 2) p
  have hs' := mem_chart_source (EuclideanHalfSpace 2) (φ p)
  have hγ := isDisc_insideParam (chart_mem_atlas _ p) hs hp
  have hδ := isDisc_insideParam (chart_mem_atlas _ (φ p)) hs' hp'
  have hτ := hasFDerivAt_chartAt hp hd
  have hγ0 := insideParam_toComplex hs
  have hδ0 := insideParam_toComplex hs'
  set e := chartAt (EuclideanHalfSpace 2) p
  set e' := chartAt (EuclideanHalfSpace 2) (φ p)
  rw [← add_zero (toComplex (e p))] at hγ0
  rw [← add_zero (toComplex (e' (φ p)))] at hδ0
  set γ : ℂ → S := fun y => insideParam e (toComplex (e p) + y) with hγe
  set δ : ℂ → T := fun y => insideParam e' (toComplex (e' (φ p)) + y)
  set τ : ℂ → ℂ := fun y => toComplex (e' (φ (γ y))) - toComplex (e' (φ p)) with hτe
  have hγ0 : γ 0 = p := hγ0
  have hδ0 : δ 0 = φ p := hδ0
  have hτ0 : τ 0 = 0 := by rw [hτe]; simp only [hγ0, sub_self]
  have hγc : Tendsto γ (𝓝 0) (𝓝 p) := by
    have := hγ.continuousAt.self_of_nhds
    rwa [ContinuousAt, hγ0] at this
  have hsrc : ∀ᶠ y in 𝓝 (0 : ℂ), φ (γ y) ∈ e'.source :=
    (hd.continuousAt.tendsto.comp hγc).eventually (e'.open_source.mem_nhds hs')
  have hV : IsGreen A (Double.upper (γ 0)) (green A (Double.upper p)) := by
    rw [hγ0]
    exact isGreen_green hA h0
  have hV' : IsGreen A' (Double.upper (δ 0)) (green A' (Double.upper (φ p))) := by
    rw [hδ0]
    exact isGreen_green hA' h0'
  have hτt : Tendsto τ (𝓝[≠] 0) (𝓝[≠] 0) := by
    obtain ⟨U, hU, hinj⟩ := hγ.1
    have h1 := hτ.continuousAt
    rw [ContinuousAt, hτ0] at h1
    refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsrc, nhdsWithin_le_nhds hU] with y hy
      h2 h3 h4
    refine hy (hinj h3 (mem_of_mem_nhds hU) (Eq.trans ?_ hγ0.symm))
    exact hφ (e'.injOn h2 hs' (toComplex_injective (sub_eq_zero.1 h4)))
  obtain ⟨l, hl⟩ := exists_tendsto_norm_div
    (hV.exists_tendsto hA.continuous (by rw [hγ0]; linarith) hγ.upper)
    (hV'.exists_tendsto hA'.continuous (by rw [hδ0]; linarith) hδ.upper) hτt (by
      filter_upwards [nhdsWithin_le_nhds hsrc, nhdsWithin_le_nhds (hγc.eventually hg)] with y h1 h2
      have h3 : δ (τ y) = φ (γ y) := by
        simp only [δ, τ, add_sub_cancel]
        exact insideParam_toComplex h1
      rw [h2, h3])
  refine apply_turn_of_norm (l := l) (fun v => ?_) hd' a
  simpa using norm_apply_of_tendsto hτ hτ0 hl (planeEquiv v)

/-- A continuous map that carries coordinates to coordinates, but at isolated points, is
holomorphic. -/
theorem isHolomorphic_of_isDisc {F : Set S}
    (hF : ∀ p ∈ (𝓡∂ 2).interior S, ∀ᶠ q in 𝓝[≠] p, q ∉ F) (hφ : Continuous φ)
    (h : ∀ γ : ℂ → S, IsDisc γ → γ 0 ∉ F → IsDisc (φ ∘ γ)) : IsHolomorphic φ := by
  refine ⟨hφ, fun e he e' he' z hz => ?_⟩
  set U : Set ℂ := {z | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' (φ ⁻¹' e'.source)}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((e.isOpen_inter_preimage_symm (e'.open_source.preimage hφ)).preimage continuous_ofComplex)
  set f := toComplex ∘ (e' ∘ φ ∘ e.symm) ∘ ofComplex
  have hec : ContinuousOn (fun w => e.symm (ofComplex w)) U :=
    e.continuousOn_symm.comp continuous_ofComplex.continuousOn fun w hw => hw.2.1
  have hfc : ContinuousOn f U := Canon.Models.CayleyDisc.continuous_toComplex.comp_continuousOn
    (e'.continuousOn.comp (hφ.comp_continuousOn hec) fun w hw => hw.2.2)
  have hfd (w : ℂ) (hw : w ∈ U) (hwF : e.symm (ofComplex w) ∉ F) : DifferentiableAt ℂ f w := by
    have h1 := isDisc_insideParam he (e.map_target hw.2.1)
      (symm_ofComplex_mem_interior he hw.1 hw.2.1)
    rw [e.right_inv hw.2.1, toComplex_ofComplex hw.1.le] at h1
    have h2 : insideParam e (w + 0) = e.symm (ofComplex w) := by rw [add_zero]; rfl
    have h3 := (h _ h1 (by rwa [h2])).analyticAt he' (by
      rw [Function.comp_apply, h2]
      exact hw.2.2)
    have h4 : AnalyticAt ℂ (fun y : ℂ => y - w) w := by fun_prop
    refine (AnalyticAt.comp (f := fun y => y - w) (by rwa [sub_self]) h4).differentiableAt
      |>.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp [f, insideParam]
  have hz' : ∀ᶠ w in 𝓝[≠] z, w ∈ U := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)
  have h1 : Tendsto (fun w => e.symm (ofComplex w)) (𝓝[≠] z) (𝓝[≠] e.symm (ofComplex z)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hec.continuousAt (hU.mem_nhds hz)).mono_left nhdsWithin_le_nhds, by
      filter_upwards [hz', self_mem_nhdsWithin] with w hw hwz h2
      have h3 := congrArg toComplex (e.symm.injOn hw.2.1 hz.2.1 h2)
      rw [toComplex_ofComplex hw.1.le, toComplex_ofComplex hz.1.le] at h3
      exact hwz h3⟩
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (hfc.continuousAt (hU.mem_nhds hz))).differentiableAt.differentiableWithinAt
  filter_upwards [hz', h1.eventually (hF _ (symm_ofComplex_mem_interior he hz.1 hz.2.1))] with w hw
    hwF using hfd w hw hwF

/-- The inverse of a homeomorphism that carries coordinates to coordinates does so, too. -/
theorem IsDisc.symm_comp {φ : S ≃ₜ T} (h : ∀ γ : ℂ → S, IsDisc γ → IsDisc (φ ∘ γ)) {δ : ℂ → T}
    (hδ : IsDisc δ) (h0 : φ.symm (δ 0) ∈ (𝓡∂ 2).interior S) : IsDisc (φ.symm ∘ δ) := by
  obtain ⟨γ, hγ, hγ0⟩ := exists_isDisc h0
  obtain ⟨τ, hτ, hτ0, hδτ⟩ := (h γ hγ).exists_analyticAt hδ (by
    rw [Function.comp_apply, hγ0, φ.apply_symm_apply])
  obtain ⟨⟨U, hU, hinj⟩, -⟩ := id hδ
  have h1 := hγ.analyticAt (chart_mem_atlas _ (γ 0)) (mem_chart_source _ _)
  refine isDisc_of_analyticAt (e := chartAt _ (γ 0)) ⟨U, hU, φ.symm.injective.comp_injOn hinj⟩
    (φ.symm.continuous.continuousAt.comp hδ.continuousAt.self_of_nhds) (chart_mem_atlas _ _)
    (by rw [Function.comp_apply, ← hγ0]; exact mem_chart_source _ _) ?_
  exact (AnalyticAt.comp (g := fun z => toComplex (chartAt (EuclideanHalfSpace 2) (γ 0) (γ z)))
    (by rwa [hτ0]) hτ).congr (hδτ.mono fun z hz =>
      congrArg (fun q => toComplex (chartAt _ (γ 0) q)) (φ.symm_apply_eq.2 hz).symm)

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- A homeomorphism preserves the interior. -/
theorem apply_mem_interior_iff (φ : S ≃ₜ T) (p : S) :
    φ p ∈ (𝓡∂ 2).interior T ↔ p ∈ (𝓡∂ 2).interior S := by
  rw [← (𝓡∂ 2).compl_boundary, ← (𝓡∂ 2).compl_boundary, ← TopManifold.boundary_eq_modelBoundary,
    ← TopManifold.boundary_eq_modelBoundary]
  exact not_congr (TopManifold.mem_boundary_iff_of_isOpenEmbedding φ.isOpenEmbedding p)

/-- **A homeomorphism that preserves Green's functions** near their poles, and is differentiable
with positive determinant but at isolated points, is a biholomorphism. -/
theorem exists_isBiholomorphism_of_green [CompactSpace S] [CompactSpace T] (φ : S ≃ₜ T) {F : Set S}
    (hF : ∀ p ∈ (𝓡∂ 2).interior S, ∀ᶠ q in 𝓝[≠] p, q ∉ F)
    (hd : ∀ p ∈ (𝓡∂ 2).interior S, p ∉ F →
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p ∧ 0 < (surfaceDeriv φ p).det)
    (hg : ∀ p ∈ (𝓡∂ 2).interior S, p ∉ F → ∃ (A : Unbordered (Double S) → ℝ)
      (A' : Unbordered (Double T) → ℝ), IsWindow A ∧ IsWindow A' ∧ A (Double.upper p) < -1 ∧
        A' (Double.upper (φ p)) < -1 ∧ ∀ᶠ q in 𝓝 p, green A (Double.upper p) (Double.upper q) =
          green A' (Double.upper (φ p)) (Double.upper (φ q))) :
    ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T, IsBiholomorphism e ∧ ⇑e = φ := by
  have hi := apply_mem_interior_iff φ
  have hb (p : S) : φ p ∈ (𝓡∂ 2).boundary T ↔ p ∈ (𝓡∂ 2).boundary S := by
    rw [← (𝓡∂ 2).compl_interior, ← (𝓡∂ 2).compl_interior]
    exact not_congr (hi p)
  let O : Opens S := ⟨(𝓡∂ 2).interior S \ F, isOpen_iff_mem_nhds.2 fun p hp => by
    filter_upwards [((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)).mem_nhds hp.1,
      eventually_nhdsWithin_iff.1 (hF p hp.1)] with q hq hqF
    exact ⟨hq, by_contra fun h => hqF (fun hqp => h (hqp ▸ hp.2)) (not_not.1 h)⟩⟩
  have h1 : IsHolomorphic fun p : O => φ p := isHolomorphic_coe
    (φ.continuous.comp continuous_subtype_val) fun p hp hpi => by
      obtain ⟨A, A', hA, hA', h0, h0', hg'⟩ := hg p hpi hp.2
      exact ⟨(hi p).2 hpi, (hd p hpi hp.2).1, surfaceDeriv_turn_of_green φ.injective hpi
        ((hi p).2 hpi) (hd p hpi hp.2).1 (hd p hpi hp.2).2 hA hA' h0 h0' hg'⟩
  have hint {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [BorderedRiemannSurface S] {δ : ℂ → S} (hδ : IsDisc δ) : δ 0 ∈ (𝓡∂ 2).interior S := by
    obtain ⟨-, e, he, g, -, hg0, hδg⟩ := hδ
    rw [hδg.self_of_nhds]
    exact insideParam_mem_interior he hg0
  have h2 : IsHolomorphic φ := isHolomorphic_of_isDisc hF φ.continuous fun γ hγ h =>
    hγ.comp (O := O) (φ.isOpenEmbedding.comp O.isOpen.isOpenEmbedding_subtypeVal) h1 ⟨hint hγ, h⟩
  have h3 (γ : ℂ → S) (hγ : IsDisc γ) : IsDisc (φ ∘ γ) :=
    hγ.comp (O := ⊤) (φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)
      (isHolomorphic_comp_coe h2 ⊤) trivial
  have h4 : IsHolomorphic φ.symm := isHolomorphic_of_isDisc (F := ∅) (by simp) φ.symm.continuous
    fun δ hδ _ => hδ.symm_comp h3 ((hi _).1 (by
      rw [φ.apply_symm_apply]
      exact hint hδ))
  exact ⟨⟨φ.toEquiv, contMDiff_of_isHolomorphic h2 fun p => (hb p).2,
    contMDiff_of_isHolomorphic h4 fun q hq => (hb (φ.symm q)).1 (by
      rwa [φ.apply_symm_apply])⟩, ⟨h2, h4⟩, rfl⟩

end Maps

end BareCurves.Sheets
