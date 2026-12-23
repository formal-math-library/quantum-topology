/-
Bounds for Green's functions near their poles.
-/
import Canon.Lemmas.BareCurves.Sheets.Green

/-!
# Bounds for Green's functions

Near its pole Green's function is the logarithm of the distance up to a bounded function.  The bound
depends only on how much a potential drops between two circles, so it holds for all surfaces that
differ from a given one near finitely many points only.

## Main definition

* `BareCurves.Sheets.IsPieceOff W ψ`: the map `ψ` embeds the surface but its part `W` in another
  one.

## Main results

* `BareCurves.Sheets.IsGreen.le_add_log`, `BareCurves.Sheets.IsGreen.log_le`: Green's function near
  the pole.
* `BareCurves.Sheets.IsWindow.exists_forall_le`: a bound off the pole.
* `BareCurves.Sheets.IsWindow.exists_poles`: superharmonic functions with given poles.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

section Plane

variable {w h : ℂ → ℝ} {R M : ℝ} {z₀ z : ℂ}

/-- **The maximum principle** on a disc, but for one point. -/
theorem le_zero_of_isSubmeanAt_off (hw : ContinuousOn w (closedBall 0 R \ {z₀}))
    (h0 : ∀ y ∈ sphere 0 R, y ≠ z₀ → w y ≤ 0) (hz₀ : ∀ᶠ y in 𝓝[≠] z₀, w y ≤ 0)
    (h : ∀ y ∈ ball 0 R, y ≠ z₀ → 0 < w y → IsSubmeanAt w y) (hz : z ∈ closedBall 0 R)
    (hz' : z ≠ z₀) : w z ≤ 0 := by
  classical
  let t : ℂ → ℝ := fun y => if y = z₀ then 0 else max (w y) 0
  have ht {y : ℂ} (hy : y ≠ z₀) : t y = max (w y) 0 := if_neg hy
  have ht' {y : ℂ} (hy : y ≠ z₀) : t =ᶠ[𝓝 y] fun y => max (w y) 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with x hx using ht hx
  have htc : ContinuousOn t (closedBall 0 R) := by
    intro y hy
    by_cases hy0 : y = z₀
    · have h1 : t =ᶠ[𝓝 y] fun _ => 0 := by
        rw [hy0]
        filter_upwards [eventually_nhdsWithin_iff.1 hz₀] with x hx
        by_cases hx0 : x = z₀
        · exact if_pos hx0
        · rw [ht hx0, max_eq_right (hx hx0)]
      exact (continuousAt_const.congr h1.symm).continuousWithinAt
    · have h1 : ContinuousWithinAt w (closedBall 0 R) y := by
        refine (hw y ⟨hy, hy0⟩).mono_of_mem_nhdsWithin ?_
        exact inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hy0))
      have h2 : ContinuousWithinAt (fun y => max (w y) 0) (closedBall 0 R) y :=
        h1.max tendsto_const_nhds
      exact h2.congr_of_eventuallyEq ((ht' hy0).filter_mono nhdsWithin_le_nhds) (ht hy0)
  have h1 := le_zero_of_isSubmeanAt htc (fun y hy => ?_) (fun y hy hy' => ?_) hz
  · rw [ht hz'] at h1
    exact (le_max_left _ _).trans h1
  · by_cases hy0 : y = z₀
    · exact (if_pos hy0).le
    · rw [ht hy0, max_eq_right (h0 y hy hy0)]
  · have hy0 : y ≠ z₀ := fun h => hy'.ne' (if_pos h)
    rw [ht hy0] at hy'
    have h2 := (lt_max_iff.1 hy').resolve_right (lt_irrefl _)
    have h3 : ball (0 : ℂ) R \ {z₀} ∈ 𝓝 y := (isOpen_ball.sdiff isClosed_singleton).mem_nhds
      ⟨hy, hy0⟩
    have h4 : ∀ᶠ x in 𝓝 y, ContinuousAt w x := by
      filter_upwards [eventually_mem_nhds_iff.2 h3] with x hx
      exact hw.continuousAt (mem_of_superset hx (sdiff_subset_sdiff_left ball_subset_closedBall))
    refine ((h y hy hy0 h2).of_le h4 (h4.mono fun x hx => hx.max continuousAt_const)
      (Eventually.of_forall fun x => le_max_left _ 0) (max_eq_left h2.le).le).congr (ht' hy0).symm

/-- The logarithm of the distance from a point is harmonic off the point. -/
theorem isSubmeanAt_log (a : ℝ) (hz : z ≠ z₀) :
    IsSubmeanAt (fun y => a * Real.log ‖y - z₀‖) z := by
  obtain ⟨F, hF, hF'⟩ := exists_analyticAt_log (sub_ne_zero.2 hz)
  have h1 : AnalyticAt ℂ (fun y => (a : ℂ) * F (y - z)) z := by
    refine analyticAt_const.mul (AnalyticAt.comp (g := F) ?_ (by fun_prop))
    simpa using hF
  have h2 : Tendsto (fun y : ℂ => y - z) (𝓝 z) (𝓝 0) := by
    have : Continuous fun y : ℂ => y - z := by fun_prop
    simpa using this.tendsto z
  refine (isSubmeanAt_re h1).congr ((h2.eventually hF').mono fun y hy => ?_)
  show ((a : ℂ) * F (y - z)).re = a * Real.log ‖y - z₀‖
  rw [Complex.re_ofReal_mul, ← hy]
  congr 3
  ring

/-- A function with a logarithmic pole in a disc that is subharmonic but at the pole. -/
theorem le_add_log (hz₀ : z₀ ∈ ball 0 R) (hc : ContinuousOn h (closedBall 0 R \ {z₀}))
    (hs : ∀ y ∈ ball 0 R, y ≠ z₀ → M < h y → IsSubmeanAt h y)
    (hp : ∃ c, ∀ᶠ y in 𝓝[≠] z₀, h y ≤ c - Real.log ‖y - z₀‖) (hM : ∀ y ∈ sphere 0 R, h y ≤ M)
    (hz : z ∈ closedBall 0 R) (hz' : z ≠ z₀) :
    h z ≤ M + (Real.log (2 * R) - Real.log ‖z - z₀‖) := by
  have hR : 0 < R := (norm_nonneg z₀).trans_lt (by simpa using hz₀)
  have hL {y : ℂ} (hy : y ∈ closedBall 0 R) (hy0 : y ≠ z₀) :
      0 ≤ Real.log (2 * R) - Real.log ‖y - z₀‖ := by
    refine sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hy0))
      ((norm_sub_le _ _).trans ?_))
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball_zero_iff] at hz₀
    linarith
  have key (ε : ℝ) (hε : 0 < ε) :
      h z ≤ M + (1 + ε) * (Real.log (2 * R) - Real.log ‖z - z₀‖) := by
    have hlog {y : ℂ} (hy : y ≠ z₀) : ContinuousAt (fun y => Real.log ‖y - z₀‖) y :=
      (continuous_id.sub continuous_const).norm.continuousAt.log
        (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
    have h1 := le_zero_of_isSubmeanAt_off (R := R) (z₀ := z₀) (z := z)
      (w := fun y => h y - M - (1 + ε) * (Real.log (2 * R) - Real.log ‖y - z₀‖))
      ((hc.sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_const.sub
        fun y hy => (hlog hy.2).continuousWithinAt)))
      (fun y hy hy0 => ?_) ?_ (fun y hy hy0 hy' => ?_) hz hz'
    · linarith
    · have h2 := mul_nonneg (by linarith : 0 ≤ 1 + ε) (hL (sphere_subset_closedBall hy) hy0)
      linarith [hM y hy]
    · obtain ⟨c, hc'⟩ := hp
      have h2 : Tendsto (fun y => ε * Real.log ‖y - z₀‖) (𝓝[≠] z₀) atBot := by
        refine Tendsto.const_mul_atBot hε (Real.tendsto_log_nhdsGT_zero.comp ?_)
        exact tendsto_norm_sub_self_nhdsNE z₀
      filter_upwards [hc', h2.eventually_le_atBot (M + (1 + ε) * Real.log (2 * R) - c)] with y h3
        h4
      linarith
    · have h2 := mul_nonneg (by linarith : 0 ≤ 1 + ε) (hL (ball_subset_closedBall hy) hy0)
      have h3 : ball (0 : ℂ) R \ {z₀} ∈ 𝓝 y :=
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hy0⟩
      have h4 : ∀ᶠ x in 𝓝 y, ContinuousAt h x := by
        filter_upwards [eventually_mem_nhds_iff.2 h3] with x hx
        exact hc.continuousAt (mem_of_superset hx (sdiff_subset_sdiff_left ball_subset_closedBall))
      have h5 : ∀ᶠ x in 𝓝 y, ContinuousAt (fun x => (1 + ε) * Real.log ‖x - z₀‖) x := by
        filter_upwards [h3] with x hx using continuousAt_const.mul (hlog hx.2)
      refine (((hs y hy hy0 (by linarith)).add (isSubmeanAt_log (1 + ε) hy0) h4 h5).add
        (isSubmeanAt_const (-(M + (1 + ε) * Real.log (2 * R)))) ((h4.and h5).mono fun x hx =>
          hx.1.add hx.2) (Eventually.of_forall fun x => continuousAt_const)).congr
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]
      ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := hL hz hz'
  refine (key (ε / (1 + (Real.log (2 * R) - Real.log ‖z - z₀‖))) (by positivity)).trans ?_
  have h2 : ε / (1 + (Real.log (2 * R) - Real.log ‖z - z₀‖)) *
      (Real.log (2 * R) - Real.log ‖z - z₀‖) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- A function with a logarithmic pole in a disc that is superharmonic but at the pole. -/
theorem log_le_of_isSubmeanAt (hc : ContinuousOn h (closedBall z₀ R \ {z₀}))
    (hs : ∀ y ∈ ball z₀ R, y ≠ z₀ → IsSubmeanAt (fun x => -h x) y)
    (hp : ∃ c, ∀ᶠ y in 𝓝[≠] z₀, c - Real.log ‖y - z₀‖ ≤ h y) (h0 : ∀ y ∈ sphere z₀ R, 0 ≤ h y)
    (hz : z ∈ closedBall z₀ R) (hz' : z ≠ z₀) : Real.log R - Real.log ‖z - z₀‖ ≤ h z := by
  have hadd (y : ℂ) : ContinuousAt (fun x : ℂ => z₀ + x) y := by fun_prop
  have hmem {y : ℂ} (hy : y ∈ closedBall 0 R) (hy0 : y ≠ 0) : z₀ + y ∈ closedBall z₀ R \ {z₀} :=
    ⟨by simpa using hy, fun h => hy0 (by simpa using h)⟩
  have hc' : ContinuousOn (fun y => h (z₀ + y)) (closedBall 0 R \ {0}) :=
    hc.comp (fun y _ => (hadd y).continuousWithinAt) fun y hy => hmem hy.1 hy.2
  have key (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      (1 - ε) * (Real.log R - Real.log ‖z - z₀‖) ≤ h z := by
    have hlog {y : ℂ} (hy : y ≠ 0) : ContinuousAt (fun y : ℂ => Real.log ‖y‖) y :=
      continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hy)
    have h1 := le_zero_of_isSubmeanAt_off (R := R) (z₀ := 0) (z := z - z₀)
      (w := fun y => (1 - ε) * (Real.log R - Real.log ‖y‖) - h (z₀ + y))
      ((continuousOn_const.mul (continuousOn_const.sub
        fun y hy => (hlog hy.2).continuousWithinAt)).sub hc')
      (fun y hy hy0 => ?_) ?_ (fun y hy hy0 _ => ?_)
      (by simpa [dist_eq_norm] using hz) (sub_ne_zero.2 hz')
    · simp only [add_sub_cancel] at h1
      linarith
    · have h2 := h0 (z₀ + y) (by simpa using hy)
      rw [mem_sphere_zero_iff_norm.1 hy, sub_self, mul_zero]
      linarith
    · obtain ⟨c, hc''⟩ := hp
      have h2 : Tendsto (fun y : ℂ => ε * Real.log ‖y‖) (𝓝[≠] 0) atBot :=
        Tendsto.const_mul_atBot hε (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
      have h3 : Tendsto (fun y : ℂ => z₀ + y) (𝓝[≠] 0) (𝓝[≠] z₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy h => hy ?_⟩
        · have := (hadd 0).tendsto
          rw [add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · simpa using h
      filter_upwards [h3.eventually hc'', h2.eventually_le_atBot (c - (1 - ε) * Real.log R)] with y
        h4 h5
      rw [add_sub_cancel_left] at h4
      linarith
    · have h3 : ball (0 : ℂ) R \ {0} ∈ 𝓝 y :=
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hy0⟩
      have h4 : ∀ᶠ x in 𝓝 y, ContinuousAt (fun x => -h (z₀ + x)) x := by
        filter_upwards [eventually_mem_nhds_iff.2 h3] with x hx
        exact (hc'.continuousAt (mem_of_superset hx
          (sdiff_subset_sdiff_left ball_subset_closedBall))).neg
      have h5 : ∀ᶠ x in 𝓝 y, ContinuousAt (fun x : ℂ => -(1 - ε) * Real.log ‖x - 0‖) x := by
        filter_upwards [h3] with x hx
        simp only [sub_zero]
        exact continuousAt_const.mul (hlog hx.2)
      have h6 : IsSubmeanAt (fun x => -h (z₀ + x)) y := by
        filter_upwards [hs (z₀ + y) (by simpa using hy) fun h => hy0 (by simpa using h)] with r hr
        rw [← Real.circleAverage_map_add_const] at hr ⊢
        simpa [Function.comp_def, add_comm, add_left_comm] using hr
      refine ((h6.add (isSubmeanAt_log (-(1 - ε)) hy0) h4 h5).add
        (isSubmeanAt_const ((1 - ε) * Real.log R)) ((h4.and h5).mono fun x hx =>
          hx.1.add hx.2) (Eventually.of_forall fun x => continuousAt_const)).congr
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, sub_zero]
      ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set L := Real.log R - Real.log ‖z - z₀‖
  have h1 : min 1 (ε / (1 + |L|)) * L ≤ ε := by
    have h2 : 0 < 1 + |L| := by positivity
    refine (mul_le_mul_of_nonneg_left (le_abs_self L) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg L)).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    nlinarith
  linarith [key (min 1 (ε / (1 + |L|))) (by positivity) (min_le_left _ _)]

end Plane

section Piece

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {W : Set S} {ψ : S → T}

/-- The map `ψ` is a holomorphic embedding near the complement of `W`. -/
def IsPieceOff (W : Set S) (ψ : S → T) : Prop :=
  ∃ O : Opens S, Wᶜ ⊆ O ∧ IsOpenEmbedding (fun p : O => ψ p) ∧ IsHolomorphic fun p : O => ψ p

theorem isPieceOff_id [BorderedRiemannSurface S] : IsPieceOff W (id : S → S) :=
  ⟨⊤, subset_univ _, isOpen_univ.isOpenEmbedding_subtypeVal,
    SkeinCount.isHolomorphic_comp_coe BorderedRiemannSurface.isBiholomorphism_refl.1 ⊤⟩

namespace IsPieceOff

variable (hψ : IsPieceOff W ψ)

include hψ

theorem mono {W' : Set S} (h : W ⊆ W') : IsPieceOff W' ψ :=
  hψ.imp fun _ hO => ⟨(compl_subset_compl.2 h).trans hO.1, hO.2⟩

theorem injOn : InjOn ψ Wᶜ := by
  obtain ⟨O, hO, h1, -⟩ := hψ
  exact fun p hp q hq h =>
    congrArg Subtype.val (h1.injective (a₁ := ⟨p, hO hp⟩) (a₂ := ⟨q, hO hq⟩) h)

theorem map_nhds {p : S} (hp : p ∉ W) : map ψ (𝓝 p) = 𝓝 (ψ p) := by
  obtain ⟨O, hO, h1, -⟩ := hψ
  have h2 : map ψ (map Subtype.val (𝓝 (⟨p, hO hp⟩ : O))) = 𝓝 (ψ p) :=
    map_map.trans (h1.map_nhds_eq ⟨p, hO hp⟩)
  have h3 := O.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨p, hO hp⟩ : O)
  exact (congrArg (map ψ) h3.symm).trans h2

theorem isSubAt_comp [BorderedRiemannSurface S] {s : T → ℝ} {p : S} (hp : p ∉ W)
    (h : IsSubAt s (ψ p)) : IsSubAt (fun q => s (ψ q)) p := by
  obtain ⟨O, hO, h1, h2⟩ := hψ
  exact h.comp h1 h2 (hO hp)

theorem isDiscOn [BorderedRiemannSurface S] {γ : ℂ → S} {r : ℝ}
    (hγ : IsDiscOn γ r) (h : ∀ z ∈ closedBall 0 r, γ z ∉ W) : IsDiscOn (fun z => ψ (γ z)) r := by
  refine ⟨fun y hy z hz hyz => hγ.1 hy hz (hψ.injOn (h y hy) (h z hz) hyz), fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨O, hO, h1, h2⟩ := hψ
    exact (hγ.2 z hz).1.comp h1 h2 (hO (by simpa using h z hz))
  · rw [← hψ.map_nhds (h z hz), ← (hγ.2 z hz).2, map_map]
    rfl

end IsPieceOff

end Piece

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {A V : S → ℝ} {q : S} {γ : ℂ → S} {r R M : ℝ} {z₀ z : ℂ}

namespace IsGreen

variable (hV : IsGreen A q V) (hγ : IsDiscOn γ r)

include hV hγ

theorem continuousOn_comp (hz₀ : z₀ ∈ closedBall 0 r) (hq : γ z₀ = q) :
    ContinuousOn (fun z => V (γ z)) (closedBall 0 r \ {z₀}) := fun _ hz =>
  ((hV.off _ fun h => hz.2 (hγ.1 hz.1 hz₀ (h.trans hq.symm))).continuousAt.comp
    (hγ.continuousAt hz.1)).continuousWithinAt

theorem exists_abs_le (hz₀ : z₀ ∈ closedBall 0 r) (hq : γ z₀ = q) :
    ∃ c, ∀ᶠ z in 𝓝[≠] z₀, |V (γ z) + Real.log ‖z - z₀‖| ≤ c := by
  obtain ⟨c, hc⟩ := hV.pole _ (hγ.2 z₀ hz₀).1 (by simpa using hq)
  refine ⟨c, ?_⟩
  have h1 : Tendsto (fun z => z - z₀) (𝓝[≠] z₀) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz h => hz ?_⟩
    · have : Continuous fun z : ℂ => z - z₀ := by fun_prop
      simpa using (this.tendsto z₀).mono_left nhdsWithin_le_nhds
    · simpa [sub_eq_zero] using h
  filter_upwards [h1.eventually hc] with z hz
  simpa using hz

/-- Green's function in a disc round the pole, from above. -/
theorem le_add_log (hz₀ : z₀ ∈ ball 0 r) (hq : γ z₀ = q) (hM : 1 ≤ M)
    (hM' : ∀ z ∈ sphere 0 r, V (γ z) ≤ M) (hz : z ∈ closedBall 0 r) (hz' : z ≠ z₀) :
    V (γ z) ≤ M + (Real.log (2 * r) - Real.log ‖z - z₀‖) := by
  have h0 := ball_subset_closedBall hz₀
  obtain ⟨c, hc⟩ := hV.exists_abs_le hγ h0 hq
  refine Sheets.le_add_log hz₀ (hV.continuousOn_comp hγ h0 hq) (fun y hy hy0 hy' => ?_)
    ⟨c, hc.mono fun y hy => by linarith [(abs_le.1 hy).2]⟩ hM' hz hz'
  have h1 := ball_subset_closedBall hy
  exact hγ.isSubmeanAt h1 ((hV.off _ fun h => hy0 (hγ.1 h1 h0 (h.trans hq.symm))).isSubAt
    (hM.trans_lt hy')).isSubmean

/-- Green's function in a disc round the pole, from below. -/
theorem log_le (hR : 0 ≤ R) (hz₀ : closedBall z₀ R ⊆ closedBall 0 r) (hq : γ z₀ = q)
    (hA : ∀ z ∈ closedBall 0 r, A (γ z) ≤ 0) (hz : z ∈ closedBall z₀ R) (hz' : z ≠ z₀) :
    Real.log R - Real.log ‖z - z₀‖ ≤ V (γ z) := by
  have h0 := hz₀ (mem_closedBall_self hR)
  have hne {y : ℂ} (hy : y ∈ closedBall 0 r) (hy0 : y ≠ z₀) : γ y ≠ q := fun h =>
    hy0 (hγ.1 hy h0 (h.trans hq.symm))
  obtain ⟨c, hc⟩ := hV.exists_abs_le hγ h0 hq
  refine log_le_of_isSubmeanAt ((hV.continuousOn_comp hγ h0 hq).mono
    (sdiff_subset_sdiff_left hz₀)) (fun y hy hy0 => ?_)
    ⟨-c, hc.mono fun y hy => by linarith [(abs_le.1 hy).1]⟩ (fun y hy => ?_) hz hz'
  · have h1 := hz₀ (ball_subset_closedBall hy)
    refine hγ.isSubmeanAt (s := fun y => -V y) h1 ((hV.off _ (hne h1 hy0)).isSubAt_neg ?_).isSubmean
    nlinarith [hA y h1, (hV.off _ (hne h1 hy0)).one_le]
  · by_cases hy0 : y = z₀
    · rw [hy0, hq, hV.self]
    · exact zero_le_one.trans (hV.off _ (hne (hz₀ (sphere_subset_closedBall hy)) hy0)).one_le

end IsGreen

theorem IsDiscOn.frontier_image_subset [T2Space S] (hγ : IsDiscOn γ r) {t : ℝ} (ht : t ≤ r) :
    frontier (γ '' closedBall 0 t) ⊆ γ '' sphere 0 t := by
  rintro p ⟨h1, h2⟩
  obtain ⟨z, hz, rfl⟩ := (hγ.isClosed_image ht).closure_subset h1
  refine ⟨z, (mem_closedBall.1 hz).antisymm (not_lt.1 fun h => h2 ?_), rfl⟩
  exact interior_maximal (image_mono ball_subset_closedBall) (hγ.isOpen_image ht) ⟨z, h, rfl⟩

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- On an open set away from the pole Green's function is largest on the frontier. -/
theorem IsGreen.le_of_frontier (hV : IsGreen A q V) (hA : IsWindow A) {N : Set S} (hN : IsOpen N)
    (hq : q ∉ closure N) (hM : 1 ≤ M) (h : ∀ p ∈ frontier N, V p ≤ M) {p : S} (hp : p ∈ closure N) :
    V p ≤ M := by
  have hne {p : S} (hp : p ∈ closure N) : IsGreenAt A V p := hV.off p fun h => hq (h ▸ hp)
  have h1 := le_zero_of_frontier (D := fun y => V y - M) hN
    (fun p hp => ((hne hp).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun p hp => by linarith [h p hp]) (fun p hp hp' => ?_) (fun p _ => ?_) hp
  · linarith
  · have h2 : 1 < V p := by linarith
    have h3 := hne (subset_closure hp)
    exact ⟨hA.mem_interior ((h3.lt_one h2).trans (by norm_num)),
      (h3.isSubAt h2).add (isSubAt_const _)⟩
  · obtain ⟨x, hx, hx'⟩ := hA.component p
    exact ⟨x, hx, fun hxN => by linarith [(hne (subset_closure hxN)).le_one (by linarith)]⟩

/-- Off a disc round the pole Green's function is largest on the circle. -/
theorem IsGreen.le_of_sphere (hV : IsGreen A q V) (hA : IsWindow A) (hγ : IsDiscOn γ r)
    {t : ℝ} (ht : t ≤ r) (hz₀ : z₀ ∈ ball 0 t) (hq : γ z₀ = q) (hM : 1 ≤ M)
    (hM' : ∀ z ∈ sphere 0 t, V (γ z) ≤ M) {y : S} (hy : y ∉ γ '' ball 0 t) : V y ≤ M := by
  have hC := hγ.isClosed_image ht
  have hcl : closure (γ '' closedBall 0 t)ᶜ ⊆ (γ '' ball 0 t)ᶜ :=
    closure_minimal (compl_subset_compl.2 (image_mono ball_subset_closedBall))
      (hγ.isOpen_image ht).isClosed_compl
  by_cases hyC : y ∈ γ '' closedBall 0 t
  · obtain ⟨z, hz, rfl⟩ := hyC
    exact hM' z ((mem_closedBall.1 hz).antisymm (not_lt.1 fun h => hy ⟨z, h, rfl⟩))
  refine hV.le_of_frontier hA hC.isOpen_compl (fun h => hcl h ⟨z₀, hz₀, hq⟩) hM (fun p hp => ?_)
    (subset_closure hyC)
  obtain ⟨z, hz, rfl⟩ := hγ.frontier_image_subset ht ((frontier_compl _).subset hp)
  exact hM' z hz

/-- A function with poles at given points that is superharmonic in the window. -/
theorem IsWindow.exists_poles (hA : IsWindow A) (P : Finset S) :
    ∃ η : S → ℝ, (∀ p, 0 ≤ η p) ∧ (∀ p ∉ P, ContinuousAt η p) ∧
      (∀ p ∉ P, A p ≤ 3 → IsSubAt (fun q => -η q) p) ∧
      ∀ p ∈ P, A p < 3 → Tendsto η (𝓝[≠] p) atTop := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => continuousAt_const,
      fun _ _ _ => by simpa using isSubAt_const 0, by simp⟩
  | insert q P hq ih =>
    obtain ⟨η, h0, h1, h2, h3⟩ := ih
    by_cases hqA : A q < 3
    · obtain ⟨γ, hγ, rfl⟩ := exists_isDisc (hA.mem_interior (hqA.trans (by norm_num)))
      obtain ⟨r, hr0, hr, hrA⟩ : ∃ r > 0, IsDiscOn γ (4 * r) ∧
          ∀ z ∈ closedBall (0 : ℂ) (4 * r), A (γ z) < 3 :=
        hγ.exists_isDiscOn (hA.continuous.continuousAt.eventually_mem (gt_mem_nhds hqA))
      obtain ⟨η', h0', ⟨c, hc⟩, h1', h2'⟩ := exists_pole (hA.continuous_level 4)
        (fun p => level_nonneg) (fun p => level_le_one)
        (fun p hp => level_eq_zero (hA.boundary p hp))
        (fun p => (hA.component p).imp fun q hq => ⟨hq.1, level_eq_zero hq.2⟩) hr0 hr
        (fun z hz => level_eq_one (by linarith [hrA z hz]))
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun p => η' p + η p, fun p => add_nonneg (h0' p) (h0 p), fun p hp =>
        (h1' p hp.1).add (h1 p hp.2), fun p hp hpA => ?_, ?_⟩
      · refine ((h2' p hp.1 (level_eq_one (by linarith))).add (h2 p hp.2 hpA)).congr
          (Eventually.of_forall fun y => ?_)
        ring
      · rintro p (rfl | hp) hpA
        · refine tendsto_atTop_mono (fun y => le_add_of_nonneg_right (h0 y)) ?_
          have h4 : Tendsto (fun z : ℂ => c - Real.log ‖z‖) (𝓝[≠] 0) atTop :=
            tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp
              (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero))
          refine tendsto_atTop.2 fun b => ?_
          rw [eventually_nhdsWithin_iff, ← (hr.2 0 (mem_closedBall_self (by positivity))).2,
            eventually_map]
          filter_upwards [eventually_nhdsWithin_iff.1 (tendsto_atTop.1 h4 b),
            closedBall_mem_nhds (0 : ℂ) hr0] with z h5 h6 h7
          have h8 : z ≠ 0 := fun h => h7 (by rw [h]; rfl)
          rw [hc z h8 (by simpa using h6)]
          exact h5 h8
        · exact tendsto_atTop_mono (fun y => le_add_of_nonneg_left (h0' y)) (h3 p hp hpA)
    · refine ⟨η, h0, fun p hp => h1 p fun h => hp (Finset.mem_insert_of_mem h), fun p hp => h2 p
        fun h => hp (Finset.mem_insert_of_mem h), fun p hp hpA => h3 p ?_ hpA⟩
      exact (Finset.mem_insert.1 hp).resolve_left fun h => hqA (h ▸ hpA)

/-- **A bound for Green's functions** off a disc round the pole.  It holds for all surfaces that
differ from the given one near `P` only. -/
theorem IsWindow.exists_forall_le (hA : IsWindow A) {P : Finset S} (hr0 : 0 < r)
    (hγ : IsDiscOn γ (4 * r)) (hγA : ∀ z ∈ closedBall (0 : ℂ) (4 * r), A (γ z) ≤ 3)
    (hγP : ∀ z ∈ closedBall (0 : ℂ) (4 * r), γ z ∉ P) :
    ∃ M, 1 ≤ M ∧ ∃ W, IsOpen W ∧ ↑P ⊆ W ∧ (∀ z ∈ closedBall (0 : ℂ) (4 * r), γ z ∉ W) ∧
      ∀ {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
        [BorderedRiemannSurface T] [CompactSpace T] {ψ : S → T} {A' V' : T → ℝ} {z₀ : ℂ},
        IsPieceOff W ψ → IsWindow A' → (∀ p ∉ W, A p ≤ A' (ψ p) + 1) → ‖z₀‖ ≤ r / 4 →
          IsGreen A' (ψ (γ z₀)) V' → ∀ y ∉ (fun z => ψ (γ z)) '' ball 0 r, V' y ≤ M := by
  classical
  obtain ⟨η, hη0, ⟨c, hηc⟩, hη, hηs⟩ := exists_pole (hA.continuous_level 4)
    (fun p => level_nonneg) (fun p => level_le_one)
    (fun p hp => level_eq_zero (hA.boundary p hp))
    (fun p => (hA.component p).imp fun q hq => ⟨hq.1, level_eq_zero hq.2⟩) hr0 hγ
    (fun z hz => level_eq_one (by linarith [hγA z hz]))
  obtain ⟨ζ, hζ0, hζ, hζs, hζP⟩ := hA.exists_poles P
  have hsub {t : ℝ} (ht : t ≤ 4 * r) : closedBall (0 : ℂ) t ⊆ closedBall 0 (4 * r) :=
    closedBall_subset_closedBall ht
  -- the potential drops between two circles
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set b := c - Real.log (r / 2) with hb
  have hbr : c - Real.log r = b - Real.log 2 := by
    rw [hb, Real.log_div hr0.ne' two_ne_zero]
    ring
  have hb0 : Real.log 2 ≤ b := by
    have h1 := hηc (r : ℂ) (by simpa using hr0.ne') (by simp [abs_of_pos hr0])
    have h2 := hη0 (γ r)
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hbr] at h2
    linarith
  have hbpos : 0 < b := hlog2.trans_le hb0
  obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ sphere (0 : ℂ) r, ζ (γ z) ≤ B := by
    have h1 : ContinuousOn (fun z => ζ (γ z)) (sphere 0 r) := fun z hz => by
      have h2 := hsub (by linarith) (sphere_subset_closedBall hz)
      exact ((hζ _ (hγP z h2)).comp (hγ.continuousAt h2)).continuousWithinAt
    obtain ⟨B, hB⟩ := ((isCompact_sphere (0 : ℂ) r).image_of_continuousOn h1).bddAbove
    exact ⟨B, fun z hz => hB (mem_image_of_mem _ hz)⟩
  have hB0 : 0 ≤ B := (hζ0 _).trans (hB (r : ℂ) (by simp [abs_of_pos hr0]))
  set ε := Real.log 2 / (2 * b * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  set θ := 1 - Real.log 2 / (2 * b) with hθ
  have hθ1 : 0 < 1 - θ := by
    rw [hθ, sub_sub_cancel]
    positivity
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one (by positivity)]
    linarith
  have hθ2 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) : η (γ z) / b + ε * ζ (γ z) ≤ θ := by
    have hz' := mem_sphere_zero_iff_norm.1 hz
    rw [hηc z (norm_pos_iff.1 (by rw [hz']; exact hr0)) hz'.le, hz', hbr]
    have h1 : ε * ζ (γ z) ≤ ε * (B + 1) := by nlinarith [hB z hz]
    have h2 : ε * (B + 1) = Real.log 2 / (2 * b) := by
      rw [hε]
      field_simp
    have h3 : (b - Real.log 2) / b = 1 - 2 * (Real.log 2 / (2 * b)) := by
      field_simp
    rw [h3, hθ]
    linarith
  -- near `P` there is nothing to prove
  have hcl : IsClosed (γ '' closedBall 0 (4 * r)) := hγ.isClosed_image le_rfl
  obtain ⟨W₀, hW₀, hPW₀, hW₀P⟩ : ∃ W₀, IsOpen W₀ ∧ ↑P ⊆ W₀ ∧
      ∀ p ∈ W₀, p ∉ γ '' closedBall 0 (4 * r) ∧ (p ∉ P → 2 < A p ∨ 1 ≤ ε * ζ p) := by
    let N : Set S := {p | p ∉ γ '' closedBall 0 (4 * r) ∧ (p ∉ P → 2 < A p ∨ 1 ≤ ε * ζ p)}
    refine ⟨interior N, isOpen_interior, fun p hp => mem_interior_iff_mem_nhds.2 ?_,
      fun p hp => interior_subset (s := N) hp⟩
    have h1 : p ∉ γ '' closedBall 0 (4 * r) := fun ⟨z, hz, hzp⟩ => hγP z hz (hzp ▸ hp)
    refine inter_mem (hcl.isOpen_compl.mem_nhds h1) ?_
    rcases lt_or_ge (A p) 3 with h | h
    · have h2 := (hζP p hp h).eventually_ge_atTop (1 / ε)
      filter_upwards [eventually_nhdsWithin_iff.1 h2] with y h3 h4
      refine Or.inr ?_
      rw [mul_comm, ← div_le_iff₀ hε0]
      exact h3 fun h5 => h4 (h5 ▸ hp)
    · filter_upwards [hA.continuous.continuousAt.eventually (lt_mem_nhds (by linarith : 2 < A p))]
        with y hy _ using Or.inl hy
  obtain ⟨W, hW, hPW, hWW₀⟩ := normal_exists_closure_subset P.finite_toSet.isClosed hW₀ hPW₀
  have hγW : ∀ z ∈ closedBall (0 : ℂ) (4 * r), γ z ∉ W := fun z hz h =>
    (hW₀P _ (hWW₀ (subset_closure h))).1 ⟨z, hz, rfl⟩
  refine ⟨1 + Real.log 8 / (1 - θ), ?_, W, hW, hPW, hγW, ?_⟩
  · have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have := div_nonneg this hθ1.le
    linarith
  intro T _ _ _ _ ψ A' V' z₀ hψ hA' hAA' hz₀ hV'
  have hψγ := hψ.isDiscOn hγ hγW
  have hz₀' : ∀ t, r / 2 ≤ t → z₀ ∈ ball (0 : ℂ) t := fun t ht => by
    rw [mem_ball_zero_iff]
    linarith
  set q := ψ (γ z₀) with hq
  have hne {p : S} (hp : p ∉ W) (hp' : p ≠ γ z₀) : ψ p ≠ q := fun h => hp' (hψ.injOn hp
    (hγW z₀ (ball_subset_closedBall (hz₀' _ (by linarith)))) h)
  -- the largest values on two circles
  have hmax {t : ℝ} (ht : r / 2 ≤ t) (ht' : t ≤ 4 * r) :
      ∃ m, (∀ z ∈ sphere (0 : ℂ) t, V' (ψ (γ z)) ≤ m) ∧
        ∃ z ∈ sphere (0 : ℂ) t, V' (ψ (γ z)) = m := by
    have h1 : ContinuousOn (fun z => V' (ψ (γ z))) (sphere 0 t) :=
      (hV'.continuousOn_comp hψγ (ball_subset_closedBall (hz₀' _ (by linarith))) rfl).mono
        fun z hz => ⟨hsub ht' (sphere_subset_closedBall hz), fun h => by
          rw [mem_singleton_iff.1 h, mem_sphere_zero_iff_norm] at hz
          linarith⟩
    obtain ⟨z, hz, hz'⟩ := (isCompact_sphere (0 : ℂ) t).exists_isMaxOn
      ⟨(t : ℂ), by simp [abs_of_nonneg (by linarith : 0 ≤ t)]⟩ h1
    exact ⟨_, fun y hy => hz' hy, z, hz, rfl⟩
  obtain ⟨m, hm, z₁, hz₁, hm₁⟩ := hmax le_rfl (by linarith)
  obtain ⟨m₂, hm₂, z₂, hz₂, hm₂'⟩ := hmax (t := r) (by linarith) (by linarith)
  have h1 {t : ℝ} (ht : r / 2 ≤ t) (ht' : t ≤ 4 * r) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) t) :
      1 ≤ V' (ψ (γ z)) := by
    have h2 := hsub ht' (sphere_subset_closedBall hz)
    refine (hV'.off _ (hne (hγW z h2) fun h => ?_)).one_le
    have h3 := hz₀' t ht
    rw [← hγ.1 h2 (hsub ht' (ball_subset_closedBall h3)) h, mem_ball_zero_iff,
      mem_sphere_zero_iff_norm.1 hz] at h3
    exact lt_irrefl _ h3
  have hm1 : 1 ≤ m := hm₁ ▸ h1 le_rfl (by linarith) hz₁
  have hm2 : 1 ≤ m₂ := hm₂' ▸ h1 (by linarith) (by linarith) hz₂
  -- inside of the larger circle
  have hle1 : m ≤ m₂ + Real.log 8 := by
    have h2 := mem_sphere_zero_iff_norm.1 hz₁
    have h3 : r / 4 ≤ ‖z₁ - z₀‖ := by linarith [norm_sub_norm_le z₁ z₀]
    have h4 := hV'.le_add_log (hψγ.mono (by linarith : r ≤ 4 * r)) (hz₀' r (by linarith)) rfl hm2
      hm₂ (z := z₁) (by rw [mem_closedBall_zero_iff]; linarith) fun h => by
        rw [h, sub_self, norm_zero] at h3
        linarith
    have h5 := Real.log_le_log (by positivity) h3
    have h6 : Real.log (2 * r) - Real.log (r / 4) = Real.log 8 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
      norm_num
    rw [hm₁] at h4
    linarith
  -- outside of the smaller circle
  have hint : γ '' ball 0 (r / 2) ⊆ interior (γ '' closedBall 0 (r / 2)) :=
    interior_maximal (image_mono ball_subset_closedBall) (hγ.isOpen_image (by linarith))
  have hle2 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) : V' (ψ (γ z)) ≤ 1 + (m - 1) * θ := by
    have h2 := le_zero_off (W := W) (W₁ := W₀) (C := γ '' closedBall 0 (r / 2)) (p := γ z)
      (D := fun p => V' (ψ p) - 1 - (m - 1) * (η p / b + ε * ζ p)) hW₀ hWW₀
      (hγ.isClosed_image (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h3 := mul_le_mul_of_nonneg_left (hθ2 hz) (sub_nonneg.2 hm1)
      linarith
    · intro p hp
      have h3 := hW₀P p hp.1
      have hpγ : p ≠ γ z₀ := fun h => h3.1 ⟨z₀, hsub (by linarith)
        (ball_subset_closedBall (hz₀' r (by linarith))), h.symm⟩
      have h4 := hne hp.2 hpγ
      have h5 : 0 ≤ η p / b := div_nonneg (hη0 p) hbpos.le
      have h6 : 0 ≤ ε * ζ p := mul_nonneg hε0.le (hζ0 p)
      rcases h3.2 fun h => hp.2 (hPW h) with h7 | h7
      · have h8 := (hV'.off _ h4).le_one (by linarith [hAA' p hp.2])
        have := mul_nonneg (sub_nonneg.2 hm1) (add_nonneg h5 h6)
        linarith
      · have h8 : V' (ψ p) ≤ m := by
          refine hV'.le_of_sphere hA' hψγ (by linarith) (hz₀' _ le_rfl) rfl hm1 hm ?_
          rintro ⟨y, hy, hyp⟩
          have hy' := hsub (by linarith) (ball_subset_closedBall hy)
          exact h3.1 ⟨y, hy', hψ.injOn (hγW y hy') hp.2 hyp⟩
        have := mul_le_mul_of_nonneg_left (h7.trans (le_add_of_nonneg_left h5))
          (sub_nonneg.2 hm1)
        linarith
    · intro p hp
      obtain ⟨y, hy, rfl⟩ := hγ.frontier_image_subset (by linarith) hp
      have h3 := mem_sphere_zero_iff_norm.1 hy
      have h4 : η (γ y) / b = 1 := by
        rw [hηc y (norm_pos_iff.1 (by rw [h3]; positivity)) (by linarith), h3, ← hb,
          div_self hbpos.ne']
      have h5 : 0 ≤ ε * ζ (γ y) := mul_nonneg hε0.le (hζ0 _)
      have h6 := mul_nonneg (sub_nonneg.2 hm1) h5
      rw [h4]
      linarith [hm y hy]
    · intro p hp hpC
      have h3 : p ∉ W := fun h => hp (subset_closure h)
      have h4 := hV'.off _ (hne h3 fun h => hpC (hint ⟨z₀, hz₀' _ le_rfl, h.symm⟩))
      exact ((h4.continuousAt.comp (hψ.map_nhds h3).le).sub continuousAt_const).sub
        (continuousAt_const.mul (((hη p fun h => hpC (hint ⟨0, mem_ball_self (by positivity),
          h.symm⟩)).div_const b).add (continuousAt_const.mul (hζ p fun h => h3 (hPW h)))))
    · intro p hp hpC hpD
      have h3 : p ∉ W := fun h => hp (hWW₀ (subset_closure h))
      have h4 : p ≠ γ 0 := fun h => hpC ⟨0, mem_closedBall_self (by positivity), h.symm⟩
      have h5 := hV'.off _ (hne h3 fun h => hpC ⟨z₀, ball_subset_closedBall (hz₀' _ le_rfl),
        h.symm⟩)
      have h6 := mul_nonneg (sub_nonneg.2 hm1) (add_nonneg (div_nonneg (hη0 p) hbpos.le)
        (mul_nonneg hε0.le (hζ0 p)))
      have h7 : 1 < V' (ψ p) := by linarith
      have h8 : A p ≤ 3 := by linarith [hAA' p h3, h5.lt_one h7]
      refine ⟨hA.mem_interior (h8.trans_lt (by norm_num)), ?_⟩
      refine (((hψ.isSubAt_comp h3 (h5.isSubAt h7)).add (isSubAt_const (-1))).add
        ((((hηs p h4 (level_eq_one (by linarith))).const_mul (inv_nonneg.2 hbpos.le)).add
          ((hζs p (fun h => h3 (hPW h)) h8).const_mul hε0.le)).const_mul
            (sub_nonneg.2 hm1))).congr (Eventually.of_forall fun y => ?_)
      simp only [div_eq_inv_mul]
      ring
    · intro p
      obtain ⟨x, hx, hx'⟩ := hA.component p
      refine ⟨x, hx, fun hxW hxC => ?_⟩
      have h4 := (hV'.off _ (hne hxW fun h => hxC ⟨z₀, ball_subset_closedBall (hz₀' _ le_rfl),
        h.symm⟩)).le_one (by linarith [hAA' x hxW])
      have h6 := mul_nonneg (sub_nonneg.2 hm1) (add_nonneg (div_nonneg (hη0 x) hbpos.le)
        (mul_nonneg hε0.le (hζ0 x)))
      linarith
    · exact hγW z (hsub (by linarith) (sphere_subset_closedBall hz))
    · intro h
      obtain ⟨y, hy, hyz⟩ := interior_subset h
      have h3 := hγ.1 (hsub (by linarith) hy) (hsub (by linarith) (sphere_subset_closedBall hz)) hyz
      rw [h3, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hz] at hy
      linarith
  have hle3 : m₂ - 1 ≤ Real.log 8 / (1 - θ) := by
    rw [le_div_iff₀ hθ1]
    have h2 := hle2 hz₂
    rw [hm₂'] at h2
    have h3 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    nlinarith
  exact fun y hy => hV'.le_of_sphere hA' hψγ (by linarith) (hz₀' r (by linarith)) rfl
    (by linarith : 1 ≤ 1 + Real.log 8 / (1 - θ)) (fun z hz => by linarith [hm₂ z hz]) hy

end BareCurves.Sheets
