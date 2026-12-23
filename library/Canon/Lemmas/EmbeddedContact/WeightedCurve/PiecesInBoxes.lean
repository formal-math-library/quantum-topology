/-
The pieces of a holomorphic current in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CycleStokes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TamingForm
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds

/-!
# Pieces of currents in coordinates

The parts of a holomorphic current in the image of coordinates of `ℂ × ℂ` are a measure on tangent
vectors.  It satisfies Stokes' theorem, its area is bounded by the action of the current, and it is
not too small near the points of the current.

## Main definition

* `EmbeddedContact.boxPart A φ Φ W j`: the part of a piece in the image of `W`.

## Main results

* `EmbeddedContact.IsTiledCurrent.isHolomorphicCycle`: Stokes' theorem.
* `EmbeddedContact.IsTiledCurrent.exists_sq_le_setIntegral`: the area near a point from below.
* `EmbeddedContact.IsTiledCurrent.integral_sq_le`: the area from above.
-/

open scoped Manifold ContDiff ENNReal Topology
open Complex Set Filter Function Metric MeasureTheory FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- A weight on the line that grows on a given interval. -/
theorem exists_weight {K : ℝ} (hK : 0 < K) (R : ℝ) : ∃ (f : ℝ → ℝ) (a b κ : ℝ),
    ContDiff ℝ ∞ f ∧ (∀ᶠ s in atBot, f s = a) ∧ (∀ᶠ s in atTop, f s = b) ∧ 0 < κ ∧
      (∀ s, 0 ≤ deriv f s ∧ K * deriv f s ≤ f s) ∧ ∀ s, |s| ≤ R → κ ≤ deriv f s := by
  let χ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let f (s : ℝ) : ℝ := 1 + K⁻¹ * ∫ t in (-(|R| + 2))..s, χ t
  have h1 (s : ℝ) : HasDerivAt f (K⁻¹ * χ s) s :=
    ((χ.continuous.integral_hasStrictDerivAt _ s).hasDerivAt.const_mul _).const_add _
  have h2 : deriv f = fun s => K⁻¹ * χ s := funext fun s => (h1 s).deriv
  have h3 {s t : ℝ} (h : ∀ r ∈ uIcc s t, |R| + 2 ≤ |r|) : ∫ r in s..t, χ r = 0 := by
    rw [intervalIntegral.integral_congr (g := 0) fun r hr => χ.zero_of_le_dist ?_]
    · simp
    · simpa using h r hr
  have h4 (s : ℝ) (hs : s ≤ -(|R| + 2)) : f s = 1 := by
    simp only [f]
    rw [h3 fun r hr => ?_, mul_zero, add_zero]
    rw [uIcc_of_ge hs] at hr
    exact (le_neg_of_le_neg hr.2).trans (neg_le_abs r)
  refine ⟨f, 1, f (|R| + 2), K⁻¹, contDiff_infty_iff_deriv.2 ⟨fun s => (h1 s).differentiableAt,
    h2 ▸ contDiff_const.mul χ.contDiff⟩, ?_, ?_, inv_pos.2 hK, fun s => ?_, fun s hs => ?_⟩
  · filter_upwards [eventually_le_atBot (-(|R| + 2))] with s hs using h4 s hs
  · filter_upwards [eventually_ge_atTop (|R| + 2)] with s hs
    simp only [f]
    rw [← intervalIntegral.integral_add_adjacent_intervals (χ.continuous.intervalIntegrable _ _)
      (χ.continuous.intervalIntegrable (|R| + 2) s), h3 (s := |R| + 2) fun r hr => ?_, add_zero]
    rw [uIcc_of_le hs] at hr
    exact hr.1.trans (le_abs_self r)
  · rw [h2]
    refine ⟨mul_nonneg (inv_pos.2 hK).le χ.nonneg, ?_⟩
    rw [mul_inv_cancel_left₀ hK.ne']
    refine χ.le_one.trans ?_
    rcases le_total s (-(|R| + 2)) with hs | hs
    · exact (h4 s hs).ge
    · exact le_add_of_nonneg_right (mul_nonneg (inv_pos.2 hK).le
        (intervalIntegral.integral_nonneg hs fun _ _ => χ.nonneg))
  · have h5 : χ s = 1 := χ.one_of_mem_closedBall (by
      simpa using hs.trans ((le_abs_self R).trans (lt_add_one _).le))
    simp [h2, h5]

/-- The area of an immersed disc near a point of density of a set. -/
theorem eventually_sq_le_setIntegral {A V : Set ℂ} (hA : MeasurableSet A) {y : ℂ → ℂ × ℂ} {ζ₀ : ℂ}
    (hy : ContDiffAt ℝ ∞ y ζ₀) (h0 : fderiv ℝ y ζ₀ 1 ≠ 0)
    (h1 : ‖fderiv ℝ y ζ₀ I‖ ≤ 9 / 8 * ‖fderiv ℝ y ζ₀ 1‖)
    (hd : Tendsto (fun r => MeasureTheory.volume (A ∩ closedBall ζ₀ r) /
      MeasureTheory.volume (closedBall ζ₀ r)) (𝓝[>] 0) (𝓝 1)) (hV : V ∈ 𝓝 ζ₀) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ T ⊆ A, T ⊆ V ∧ MapsTo y T (ball (y ζ₀) s) ∧
      s ^ 2 ≤ 16 * ∫ ζ in T, ‖fderiv ℝ y ζ 1‖ ^ 2 := by
  set w := fderiv ℝ y ζ₀ 1 with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have h2 (u : ℂ) : ‖fderiv ℝ y ζ₀ u‖ ≤ 17 / 8 * ‖w‖ * ‖u‖ := by
    have h3 : u = u.re • 1 + u.im • I := by simp
    rw [h3, map_add, map_smul, map_smul, ← h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 := mul_le_mul (abs_im_le_norm u) h1 (norm_nonneg _) (norm_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right (abs_re_le_norm u) hw0.le
    linarith
  have h3 : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ V ∧ ‖y ζ - y ζ₀‖ ≤ 5 / 2 * ‖w‖ * ‖ζ - ζ₀‖ ∧
      2 / 3 * ‖w‖ ^ 2 < ‖fderiv ℝ y ζ 1‖ ^ 2 ∧ ContDiffAt ℝ 1 y ζ := by
    have h4 := (hy.differentiableAt (by simp)).hasFDerivAt.isLittleO.def
      (show 0 < 3 / 8 * ‖w‖ by positivity)
    have h5 : ContinuousAt (fun ζ => ‖fderiv ℝ y ζ 1‖ ^ 2) ζ₀ :=
      (((hy.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const).norm).pow 2
    filter_upwards [hV, h4, h5.eventually_const_lt (show 2 / 3 * ‖w‖ ^ 2 < ‖w‖ ^ 2 by nlinarith),
      (hy.of_le (m := 1) (by simp)).eventually (by simp)] with ζ hζ h6 h7 h8
    refine ⟨hζ, ?_, h7, h8⟩
    have h8 := norm_add_le (y ζ - y ζ₀ - fderiv ℝ y ζ₀ (ζ - ζ₀)) (fderiv ℝ y ζ₀ (ζ - ζ₀))
    rw [sub_add_cancel] at h8
    linarith [h2 (ζ - ζ₀)]
  have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ζ ∈ closedBall ζ₀ r, ζ ∈ V ∧
      ‖y ζ - y ζ₀‖ ≤ 5 / 2 * ‖w‖ * ‖ζ - ζ₀‖ ∧ 2 / 3 * ‖w‖ ^ 2 < ‖fderiv ℝ y ζ 1‖ ^ 2 ∧
        ContDiffAt ℝ 1 y ζ :=
    ((tendsto_closedBall_smallSets ζ₀).mono_left nhdsWithin_le_nhds).eventually
      (eventually_smallSets_forall.2 h3)
  have h5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 2 * r ^ 2 * Real.pi ≤
      MeasureTheory.volume.real (A ∩ closedBall ζ₀ r) := by
    filter_upwards [hd.eventually_const_lt (u := 1 / 2) (by simp), self_mem_nhdsWithin] with
      r hr (hr0 : 0 < r)
    have h6 := ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_right
      measure_closedBall_lt_top.ne) (ENNReal.mul_lt_of_lt_div hr).le
    rw [ENNReal.toReal_mul, Complex.volume_closedBall] at h6
    simpa [hr0.le, mul_assoc, measureReal_def] using h6
  have h6 : Tendsto (fun s => s / (3 * ‖w‖)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const _).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact mem_Ioi.2 (by positivity)
  filter_upwards [h6.eventually (h4.and h5), self_mem_nhdsWithin] with s ⟨h7, h8⟩ (hs : 0 < s)
  refine ⟨A ∩ closedBall ζ₀ (s / (3 * ‖w‖)), inter_subset_left, fun ζ hζ => (h7 ζ hζ.2).1,
    fun ζ hζ => ?_, ?_⟩
  · have h9 := (h7 ζ hζ.2).2.1
    have h10 := hζ.2
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (by positivity)] at h10
    rw [mem_ball, dist_eq_norm]
    nlinarith
  · have h9 : ContinuousOn (fun ζ => ‖fderiv ℝ y ζ 1‖ ^ 2) (closedBall ζ₀ (s / (3 * ‖w‖))) :=
      fun ζ hζ => ((((h7 ζ hζ).2.2.2.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        continuousAt_const).norm.pow 2).continuousWithinAt
    have h10 := setIntegral_ge_of_const_le_real (μ := MeasureTheory.volume)
      (hA.inter isClosed_closedBall.measurableSet)
      (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
      (fun ζ hζ => (h7 ζ hζ.2).2.2.1.le)
      ((h9.integrableOn_compact (isCompact_closedBall _ _)).mono_set inter_subset_right)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h10 (by norm_num))
    have h11 : s ^ 2 = 9 * ‖w‖ ^ 2 * (s / (3 * ‖w‖)) ^ 2 := by
      field_simp
      norm_num
    rw [h11]
    have h12 : 0 ≤ (s / (3 * ‖w‖)) ^ 2 := by positivity
    nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_left h8 (sq_nonneg ‖w‖)]

section Measure

variable {M : Type*} {N : ℕ} {d : Fin N → ℕ} {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M}
  {Φ : ℂ × ℂ → ℝ × M} {W : Set (ℂ × ℂ)}

/-- The part of the piece `φ j` on `A j` in the image of `W`. -/
def boxPart (A : Fin N → Set ℂ) (φ : Fin N → ℂ → ℝ × M) (Φ : ℂ × ℂ → ℝ × M) (W : Set (ℂ × ℂ))
    (j : Fin N) : Set ℂ :=
  {ζ ∈ A j | φ j ζ ∈ Φ '' W}

/-- The measure of the pieces in coordinates is a sum over the pieces. -/
theorem boxMeasure_eq (hA : ∀ j, MeasurableSet (A j)) : boxMeasure d A φ Φ W =
    ∑ j, (d j : ℝ≥0∞) • (MeasureTheory.volume.restrict (boxPart A φ Φ W j)).map (Prod.mk j) := by
  rw [boxMeasure, ← Measure.restrictₗ_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, Measure.restrictₗ_apply,
    (measurableEmbedding_prodMk_left j).restrict_map,
    Measure.restrict_restrict' (hA j), inter_comm]
  rfl

variable (hA : ∀ j, MeasurableSet (A j))

include hA

theorem ae_boxMeasure (hP : ∀ j, MeasurableSet (boxPart A φ Φ W j)) {P : Fin N × ℂ → Prop}
    (h : ∀ j, ∀ ζ ∈ boxPart A φ Φ W j, P (j, ζ)) : ∀ᵐ t ∂boxMeasure d A φ Φ W, P t := by
  rw [boxMeasure_eq hA]
  refine ae_finsetSum_measure_iff.2 fun j _ => Measure.ae_smul_measure ?_ _
  rw [(measurableEmbedding_prodMk_left j).ae_map_iff]
  exact ae_restrict_of_forall_mem (hP j) (h j)

theorem aemeasurable_boxMeasure {E : Type*} [MeasurableSpace E] {F : Fin N × ℂ → E}
    (h : ∀ j, AEMeasurable (fun ζ => F (j, ζ))
      (MeasureTheory.volume.restrict (boxPart A φ Φ W j))) :
    AEMeasurable F (boxMeasure d A φ Φ W) := by
  rw [boxMeasure_eq hA, ← Measure.sum_fintype]
  exact aemeasurable_sum_measure_iff.2 fun j =>
    ((measurableEmbedding_prodMk_left j).aemeasurable_map_iff.2 (h j)).smul_measure _

theorem integrable_boxMeasure {F : Fin N × ℂ → ℝ}
    (h : ∀ j, IntegrableOn (fun ζ => F (j, ζ)) (boxPart A φ Φ W j)) :
    Integrable F (boxMeasure d A φ Φ W) := by
  rw [boxMeasure_eq hA]
  exact integrable_finsetSum_measure.2 fun j _ =>
    ((measurableEmbedding_prodMk_left j).integrable_map_iff.2 (h j)).smul_measure (by simp)

theorem integral_boxMeasure {F : Fin N × ℂ → ℝ} (h : Integrable F (boxMeasure d A φ Φ W)) :
    ∫ t, F t ∂boxMeasure d A φ Φ W = ∑ j, d j * ∫ ζ in boxPart A φ Φ W j, F (j, ζ) := by
  rw [boxMeasure_eq hA] at h ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, (measurableEmbedding_prodMk_left j).integral_map]
  simp

theorem le_setIntegral_boxMeasure (hP : ∀ j, MeasurableSet (boxPart A φ Φ W j))
    {F : Fin N × ℂ → ℝ} (hF : ∀ t, 0 ≤ F t)
    (h : ∀ j, IntegrableOn (fun ζ => F (j, ζ)) (boxPart A φ Φ W j)) {j : Fin N} (hj : 0 < d j)
    {B : Set (Fin N × ℂ)} {T : Set ℂ} (hT : T ⊆ boxPart A φ Φ W j) (hTB : ∀ ζ ∈ T, (j, ζ) ∈ B) :
    ∫ ζ in T, F (j, ζ) ≤ ∫ t in B, F t ∂boxMeasure d A φ Φ W := by
  rw [← (measurableEmbedding_prodMk_left j).integral_map]
  refine integral_mono_measure ?_ (.of_forall hF) (integrable_boxMeasure hA h).integrableOn
  refine Measure.le_iff.2 fun E hE => ?_
  rw [(measurableEmbedding_prodMk_left j).map_apply, Measure.restrict_apply hE, boxMeasure_eq hA,
    Measure.restrict_apply (measurable_prodMk_left hE), Measure.finsetSum_apply]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
  rw [Measure.smul_apply, (measurableEmbedding_prodMk_left j).map_apply,
    Measure.restrict_apply' (hP j), smul_eq_mul]
  have h1 : Prod.mk j ⁻¹' E ∩ T ⊆ Prod.mk j ⁻¹' (E ∩ B) ∩ boxPart A φ Φ W j :=
    fun ζ hζ => ⟨⟨hζ.1, hTB ζ hζ.2⟩, hT hζ.2⟩
  exact (measure_mono h1).trans (le_mul_of_one_le_left zero_le (by exact_mod_cast hj))

end Measure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ} {W : Set (ℂ × ℂ)}

/-- Coordinates have a smooth inverse. -/
theorem IsBox.contMDiffAt_invFunOn (h : IsBox X W Φ J) (hW : IsOpen W) {x : ℝ × M}
    (hx : x ∈ Φ '' W) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ (invFunOn Φ W) x := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨Ψ, h1, h2⟩ := h.exists_leftInverse hW hp
  refine h1.congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← h.map_nhds hW hp, eventually_map]
  filter_upwards [h2, hW.mem_nhds hp] with q hq hqW
  rw [hq, h.injOn.leftInvOn_invFunOn hqW]

theorem IsBox.isOpen_image (h : IsBox X W Φ J) (hW : IsOpen W) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hVW : V ⊆ W) : IsOpen (Φ '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← h.map_nhds hW (hVW hp)]
  exact image_mem_map (hV.mem_nhds hp)

/-- **Holomorphic maps in coordinates.** -/
theorem IsBox.contDiffAt_invFunOn (h : IsBox X W Φ J) (hW : IsOpen W) {U : Set ℂ}
    {ψ : ℂ → ℝ × M} (hU : IsOpen U) (hψ : IsHolomorphicMap X U ψ) {ζ : ℂ} (hζ : ζ ∈ U)
    (hζW : ψ ζ ∈ Φ '' W) : ContDiffAt ℝ ∞ (fun ζ => invFunOn Φ W (ψ ζ)) ζ ∧
      curveDeriv (planeMap ∅ ψ) ζ = boxDeriv Φ (invFunOn Φ W (ψ ζ)) ∘L
        fderiv ℝ (fun ζ => invFunOn Φ W (ψ ζ)) ζ ∧
      fderiv ℝ (fun ζ => invFunOn Φ W (ψ ζ)) ζ I =
        J (invFunOn Φ W (ψ ζ)) (fderiv ℝ (fun ζ => invFunOn Φ W (ψ ζ)) ζ 1) := by
  have h0 := hψ.1.contMDiffAt (hU.mem_nhds hζ)
  have h1 : ContDiffAt ℝ ∞ (fun ζ => invFunOn Φ W (ψ ζ)) ζ :=
    ((h.contMDiffAt_invFunOn hW hζW).comp ζ h0).contDiffAt
  have h2 : ψ =ᶠ[𝓝 ζ] Φ ∘ fun ζ => invFunOn Φ W (ψ ζ) := by
    filter_upwards [h0.continuousAt ((h.isOpen_image hW hW subset_rfl).mem_nhds hζW)] with z hz
    exact (invFunOn_eq hz).symm
  have h3 := invFunOn_mem hζW
  have h4 : curveDeriv (planeMap ∅ ψ) ζ = boxDeriv Φ (invFunOn Φ W (ψ ζ)) ∘L
        fderiv ℝ (fun ζ => invFunOn Φ W (ψ ζ)) ζ := by
    rw [← curveDeriv_planeMap_comp hW h.contMDiffOn h3 (h1.differentiableAt (by simp))]
    exact congrArg₂ ContinuousLinearMap.prod (h2.fun_comp Prod.fst).mfderiv_eq
      (h2.fun_comp Prod.snd).mfderiv_eq
  refine ⟨h1, h4, h.injective_boxDeriv _ h3 ?_⟩
  have h5 := hψ.2 ζ hζ 1
  rw [mul_one, h4] at h5
  rw [h.boxDeriv_apply _ h3, invFunOn_eq hζW]
  exact h5

/-- A function of the coordinates with compact support, extended by zero. -/
theorem IsBox.contMDiff_indicator [T2Space M] (h : IsBox X W Φ J) (hW : IsOpen W) {f : ℂ × ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hfW : tsupport f ⊆ W) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ ((Φ '' W).indicator (f ∘ invFunOn Φ W)) ∧
      HasCompactSupport ((Φ '' W).indicator (f ∘ invFunOn Φ W)) ∧
      ∀ x ∉ Φ '' W, (Φ '' W).indicator (f ∘ invFunOn Φ W) =ᶠ[𝓝 x] 0 := by
  have h1 : IsCompact (Φ '' tsupport f) := hc.isCompact.image_of_continuousOn
    (h.contMDiffOn.continuousOn.mono hfW)
  have h2 (x : ℝ × M) (hx : x ∉ Φ '' tsupport f) : (Φ '' W).indicator (f ∘ invFunOn Φ W) x = 0 := by
    by_cases hxW : x ∈ Φ '' W
    · obtain ⟨q, hq, rfl⟩ := hxW
      rw [indicator_of_mem (mem_image_of_mem Φ hq), comp_apply, h.injOn.leftInvOn_invFunOn hq]
      exact image_eq_zero_of_notMem_tsupport fun hq' => hx (mem_image_of_mem Φ hq')
    · exact indicator_of_notMem hxW _
  have h3 (x : ℝ × M) (hx : x ∉ Φ '' W) : (Φ '' W).indicator (f ∘ invFunOn Φ W) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h1.isClosed.isOpen_compl.mem_nhds fun hx' => hx (image_mono hfW hx')] with y hy
      using h2 y hy
  refine ⟨fun x => ?_, .intro h1 h2, h3⟩
  by_cases hx : x ∈ Φ '' W
  · refine (hf.contMDiff.contMDiffAt.comp x (h.contMDiffAt_invFunOn hW hx)).congr_of_eventuallyEq ?_
    filter_upwards [(h.isOpen_image hW hW subset_rfl).mem_nhds hx] with y hy
    exact indicator_of_mem hy (f ∘ invFunOn Φ W)
  · exact contMDiffAt_const.congr_of_eventuallyEq (h3 x hx)

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {p m : Set M →₀ ℕ} {S : Set (ℝ × M)}
  {c : (ℂ → ℝ × M) → ℤ} {N : ℕ} {d : Fin N → ℕ} {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M}

namespace IsTiledCurrent

variable (ht : IsTiledCurrent d A φ α X p m S c) (h : IsBox X W Φ J) (hW : IsOpen W)

include ht h hW

theorem measurableSet_boxPart (j : Fin N) : MeasurableSet (boxPart A φ Φ W j) := by
  obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
  have h1 := hφ.1.continuousOn.isOpen_inter_preimage hU (h.isOpen_image hW hW subset_rfl)
  convert (ht.measurableSet j).inter h1.measurableSet using 1
  ext ζ
  exact ⟨fun hζ => ⟨hζ.1, hAU hζ.1, hζ.2⟩, fun hζ => ⟨hζ.1, hζ.2.2⟩⟩

theorem planeJacobian_eq {f g : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {j : Fin N}
    {ζ : ℂ} (hζ : ζ ∈ boxPart A φ Φ W j) :
    planeJacobian ((Φ '' W).indicator (f ∘ invFunOn Φ W) ∘ φ j)
        ((Φ '' W).indicator (g ∘ invFunOn Φ W) ∘ φ j) ζ =
      fderiv ℝ f (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ)) * fderiv ℝ g (inBox φ Φ W (j, ζ))
        (J (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ))) -
      fderiv ℝ f (inBox φ Φ W (j, ζ)) (J (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ))) *
        fderiv ℝ g (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ)) := by
  obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
  obtain ⟨h1, -, h2⟩ := h.contDiffAt_invFunOn hW hU hφ (hAU hζ.1) hζ.2
  have h3 {f : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
      fderiv ℝ ((Φ '' W).indicator (f ∘ invFunOn Φ W) ∘ φ j) ζ =
        fderiv ℝ f (inBox φ Φ W (j, ζ)) ∘L fderiv ℝ (fun ζ => invFunOn Φ W (φ j ζ)) ζ := by
    have h4 : (Φ '' W).indicator (f ∘ invFunOn Φ W) ∘ φ j =ᶠ[𝓝 ζ]
        f ∘ fun ζ => invFunOn Φ W (φ j ζ) := by
      filter_upwards [(hφ.1.contMDiffAt (hU.mem_nhds (hAU hζ.1))).continuousAt
        ((h.isOpen_image hW hW subset_rfl).mem_nhds hζ.2)] with z hz
      exact indicator_of_mem (show φ j z ∈ Φ '' W from hz) _
    rw [h4.fderiv_eq]
    exact fderiv_comp ζ (hf.differentiable (by simp) _) (h1.differentiableAt (by simp))
  rw [planeJacobian, h3 hf, h3 hg]
  simp only [ContinuousLinearMap.comp_apply, h2]
  rfl

/-- **Currents in coordinates** satisfy Stokes' theorem. -/
theorem isHolomorphicCycle [T2Space M] (hJ : IsNearlyStandard J K W) (hi : ∀ j, IntegrableOn
    (fun ζ => ‖boxVector φ Φ W (j, ζ)‖ ^ 2) (boxPart A φ Φ W j)) :
    IsHolomorphicCycle J W (boxMeasure d A φ Φ W) (inBox φ Φ W) (boxVector φ Φ W) := by
  have hP := ht.measurableSet_boxPart h hW
  refine ⟨aemeasurable_boxMeasure ht.measurableSet fun j => ?_,
    aemeasurable_boxMeasure ht.measurableSet fun j => (measurable_fderiv_apply_const ℝ
      (fun ζ => inBox φ Φ W (j, ζ)) 1).aemeasurable,
    ae_boxMeasure ht.measurableSet hP fun j ζ hζ => invFunOn_mem hζ.2,
    integrable_boxMeasure ht.measurableSet hi, fun f g hf hg hf' hg' hfW hgW => ?_⟩
  · obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
    exact ContinuousOn.aemeasurable (fun ζ hζ => (h.contDiffAt_invFunOn hW hU hφ (hAU hζ.1)
      hζ.2).1.continuousAt.continuousWithinAt) (hP j)
  · obtain ⟨h1, h2, h3⟩ := h.contMDiff_indicator hW hf hf' hfW
    obtain ⟨h1', h2', h3'⟩ := h.contMDiff_indicator hW hg hg' hgW
    have h4 := ht.pieceIntegral_eq_zero _ _ h1 h1' h2 h2'
    rw [integral_boxMeasure ht.measurableSet, ← h4, pieceIntegral]
    · refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (ht.measurableSet j)
        (fun ζ hζ => hζ.1 : boxPart A φ Φ W j ⊆ A j) fun ζ hζ => ?_]
      · exact setIntegral_congr_fun (hP j) fun ζ hζ => (ht.planeJacobian_eq h hW hf hg hζ).symm
      · obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
        have h5 : (Φ '' W).indicator (f ∘ invFunOn Φ W) ∘ φ j =ᶠ[𝓝 ζ] fun _ => 0 :=
          (hφ.1.contMDiffAt (hU.mem_nhds (hAU hζ.1))).continuousAt.eventually
            (h3 _ fun hx => hζ.2 ⟨hζ.1, hx⟩)
        simp [planeJacobian, h5.fderiv_eq]
    · refine integrable_boxMeasure ht.measurableSet fun j => ?_
      obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (hf'.fderiv ℝ)
      obtain ⟨C', hC'⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (hg'.fderiv ℝ)
      refine ((hi j).const_mul (9 / 4 * C * C')).mono' ?_ ?_
      · have h6 : Measurable (planeJacobian ((Φ '' W).indicator (f ∘ invFunOn Φ W) ∘ φ j)
            ((Φ '' W).indicator (g ∘ invFunOn Φ W) ∘ φ j)) := by
          unfold planeJacobian
          have h7 (f : ℂ → ℝ) (x : ℂ) := measurable_fderiv_apply_const ℝ f x
          fun_prop
        exact h6.aestronglyMeasurable.congr (ae_restrict_of_forall_mem (hP j) fun ζ hζ =>
          ht.planeJacobian_eq h hW hf hg hζ)
      · refine ae_restrict_of_forall_mem (hP j) fun ζ hζ => ?_
        have hq : inBox φ Φ W (j, ζ) ∈ W := invFunOn_mem hζ.2
        have h6 := hJ.norm_apply_le hq (boxVector φ Φ W (j, ζ))
        generalize inBox φ Φ W (j, ζ) = q, boxVector φ Φ W (j, ζ) = v at hq h6
        have h7 (v : ℂ × ℂ) := (fderiv ℝ f q).le_of_opNorm_le (hC q) v
        have h8 (v : ℂ × ℂ) := (fderiv ℝ g q).le_of_opNorm_le (hC' q) v
        have h9 := (norm_nonneg _).trans (hC q)
        have h10 := (norm_nonneg _).trans (hC' q)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h11 := mul_le_mul (h7 v) ((h8 (J q v)).trans (mul_le_mul_of_nonneg_left h6 h10))
          (norm_nonneg _) (by positivity)
        have h12 := mul_le_mul ((h7 (J q v)).trans (mul_le_mul_of_nonneg_left h6 h9)) (h8 v)
          (norm_nonneg _) (by positivity)
        linarith

/-- The area of a current is not too small near its points. -/
theorem exists_sq_le_setIntegral (hJ : IsNearlyStandard J K W) (hi : ∀ j, IntegrableOn
    (fun ζ => ‖boxVector φ Φ W (j, ζ)‖ ^ 2) (boxPart A φ Φ W j)) {q : ℂ × ℂ} (hq : q ∈ W)
    (hqS : Φ q ∈ S) {r : ℝ} (hr : 0 < r) : ∃ q' ∈ ball q r, ∀ᶠ s in 𝓝[>] (0 : ℝ), s ^ 2 ≤
      16 * ∫ t in inBox φ Φ W ⁻¹' ball q' s, ‖boxVector φ Φ W t‖ ^ 2 ∂boxMeasure d A φ Φ W := by
  obtain ⟨j, hj, h1⟩ := ht.exists_volume_pos (Φ q) hqS (Φ '' (ball q r ∩ W))
    ((h.isOpen_image hW (isOpen_ball.inter hW) inter_subset_right).mem_nhds
      (mem_image_of_mem Φ ⟨mem_ball_self hr, hq⟩))
  obtain ⟨ζ₀, ⟨hζA, ⟨q', hq', hζ⟩, h0⟩, h2⟩ := ((frequently_ae_mem_iff.2 h1.ne').and_eventually
    (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet MeasureTheory.volume
      (ht.measurableSet j))).exists
  rw [indicator_of_mem hζA, Pi.one_apply] at h2
  obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
  have hζW : φ j ζ₀ ∈ Φ '' W := ⟨q', hq'.2, hζ⟩
  obtain ⟨h3, h4, h5⟩ := h.contDiffAt_invFunOn hW hU hφ (hAU hζA) hζW
  have h6 : invFunOn Φ W (φ j ζ₀) = q' := hζ ▸ h.injOn.leftInvOn_invFunOn hq'.2
  refine ⟨q', hq'.1, ?_⟩
  have h7 : fderiv ℝ (fun ζ => invFunOn Φ W (φ j ζ)) ζ₀ 1 ≠ 0 := by
    intro h7
    refine h0 (h4.trans (ContinuousLinearMap.ext fun u => ?_))
    have h8 : u = u.re • 1 + u.im • I := by simp
    rw [ContinuousLinearMap.comp_apply, h8, map_add, map_smul, map_smul, h5, h7]
    simp
  filter_upwards [eventually_sq_le_setIntegral (ht.measurableSet j) h3 h7
    (h5 ▸ hJ.norm_apply_le (h6 ▸ hq'.2) _) h2 ((hφ.1.contMDiffAt (hU.mem_nhds
      (hAU hζA))).continuousAt ((h.isOpen_image hW hW subset_rfl).mem_nhds hζW))] with
    s ⟨T, hTA, hTV, hTs, hs⟩
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact le_setIntegral_boxMeasure (B := inBox φ Φ W ⁻¹' ball q' s)
    (F := fun t => ‖boxVector φ Φ W t‖ ^ 2) ht.measurableSet (ht.measurableSet_boxPart h hW)
    (fun _ => by positivity) hi hj (fun ζ hζ => ⟨hTA hζ, hTV hζ⟩) fun ζ hζ => h6 ▸ hTs hζ

/-- **The area** of a current in coordinates. -/
theorem integral_sq_le (hX : IsTamedStructure α X) {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ)
    (h0 : ∀ x w, 0 ≤ tamingForm α 1 K x w (X x w)) (h1 : ∀ q ∈ W, ∀ v, μ * ‖v‖ ^ 2 ≤
      tamingForm α 1 K (Φ q).2 (boxDeriv Φ q v) (X (Φ q).2 (boxDeriv Φ q v)))
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ ∞ f) (ha : ∀ᶠ s in atBot, f s = a)
    (hb : ∀ᶠ s in atTop, f s = b) (hf' : ∀ s, 0 ≤ deriv f s ∧ K * deriv f s ≤ f s)
    (hfW : ∀ q ∈ W, κ ≤ deriv f (Φ q).1) :
    (∀ j, IntegrableOn (fun ζ => ‖boxVector φ Φ W (j, ζ)‖ ^ 2) (boxPart A φ Φ W j)) ∧
      ∫ t, ‖boxVector φ Φ W t‖ ^ 2 ∂boxMeasure d A φ Φ W ≤
        (κ * μ)⁻¹ * (b * action α p - a * action α m) := by
  obtain ⟨h2, h3⟩ := ht.pieceIntegral_eq f a b hf ha hb
  have hP := ht.measurableSet_boxPart h hW
  have h4 (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ A j) : deriv f (φ j ζ).1 * tamingForm α 1 K (φ j ζ).2
      (curveDeriv (planeMap ∅ (φ j)) ζ 1) (X (φ j ζ).2 (curveDeriv (planeMap ∅ (φ j)) ζ 1)) ≤
        tamingDensity α (fun x => deriv f x.1) (fun x => f x.1) (φ j) ζ := by
    obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
    have h4 := hφ.2 ζ (hAU hζ) 1
    rw [mul_one] at h4
    rw [tamingDensity, h4, tamingForm, tamingForm]
    have h5 := hX.extDeriv_nonneg (φ j ζ).2 (curveDeriv (planeMap ∅ (φ j)) ζ 1)
    have h6 := mul_le_mul_of_nonneg_right (hf' (φ j ζ).1).2 h5
    linarith
  have h5 (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ boxPart A φ Φ W j) : ‖boxVector φ Φ W (j, ζ)‖ ^ 2 ≤
      (κ * μ)⁻¹ * tamingDensity α (fun x => deriv f x.1) (fun x => f x.1) (φ j) ζ := by
    obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
    obtain ⟨-, h6, -⟩ := h.contDiffAt_invFunOn hW hU hφ (hAU hζ.1) hζ.2
    have h7 := h1 _ (invFunOn_mem hζ.2) (boxVector φ Φ W (j, ζ))
    have h8 := hfW _ (invFunOn_mem hζ.2)
    have h9 := h4 j ζ hζ.1
    have h10 : boxDeriv Φ (invFunOn Φ W (φ j ζ)) (boxVector φ Φ W (j, ζ)) =
        curveDeriv (planeMap ∅ (φ j)) ζ 1 := (DFunLike.congr_fun h6 1).symm
    rw [invFunOn_eq hζ.2] at h8
    rw [h10, invFunOn_eq hζ.2] at h7
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (h9.trans' (mul_le_mul h8 h7 (by positivity) (hf' _).1))
    exact (by ring : _ = _).le
  have h6 (j : Fin N) : boxPart A φ Φ W j ⊆ A j := fun ζ hζ => hζ.1
  have h7 (j : Fin N) : IntegrableOn (fun ζ => ‖boxVector φ Φ W (j, ζ)‖ ^ 2)
      (boxPart A φ Φ W j) :=
    (((h2 j).mono_set (h6 j)).const_mul (κ * μ)⁻¹).mono' ((measurable_fderiv_apply_const ℝ
      (fun ζ => inBox φ Φ W (j, ζ)) 1).norm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem (hP j) fun ζ hζ => by simpa using h5 j ζ hζ)
  refine ⟨h7, ?_⟩
  rw [integral_boxMeasure ht.measurableSet (integrable_boxMeasure ht.measurableSet h7), ← h3,
    pieceIntegral, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm, ← integral_const_mul (κ * μ)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (setIntegral_mono_on (h7 j) (((h2 j).mono_set (h6 j)).const_mul _) (hP j) (h5 j)).trans ?_
  refine setIntegral_mono_set ((h2 j).const_mul _) (ae_restrict_of_forall_mem (ht.measurableSet j)
    fun ζ hζ => ?_) (h6 j).eventuallyLE
  exact mul_nonneg (by positivity) ((mul_nonneg (hf' _).1 (h0 _ _)).trans (h4 j ζ hζ))

end IsTiledCurrent

end EmbeddedContact
