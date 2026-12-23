/-
The masses of thick forms in slabs.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FlatStep
import Canon.Lemmas.EmbeddedContact.ThickCurve.Volume
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxMeasure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RaisedForm

/-!
# The masses of thick forms

Finitely many boxes cover a slab. So the components of thick forms have bounded integrals over the
slab, and the integrals of their negative parts tend to zero.

## Main results

* `EmbeddedContact.exists_lintegral_le_sum`: integrals over compact sets and integrals in boxes.
* `EmbeddedContact.exists_lintegral_apply_le`: the components.
* `EmbeddedContact.tendsto_lintegral_neg`: the negative parts.
-/

open Filter Manifold MeasureTheory Metric Module Set Topology FarFloer.Taubes
open FurtherProofs.InstantonKnot (cylinderFrame)
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}
include he

/-- The integral over the image of a box is at most a multiple of the integral in coordinates. -/
theorem IsBox.exists_lintegral_image_le {Φ : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {W K : Set (ℂ × ℂ)} (h : IsBox X W Φ J) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ≥0, ∀ u : ℝ × M → ℝ≥0∞,
      ∫⁻ q in Φ '' K, u q ∂(MeasureTheory.volume.prod (frameVolume e)) ≤
        C * ∫⁻ p in K, u (Φ p) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_det_boxMatrix he hW h.contMDiffOn).mono hKW)
  refine ⟨C.toNNReal, fun u => ?_⟩
  have h1 := (map_withDensity_boxMatrix he hW h.contMDiffOn hK.measurableSet hKW
    (h.injOn.mono hKW) fun p hp => h.injective_boxDeriv p (hKW hp)).2
  have h2 : (MeasureTheory.volume.restrict K).withDensity
      (fun p => ENNReal.ofReal |(boxMatrix he Φ p).det|) ≤
        (C.toNNReal : ℝ≥0∞) • MeasureTheory.volume.restrict K := by
    rw [← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact ENNReal.ofReal_le_ofReal (hC p hp)
  rw [← h1]
  exact (lintegral_map_le _ _).trans ((lintegral_mono' h2 le_rfl).trans_eq
    (lintegral_smul_measure _ _))

/-- **Integrals over compact sets** are bounded by the integrals in finitely many boxes. -/
theorem exists_lintegral_le_sum {Q : Set (ℝ × M)} (hQ : IsCompact Q)
    {Φ : ℝ × M → ℂ × ℂ → ℝ × M} {J : ℝ × M → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (h : ∀ x, IsBox X (ball 0 1) (Φ x) (J x)) (h0 : ∀ x, Φ x 0 = x) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) : ∃ (T : Finset (ℝ × M)) (C : ℝ≥0), ∀ u : ℝ × M → ℝ≥0∞,
      ∫⁻ q in Q, u q ∂(MeasureTheory.volume.prod (frameVolume e)) ≤
        C * ∑ x ∈ T, ∫⁻ p in closedBall 0 r, u (Φ x p) := by
  have h1 (x : ℝ × M) : Φ x '' closedBall 0 r ∈ 𝓝 x := by
    have := image_mem_map (m := Φ x) (closedBall_mem_nhds (0 : ℂ × ℂ) hr)
    rwa [(h x).map_nhds isOpen_ball (mem_ball_self one_pos), h0] at this
  obtain ⟨T, -, hT⟩ := hQ.elim_nhds_subcover _ fun x _ => h1 x
  choose C hC using fun x => (h x).exists_lintegral_image_le he isOpen_ball
    (isCompact_closedBall 0 r) (closedBall_subset_ball hr1)
  refine ⟨T, ∑ x ∈ T, C x, fun u => ?_⟩
  have h2 : ⋃ x ∈ T, Φ x '' closedBall 0 r = ⋃ x : T, Φ x '' closedBall 0 r :=
    biUnion_eq_iUnion _ _
  calc _ ≤ ∫⁻ q in ⋃ x : T, Φ x '' closedBall 0 r, u q
          ∂(MeasureTheory.volume.prod (frameVolume e)) := lintegral_mono_set (h2 ▸ hT)
    _ ≤ ∑ x : T, ∫⁻ q in Φ x '' closedBall 0 r, u q ∂(MeasureTheory.volume.prod (frameVolume e)) :=
        (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
    _ = ∑ x ∈ T, ∫⁻ q in Φ x '' closedBall 0 r, u q ∂(MeasureTheory.volume.prod (frameVolume e)) :=
        Finset.sum_coe_sort T fun x =>
          ∫⁻ q in Φ x '' closedBall 0 r, u q ∂(MeasureTheory.volume.prod (frameVolume e))
    _ ≤ ∑ x ∈ T, (∑ x ∈ T, C x : ℝ≥0) * ∫⁻ p in closedBall 0 r, u (Φ x p) := by
        refine Finset.sum_le_sum fun x hx => (hC x u).trans ?_
        gcongr
        exact Finset.single_le_sum (fun _ _ => zero_le) hx
    _ = _ := Finset.mul_sum _ _ _ |>.symm

variable {Z : ℕ → Set (ℝ × M)} {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ} {a : ℕ → ℝ}

variable [CompactSpace M] (h : ∀ x, IsThickFormAt X Z τ a x) (R : ℝ)
include h

/-- **The components** of thick forms have bounded integrals over slabs. -/
theorem exists_lintegral_apply_le : ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ i j,
    ∫⁻ q in Icc (-R) R ×ˢ univ,
      ‖τ n (raise (a n) q) ![cylinderFrame e i q, cylinderFrame e j q]‖ₑ
        ∂(MeasureTheory.volume.prod (frameVolume e)) ≤ C := by
  choose K ε Φ J hbox h0 hJ hns hε hε0 hth using h
  simp only [boxForm_raise] at hth
  obtain ⟨T, C, hC⟩ := exists_lintegral_le_sum he
    ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) hbox h0 one_half_pos one_half_lt_one
  choose b hb using fun x => (isCompact_closedBall (0 : ℂ × ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((continuousOn_pi.2 (continuousOn_boxFrame he isOpen_ball (hbox x).contMDiffOn
      (hbox x).injective_boxDeriv)).mono (closedBall_subset_ball one_half_lt_one))
  refine ⟨C * ∑ x ∈ T, (b x * b x * K x).toNNReal, ?_⟩
  filter_upwards [(Finset.eventually_all T).2 fun x _ => hth x] with n hn i j
  refine (hC _).trans ?_
  rw [ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum]
  gcongr with x hx
  obtain ⟨h1, h2⟩ := hn x hx
  set σ := boxForm (Φ x) fun q => τ n (raise (a n) q)
  have hb0 : 0 ≤ b x := (norm_nonneg _).trans (hb x 0 (mem_closedBall_self (by norm_num)))
  have h3 : ∀ p ∈ closedBall (0 : ℂ × ℂ) (1 / 2), ‖τ n (raise (a n) (Φ x p))
      ![cylinderFrame e i (Φ x p), cylinderFrame e j (Φ x p)]‖ₑ ≤
        ENNReal.ofReal (b x * b x) * ‖σ p‖ₑ := fun p hp => by
    have hp1 := closedBall_subset_ball one_half_lt_one hp
    have h4 := boxForm_apply (fun q => τ n (raise (a n) q)) (Φ x) p (boxFrame he (Φ x) p i)
      (boxFrame he (Φ x) p j)
    rw [boxDeriv_boxFrame he ((hbox x).injective_boxDeriv p hp1),
      boxDeriv_boxFrame he ((hbox x).injective_boxDeriv p hp1)] at h4
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← h4]
    refine ((σ p).le_opNorm _).trans ?_
    rw [Fin.prod_univ_two, mul_comm]
    gcongr
    exacts [(norm_le_pi_norm _ i).trans (hb x p hp), (norm_le_pi_norm _ j).trans (hb x p hp)]
  refine (setLIntegral_mono' measurableSet_closedBall h3).trans ?_
  change _ ≤ ENNReal.ofReal (b x * b x * K x)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (mul_nonneg hb0 hb0)]
  gcongr
  refine (lintegral_mono_set (closedBall_subset_ball one_half_lt_one)).trans ?_
  rw [← ofReal_integral_norm_eq_lintegral_enorm h1.integrableOn]
  exact ENNReal.ofReal_le_ofReal h2

/-- **The negative parts** of thick forms tend to zero. -/
theorem tendsto_lintegral_neg : Tendsto (fun n => ∫⁻ q in Icc (-R) R ×ˢ univ,
    ENNReal.ofReal (-τ n (raise (a n) q) ![(1, 0), X q.2 (1, 0)])
      ∂(MeasureTheory.volume.prod (frameVolume e))) atTop (𝓝 0) := by
  choose K ε Φ J hbox h0 hJ hns hε hε0 hth using h
  simp only [boxForm_raise] at hth
  obtain ⟨T, C, hC⟩ := exists_lintegral_le_sum he
    ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) hbox h0 one_half_pos one_half_lt_one
  choose b hb using fun x => (isCompact_closedBall (0 : ℂ × ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((continuousOn_boxFrame he isOpen_ball (hbox x).contMDiffOn
      (hbox x).injective_boxDeriv 0).mono (closedBall_subset_ball one_half_lt_one))
  choose A hA using fun x => exists_volume_le (K x)
  have hlim : Tendsto (fun n => C * ∑ x ∈ T,
      ENNReal.ofReal (|K x| * b x ^ 2 * (|A x| * K x) * ε x n)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (tendsto_finsetSum T fun x _ =>
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((hε0 x).const_mul (|K x| * b x ^ 2 * (|A x| * K x)))) (.inr ENNReal.coe_ne_top)
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  have h1 (x : ℝ × M) : ∀ᶠ n in atTop, 3 / 4 + A x * ε x n < 1 := by
    have h2 := ((hε0 x).const_mul (A x)).const_add (3 / 4)
    exact h2.eventually_lt_const (by norm_num)
  filter_upwards [(Finset.eventually_all T).2 fun x _ => hth x,
    (Finset.eventually_all T).2 fun x _ => h1 x] with n hn hn1
  refine (hC _).trans ?_
  gcongr with x hx
  obtain ⟨h2, h3⟩ := hn x hx
  set σ := boxForm (Φ x) fun q => τ n (raise (a n) q)
  set Z₁ := {p | raise (a n) (Φ x p) ∈ Z n}
  have hb0 : 0 ≤ b x := (norm_nonneg _).trans (hb x 0 (mem_closedBall_self (by norm_num)))
  have h4 : ∀ p ∈ closedBall (0 : ℂ × ℂ) (1 / 2),
      ENNReal.ofReal (-τ n (raise (a n) (Φ x p)) ![(1, 0), X (Φ x p).2 (1, 0)]) ≤
        Z₁.indicator (fun _ => ENNReal.ofReal (|K x| / ε x n * b x ^ 2)) p := fun p hp => by
    have hp1 := closedBall_subset_ball one_half_lt_one hp
    have h5 := boxForm_apply (fun q => τ n (raise (a n) q)) (Φ x) p (boxFrame he (Φ x) p 0)
      (J x p (boxFrame he (Φ x) p 0))
    rw [(hbox x).boxDeriv_apply p hp1,
      boxDeriv_boxFrame he ((hbox x).injective_boxDeriv p hp1)] at h5
    have h6 : τ n (raise (a n) (Φ x p)) ![(1, 0), X (Φ x p).2 (1, 0)] =
        σ p ![boxFrame he (Φ x) p 0, J x p (boxFrame he (Φ x) p 0)] := h5.symm
    rw [h6]
    by_cases hp2 : p ∈ Z₁
    · rw [indicator_of_mem hp2]
      refine ENNReal.ofReal_le_ofReal ((neg_le.1 (h2.neg_le p hp1 _)).trans ?_)
      have := hε x n
      gcongr
      exacts [le_abs_self _, hb x p hp]
    · rw [indicator_of_notMem hp2, h2.eq_zero p hp1 hp2]
      simp
  refine (setLIntegral_mono' measurableSet_closedBall h4).trans ?_
  refine (lintegral_indicator_const_le _ _).trans ?_
  rw [Measure.restrict_apply' measurableSet_closedBall]
  have h5 : MeasureTheory.volume (Z₁ ∩ closedBall (0 : ℂ × ℂ) (1 / 2)) ≤
      ENNReal.ofReal (|A x| * ε x n ^ 2 * K x) := by
    refine (measure_mono (inter_subset_inter_right _ (closedBall_subset_ball
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)))).trans ?_
    rw [← ofReal_measureReal (measure_inter_lt_top_of_right_ne_top measure_ball_lt_top.ne).ne]
    refine ENNReal.ofReal_le_ofReal ((hA x _ _ _ _ _ (hε x n) h2 0 (3 / 4) (by norm_num)
      (closedBall_subset_ball (hn1 x hx))).trans ?_)
    gcongr
    · exact le_abs_self _
    · exact (setIntegral_mono_set h2.integrableOn.norm (.of_forall fun _ => norm_nonneg _)
        (ball_subset_ball (hn1 x hx).le).eventuallyLE).trans h3
  refine (mul_le_mul_right h5 _).trans_eq ?_
  have := hε x n
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end EmbeddedContact
