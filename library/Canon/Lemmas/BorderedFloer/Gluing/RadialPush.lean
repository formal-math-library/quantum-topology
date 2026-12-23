/-
Pushing a bordered diagram out of a disc about its puncture.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Curves

/-!
# The outside of a disc about the puncture

Along the radii the punctured surface retracts on the outside of the open disc of radius `1/2`,
so complements of sets that are made of radii near the puncture stay connected there.

## Main results

* `BorderedFloer.Gluing.isPreconnected_outside`: the connectedness outside the disc.
* `BorderedFloer.Gluing.alphaSet_radial`, `BorderedFloer.Gluing.betaSet_radial`: both families of
  curves are made of radii there.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer

noncomputable section

namespace BorderedFloer.Gluing

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- Near the puncture the set is made of radii. -/
def IsRadial (A : Set H.Surface) : Prop :=
  ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ∀ c : ℝ, 0 < c → (c : ℂ) * z ∈ ball (0 : ℂ) 1 →
    (H.endChart.symm ((c : ℂ) * z) ∈ A ↔ H.endChart.symm z ∈ A)

open Classical in
/-- The retraction along the radii on the outside of the disc of radius `1/2`. -/
def radialPush (x : H.Surface) : H.Surface :=
  if x ∈ H.endChart.source then
    H.endChart.symm (((max 1 (1 / (2 * ‖H.endChart x‖)) : ℝ) : ℂ) * H.endChart x)
  else x

/-- The size of the pushed coordinate. -/
theorem norm_push {z : ℂ} (hz : z ≠ 0) :
    ‖((max 1 (1 / (2 * ‖z‖)) : ℝ) : ℂ) * z‖ = max ‖z‖ (1 / 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
    max_mul_of_nonneg _ _ (norm_nonneg z), one_mul]
  congr 1
  field_simp

/-- The retraction fixes the outside of the disc. -/
theorem radialPush_of_notMem {x : H.Surface} (hx : x ∉ H.endChart.symm '' ball 0 (1 / 2)) :
    radialPush H x = x := by
  by_cases hs : x ∈ H.endChart.source
  · have hn : 1 / 2 ≤ ‖H.endChart x‖ := not_lt.1 fun h =>
      hx ⟨_, mem_ball_zero_iff.2 h, H.endChart.left_inv hs⟩
    rw [radialPush, if_pos hs, max_eq_left, Complex.ofReal_one, one_mul, H.endChart.left_inv hs]
    rw [div_le_one (by linarith)]
    linarith
  · rw [radialPush, if_neg hs]

/-- The coordinate of a point of the punctured chart. -/
theorem chart_ne_zero {x : H.Surface} (hx : x ∈ H.endChart.source) (hne : x ≠ H.puncture) :
    H.endChart x ≠ 0 := fun h => hne (H.endChart.injOn hx H.endChart_spec.1
      (h.trans H.endChart_spec.2.1.symm))

theorem push_mem_ball {x : H.Surface} (hx : x ∈ H.endChart.source) (hne : x ≠ H.puncture) :
    ((max 1 (1 / (2 * ‖H.endChart x‖)) : ℝ) : ℂ) * H.endChart x ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_push (chart_ne_zero H hx hne)]
  exact max_lt (mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hx))
    (by norm_num)

/-- The retraction is continuous off the puncture. -/
theorem continuousOn_radialPush : ContinuousOn (radialPush H) {H.puncture}ᶜ := by
  intro x hne
  refine ContinuousAt.continuousWithinAt ?_
  have htgt := H.endChart_spec.2.2.1
  by_cases hs : x ∈ H.endChart.source
  · have hz := chart_ne_zero H hs hne
    have h1 : ContinuousAt
        (fun w : ℂ => ((max 1 (1 / (2 * ‖w‖)) : ℝ) : ℂ) * w) (H.endChart x) := by
      fun_prop (disch := simp [hz])
    refine ((H.endChart.continuousAt_symm (htgt ▸ push_mem_ball H hs hne)).comp
      (h1.comp (H.endChart.continuousAt hs))).congr ?_
    filter_upwards [H.endChart.open_source.mem_nhds hs] with y hy
    simp [radialPush, hy]
  · have hK : IsClosed (H.endChart.symm '' closedBall 0 (1 / 2)) :=
      ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
        (H.endChart.continuousOn_symm.mono (by
          rw [htgt]; exact closedBall_subset_ball (by norm_num)))).isClosed
    refine continuousAt_id.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds
      (notMem_disc H hs (closedBall_subset_ball (by norm_num)))] with y hy
    exact (radialPush_of_notMem H fun h => hy (image_mono ball_subset_closedBall h)).symm

/-- Off the disc the complement of a set made of radii is connected if it is on the punctured
surface. -/
theorem isPreconnected_outside {A : Set H.Surface} (hA : IsRadial H A)
    (hU : IsPreconnected ({H.puncture} ∪ A)ᶜ) :
    IsPreconnected ((H.endChart.symm '' ball 0 (1 / 2))ᶜ \ A) := by
  have himg : radialPush H '' ({H.puncture} ∪ A)ᶜ =
      (H.endChart.symm '' ball 0 (1 / 2))ᶜ \ A := by
    refine subset_antisymm ?_ fun x hx => ⟨x, ?_, radialPush_of_notMem H hx.1⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hne : x ≠ H.puncture := fun h => hx (.inl h)
      have hA' : x ∉ A := fun h => hx (.inr h)
      by_cases hs : x ∈ H.endChart.source
      · have hb := push_mem_ball H hs hne
        have hz := chart_ne_zero H hs hne
        simp only [radialPush, if_pos hs]
        refine ⟨fun h => ?_, fun h => hA' ?_⟩
        · obtain ⟨w, hw, hwe⟩ := h
          have := H.endChart.symm.injOn (x₁ := w) (mem_endChart_target H
            ((mem_ball_zero_iff.1 hw).trans (by norm_num)))
            (mem_endChart_target H (mem_ball_zero_iff.1 hb)) hwe
          rw [mem_ball_zero_iff, this, norm_push hz] at hw
          exact hw.not_ge (le_max_right _ _)
        · have h1 := (hA (H.endChart x) (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs) hz _
            (zero_lt_one.trans_le (le_max_left _ _)) hb).1 h
          rwa [H.endChart.left_inv hs] at h1
      · simp only [radialPush, if_neg hs]
        exact ⟨notMem_disc H hs (ball_subset_ball (by norm_num)), hA'⟩
    · rintro (h | h)
      · exact hx.1 ((mem_singleton_iff.1 h).symm ▸ puncture_mem H (by norm_num))
      · exact hx.2 h
  rw [← himg]
  exact hU.image _ ((continuousOn_radialPush H).mono fun x hx h => hx (.inl h))

/-- The β-circles stay off the chart. -/
theorem betaSet_radial : IsRadial H H.betaSet := by
  have h : ∀ z ∈ ball (0 : ℂ) 1, H.endChart.symm z ∉ H.betaSet := fun z hz hb => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj
      (H.endChart.map_target (mem_endChart_target H (mem_ball_zero_iff.1 hz)))
  exact fun z hz _ c _ hcz => iff_of_false (h _ hcz) (h z hz)

/-- The α-curves are rays in the chart. -/
theorem alphaSet_radial : IsRadial H H.alphaSet := by
  intro z hz hz0 c hc hcz
  have hb : ∀ w ∈ ball (0 : ℂ) 1, H.endChart.symm w ∉ H.betaSet := fun w hw h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj
      (H.endChart.map_target (mem_endChart_target H (mem_ball_zero_iff.1 hw)))
  have hc0 : (c : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hz0
  have h1 := DomainFiniteness.symm_mem_curves_iff H hcz hc0
  have h2 := DomainFiniteness.symm_mem_curves_iff H hz hz0
  simp only [mem_union, hb _ hcz, hb z hz, or_false] at h1 h2
  rw [h1, h2]
  refine exists_congr fun q => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul, mul_assoc,
    mul_right_inj' (Complex.ofReal_ne_zero.2 hc.ne')]

end BorderedFloer.Gluing
