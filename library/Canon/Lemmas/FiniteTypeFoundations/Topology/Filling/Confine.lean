/-
Tubes confined to an open set and carried by maps smooth there.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Confined tubes

A smooth tube which maps the parameters of a tube into an open set agrees near them with a smooth
tube with all its values in the set.  A map smooth on the set then carries it to a smooth tube
along the image of the framed curve.

## Main results

* `FiniteTypeFoundations.exists_confined`, `FiniteTypeFoundations.IsTubeAlong.map`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- **Confining a tube.**  The new tube has the same germ on `[0, 1] × closedBall 0 2` and, if
the old one has period one on the discs of radius four, at all times. -/
theorem exists_confined {L : ℝ × ℂ → Space} (hL : ContDiff ℝ ∞ L) {U : Set Space} (hU : IsOpen U)
    (hLU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → L (t, w) ∈ U) :
    (∃ L', ContDiff ℝ ∞ L' ∧ (∀ p, L' p ∈ U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → L' =ᶠ[𝓝 (t, w)] L) ∧
    ((∀ t w, ‖w‖ ≤ 4 → L (t + 1, w) = L (t, w)) → ∃ L', ContDiff ℝ ∞ L' ∧ (∀ p, L' p ∈ U) ∧
      (∀ t w, L' (t + 1, w) = L' (t, w)) ∧ ∀ t w, ‖w‖ ≤ 2 → L' =ᶠ[𝓝 (t, w)] L) := by
  obtain ⟨η₀, hη₀, hsub₀⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 2)).exists_cthickening_subset_open
      (hU.preimage hL.continuous) fun p hp => hLU p.1 hp.1 p.2 (mem_closedBall_zero_iff.1 hp.2)
  set η := min η₀ 1 with hηdef
  have hη : 0 < η := lt_min hη₀ one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hsub := (cthickening_mono (min_le_left η₀ 1) _).trans hsub₀
  let b : ContDiffBump (0 : ℂ) := ⟨2 + η / 3, 2 + 2 * η / 3, by linarith, by linarith⟩
  let c : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + η / 3, 1 / 2 + 2 * η / 3, by linarith, by linarith⟩
  have hb : ∀ w : ℂ, ‖b w • w‖ ≤ 2 + 2 * η / 3 := fun w => by
    by_cases h : ‖w‖ < 2 + 2 * η / 3
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h.le
    · rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 h), zero_smul, norm_zero]
      linarith
  have hc : ∀ t : ℝ, |1 / 2 + c t * (t - 1 / 2) - 1 / 2| ≤ 1 / 2 + 2 * η / 3 := fun t => by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg c.nonneg]
    by_cases h : |t - 1 / 2| < 1 / 2 + 2 * η / 3
    · exact (mul_le_of_le_one_left (abs_nonneg _) c.le_one).trans h.le
    · rw [c.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h), zero_mul]
      linarith
  have hin : ∀ (s : ℝ) (w : ℂ), |s - 1 / 2| ≤ 1 / 2 + 2 * η / 3 → L (s, b w • w) ∈ U :=
      fun s w hs => by
    refine hsub ?_
    have hs' := abs_le.1 hs
    obtain ⟨s₀, hs₀, hd⟩ : ∃ s₀ ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ η := by
      rcases le_total s 0 with h | h
      · exact ⟨0, left_mem_Icc.2 zero_le_one, abs_le.2 ⟨by linarith, by linarith⟩⟩
      rcases le_total 1 s with h' | h'
      · exact ⟨1, right_mem_Icc.2 zero_le_one, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨s, ⟨h, h'⟩, by simp [hη.le]⟩
    obtain ⟨v, hv, hdv⟩ : ∃ v ∈ closedBall (0 : ℂ) 2, ‖b w • w - v‖ ≤ η := by
      set u := b w • w
      by_cases h : ‖u‖ ≤ 2
      · exact ⟨u, mem_closedBall_zero_iff.2 h, by simp [hη.le]⟩
      · have hu : 0 < ‖u‖ := lt_trans two_pos (not_le.1 h)
        refine ⟨(2 / ‖u‖) • u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hu.ne']
        · rw [show u - (2 / ‖u‖) • u = (1 - 2 / ‖u‖) • u by rw [sub_smul, one_smul], norm_smul,
            Real.norm_eq_abs,
            abs_of_nonneg (by rw [sub_nonneg, div_le_one hu]; exact (not_le.1 h).le), sub_mul,
            one_mul, div_mul_cancel₀ _ hu.ne']
          linarith [hb w]
    refine mem_cthickening_of_dist_le _ (s₀, v) _ _ ⟨hs₀, hv⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_le hd hdv
  have hbs : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p.2 • p.2 :=
    (b.contDiff.comp contDiff_snd).smul contDiff_snd
  have hbeq : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → ∀ᶠ p in 𝓝 (t, w), b p.2 • p.2 = p.2 := fun t w hw => by
    have : ∀ᶠ p in 𝓝 (t, w), dist p.2 (0 : ℂ) ≤ 2 + η / 3 := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℂ => ‖p.2‖)
          continuous_const).mem_nhds
        (show (t, w) ∈ {p : ℝ × ℂ | ‖p.2‖ < 2 + η / 3} from
          (by linarith : ‖w‖ < 2 + η / 3))] with p hp
      rw [dist_zero_right]
      exact le_of_lt hp
    filter_upwards [this] with p hp
    rw [b.one_of_mem_closedBall hp, one_smul]
  refine ⟨⟨fun p => L (1 / 2 + c p.1 * (p.1 - 1 / 2), b p.2 • p.2), ?_,
    fun p => hin _ _ (hc p.1), fun t ht w hw => ?_⟩, fun hper => ?_⟩
  · exact hL.comp ((contDiff_const.add ((c.contDiff.comp contDiff_fst).mul
      (contDiff_fst.sub contDiff_const))).prodMk hbs)
  · filter_upwards [hbeq t w hw,
      (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℂ => |p.1 - 1 / 2|)
          continuous_const).mem_nhds
        (show (t, w) ∈ {p : ℝ × ℂ | |p.1 - 1 / 2| < 1 / 2 + η / 3} from
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - 1 / 2| < _))] with p hp hp'
    rw [hp, c.one_of_mem_closedBall
        (show dist p.1 _ ≤ _ by rw [Real.dist_eq]; exact le_of_lt hp'),
      one_mul, add_sub_cancel]
  · refine ⟨fun p => L (p.1, b p.2 • p.2), hL.comp (contDiff_fst.prodMk hbs), fun p => ?_,
      fun t w => hper t _ ((hb w).trans (by linarith)), fun t w hw => ?_⟩
    · have hp : Function.Periodic (fun s => L (s, b p.2 • p.2)) 1 := fun s =>
        hper s _ ((hb p.2).trans (by linarith))
      show L (p.1, b p.2 • p.2) ∈ U
      rw [← show L (Int.fract p.1, b p.2 • p.2) = L (p.1, b p.2 • p.2) by
        simpa using hp.sub_int_mul_eq (x := p.1) ⌊p.1⌋]
      exact hin _ _ (abs_le.2 ⟨by linarith [Int.fract_nonneg p.1],
        by linarith [Int.fract_lt_one p.1]⟩)
    · filter_upwards [hbeq t w hw] with p hp
      rw [hp]

/-- A tube with the germ of a tube along a framed curve is one. -/
theorem IsTubeAlong.congr {γ v : ℝ → Space} {s : Set ℝ} {L L' : ℝ × ℂ → Space}
    (h : IsTubeAlong γ v s L) (hL' : ContDiff ℝ ∞ L')
    (he : ∀ t ∈ s, L' =ᶠ[𝓝 (t, 0)] L) : IsTubeAlong γ v s L' :=
  ⟨hL', fun t ht => ⟨(he t ht).self_of_nhds.trans (h.2 t ht).1, by
    rw [(he t ht).fderiv_eq]; exact (h.2 t ht).2⟩⟩

/-- **A tube carried by a map** smooth at all its values is a tube along the image. -/
theorem IsTubeAlong.map {γ v γ' v' : ℝ → Space} {s : Set ℝ} {L : ℝ × ℂ → Space}
    (h : IsTubeAlong γ v s L) {F : Space → Space} (hF : ∀ p, ContDiffAt ℝ ∞ F (L p))
    (hγ : ∀ t ∈ s, γ' t = F (γ t) ∧ deriv γ' t = fderiv ℝ F (γ t) (deriv γ t) ∧
      v' t = fderiv ℝ F (γ t) (v t)) :
    IsTubeAlong γ' v' s (F ∘ L) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun p => (hF p).comp p h.1.contDiffAt, fun t ht => ?_⟩
  obtain ⟨h0, c, d, hc, hd⟩ := h.2 t ht
  obtain ⟨e₀, e₁, e₂⟩ := hγ t ht
  refine ⟨by rw [Function.comp_apply, h0, e₀], c, d, hc, ?_⟩
  rw [fderiv_comp (t, (0 : ℂ)) ((hF _).differentiableAt (by simp))
    ((h.1.differentiable (by simp)) _), ContinuousLinearMap.comp_apply, hd, h0, map_add, map_smul,
    map_smul, e₁, e₂]

end FiniteTypeFoundations

end
