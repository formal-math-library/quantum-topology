/-
The largest value of a function on a curve.
-/
import Canon.Lemmas.BareCurves.Index
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The largest value of a function on a curve

The largest value of a function on a curve is a number that depends on the image of the curve only.
It is continuous, and differentiable along families of curves if it is taken at one point only.

## Main definition

* `BareCurves.maxValue f u`: the largest value of `f` on `u`.

## Main results

* `hasStrictFDerivAt_iSup`: the largest value of a function with parameters is differentiable.
* `BareCurves.tendsto_maxValue`: the largest value is continuous.
* `BareCurves.exists_forall_lt`: functions with a given derivative that are largest at a given point
  of a curve.
-/

open Asymptotics Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

section Parameters

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Type*} [TopologicalSpace S]
  [CompactSpace S]

/-- **The largest value** of a function with parameters is differentiable where it is taken at one
point only. -/
theorem hasStrictFDerivAt_iSup {g : V → S → ℝ} {g' : V → S → V →L[ℝ] ℝ} {z₀ : V} {q : S} {U : Set V}
    (hU : U ∈ 𝓝 z₀) (hg : ContinuousOn (fun x : V × S => g x.1 x.2) (U ×ˢ univ))
    (hgg' : ∀ᶠ x in 𝓝 (z₀, q), HasFDerivAt (fun z => g z x.2) (g' x.1 x.2) x.1)
    (hg' : ContinuousAt (fun x : V × S => g' x.1 x.2) (z₀, q)) (hq : ∀ p ≠ q, g z₀ p < g z₀ q) :
    HasStrictFDerivAt (fun z => ⨆ p, g z p) (g' z₀ q) z₀ := by
  have hgc (p : S) : ContinuousAt (fun x : V × S => g x.1 x.2) (z₀, p) :=
    hg.continuousAt (prod_mem_nhds hU univ_mem)
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  -- near `(z₀, q)` the derivative is almost constant
  obtain ⟨A, hA, N, hN, hAN⟩ := mem_nhds_prod_iff.1
    (hgg'.and ((Metric.continuousAt_iff'.1 hg') ε hε))
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 hA
  have h1 {p : S} (hp : p ∈ N) {z z' : V} (hz : z ∈ ball z₀ δ)
      (hz' : z' ∈ ball z₀ δ) : ‖g z p - g z' p - g' z₀ q (z - z')‖ ≤ ε * ‖z - z'‖ := by
    have h0 (z : V) (hz : z ∈ ball z₀ δ) := hAN (Set.mk_mem_prod (hδA hz) hp)
    refine (convex_ball z₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun z => g z p) (f' := fun z => g' z p) (fun z hz => (h0 z hz).1.hasFDerivWithinAt)
      (fun z hz => ?_) hz' hz
    rw [← dist_eq_norm]
    exact (h0 z hz).2.le
  -- for `z` near `z₀` the largest value is taken near `q`
  have h2 : ∀ᶠ z in 𝓝 z₀, z ∈ ball z₀ δ ∧ BddAbove (range (g z)) ∧
      ∃ p ∈ N, ⨆ p, g z p = g z p := by
    have h3 : ∀ᶠ z in 𝓝 z₀, ∀ p ∈ (interior N)ᶜ, g z p < g z q :=
      isOpen_interior.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun p hp => by
        have h4 : p ≠ q := fun h => hp (h ▸ mem_interior_iff_mem_nhds.2 hN)
        have h5 : Tendsto (fun x : V × S => g x.1 q) (𝓝 (z₀, p)) (𝓝 (g z₀ q)) :=
          (hgc q).tendsto.comp (f := fun x : V × S => (x.1, q))
            (Continuous.tendsto' (by fun_prop) _ _ rfl)
        exact (hgc p).eventually_lt h5 (hq p h4)
    filter_upwards [hU, ball_mem_nhds z₀ hδ, h3] with z hzU hz hzN
    have h4 : Continuous (g z) := hg.comp_continuous (f := fun p => (z, p)) (by fun_prop)
      fun p => ⟨hzU, trivial⟩
    have h5 : BddAbove (range (g z)) := (isCompact_range h4).bddAbove
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn ⟨q, trivial⟩ h4.continuousOn
    have : Nonempty S := ⟨q⟩
    exact ⟨hz, h5, p, interior_subset (not_not.1 fun h => (hzN p h).not_ge (hp trivial)),
      le_antisymm (ciSup_le fun p' => hp trivial) (le_ciSup h5 p)⟩
  rw [nhds_prod_eq]
  filter_upwards [h2.prod_mk h2] with ⟨z, z'⟩ ⟨⟨hz, hb, p, hp, he⟩, hz', hb', p', hp', he'⟩
  have h4 := abs_le.1 (h1 hp hz hz')
  have h5 := abs_le.1 (h1 hp' hz hz')
  have h6 := le_ciSup hb p'
  have h7 := le_ciSup hb' p
  rw [he] at h6
  rw [he'] at h7
  simp only [he, he']
  exact abs_le.2 ⟨by linarith [h5.1], by linarith [h4.2]⟩

end Parameters

namespace BareCurves

section Value

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- The largest value of the function `f` on the curve `u`. -/
def maxValue (f : X → ℝ) (u : BareMap L) : ℝ :=
  ⨆ p, f (u.toFun p)

/-- **The largest value** of a function depends continuously on the curve. -/
theorem tendsto_maxValue {f : X → ℝ} (hf : Continuous f) (u : BareMap L) (P : Finset u.carrier) :
    Tendsto (fun q => maxValue f q.1) (u.exactApproach P) (𝓝 (maxValue f u)) := by
  have key {v w : BareMap L} {ε : ℝ} (hε : 0 < ε)
      (h : edist (image hf v) (image hf w) < ENNReal.ofReal ε) :
      maxValue f v ≤ maxValue f w + ε := by
    obtain ⟨h1, h2⟩ | ⟨h1, -⟩ := empty_or_nonempty_of_hausdorffEDist_ne_top h.ne_top
    · have := range_eq_empty_iff.1 h1
      have := range_eq_empty_iff.1 h2
      simpa [maxValue] using hε.le
    · have := range_nonempty_iff_nonempty.1 h1
      refine ciSup_le fun p => ?_
      obtain ⟨-, ⟨p', rfl⟩, h2⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self p) h
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at h2
      have h3 := (abs_lt.1 h2).2
      have h4 := le_ciSup (isCompact_range (hf.comp w.continuous_toFun)).bddAbove p'
      exact (sub_le_iff_le_add'.1 h3.le).trans (add_le_add_left h4 ε)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [EMetric.tendsto_nhds.1 (tendsto_image hf u P) _
    (ENNReal.ofReal_pos.2 (half_pos hε))] with q hq
  have h1 := key (half_pos hε) hq
  have h2 := key (half_pos hε) (edist_comm (image hf q.1) _ ▸ hq)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end Value

/-- Near a point where its derivative vanishes a function grows at most quadratically. -/
private theorem isBigO_sq_of_hasFDerivAt_zero {W V : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : W → V} {z₀ : W}
    (hF : ContDiffAt ℝ 2 F z₀) (h : fderiv ℝ F z₀ = 0) :
    (fun z => F z - F z₀) =O[𝓝 z₀] fun z => ‖z - z₀‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) z₀ := hF.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ F z :=
    (hF.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht h2)
  refine .of_bound K ?_
  filter_upwards [ball_mem_nhds z₀ hε] with z hz
  have h3 : closedBall z₀ ‖z - z₀‖ ⊆ ball z₀ ε :=
    closedBall_subset_ball (by rwa [← dist_eq_norm])
  have h4 := (convex_closedBall z₀ ‖z - z₀‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (C := K * ‖z - z₀‖) (fun y hy => (hεt (h3 hy)).2) (fun y hy => ?_)
    (mem_closedBall_self (norm_nonneg _)) (y := z) (by simp [dist_eq_norm])
  · rwa [norm_pow, norm_norm, sq, ← mul_assoc]
  · have h5 := hK.dist_le_mul y (hεt (h3 hy)).1 z₀ (mem_of_mem_nhds ht)
    rw [h, dist_zero_right] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left hy K.2)

/-- On a compact space a function is at most a multiple of another one, if this holds near the only
zero of the latter. -/
private theorem exists_forall_le_mul {S : Type*} [TopologicalSpace S] [CompactSpace S] {F G : S → ℝ}
    (hF : Continuous F) (hG : Continuous G) {q : S} (hGq : 0 ≤ G q) (h0 : ∀ p ≠ q, 0 < G p)
    (h : F =O[𝓝 q] G) : ∃ C, ∀ p, F p ≤ C * G p := by
  have hG0 (p : S) : 0 ≤ G p := by
    obtain rfl | hp := eq_or_ne p q
    exacts [hGq, (h0 p hp).le]
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ univ, F p ≤ C * G p := by
    refine isCompact_univ.induction_on ⟨0, by simp⟩
      (fun s t hst ⟨C, hC⟩ => ⟨C, fun p hp => hC p (hst hp)⟩)
      (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun p hp => ?_⟩) fun p _ => ?_
    · obtain hp | hp := hp
      · exact (hC p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hG0 p))
      · exact (hC' p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hG0 p))
    · rw [nhdsWithin_univ]
      obtain rfl | hp := eq_or_ne p q
      · obtain ⟨C, hC⟩ := h.bound
        exact ⟨_, hC, C, fun p hp => (le_abs_self _).trans (hp.trans_eq (by
          rw [Real.norm_of_nonneg (hG0 p)]))⟩
      · have h1 : F p < (F p / G p + 1) * G p := by
          rw [add_mul, div_mul_cancel₀ _ (h0 p hp).ne', one_mul]
          exact lt_add_of_pos_right _ (h0 p hp)
        exact ⟨_, (isOpen_lt hF (continuous_const.mul hG)).mem_nhds h1, _, fun p hp => le_of_lt hp⟩
  exact ⟨C, fun p => hC p trivial⟩


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S] {u : S → X}

/-- **A function with its maximum on a curve** at a given point, and with a given derivative
there. -/
theorem exists_forall_lt (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {q : S} (hq : q ∈ (𝓡∂ 2).interior S)
    (hi : Function.Injective (curveDeriv (E := E) u q)) (hqu : ∀ p, u p = u q → p = q)
    {a : E →L[ℝ] ℝ} (ha : ∀ b, a (curveDeriv u q b) = 0) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ p ≠ q, f (u p) < f (u q)) ∧
      ∀ e : E, (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (u q)) e = a e := by
  have hws : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w := hw.isImmersion.contMDiff
  have hwu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ fun p => w (u p) := hws.comp hu
  let W : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u q)
  have hW : Function.Injective W := hw.isImmersion.injective_mfderiv (by simp) (u q)
  obtain ⟨g, hg⟩ := W.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hW)
  let l : V →L[ℝ] ℝ := (a.toLinearMap ∘ₗ g).toContinuousLinearMap
  have hl (e : E) : l (W e) = a e := congrArg a (LinearMap.congr_fun hg e)
  -- the curve in the coordinates at `q`
  let z₀ := extChartAt (𝓡∂ 2) q q
  let D (z : EuclideanSpace ℝ (Fin 2)) := w (u ((extChartAt (𝓡∂ 2) q).symm z))
  have hz₀ : range (𝓡∂ 2) ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.1 hq
  have hD : ContDiffAt ℝ 2 D z₀ :=
    ((contMDiffAt_iff.1 (hwu q)).2.contDiffAt hz₀).of_le (by norm_cast)
  have hD' : HasFDerivAt D (W.comp (curveDeriv u q)) z₀ :=
    (((hws.mdifferentiable (by simp) (u q)).hasMFDerivAt.comp q
      (hu.mdifferentiable (by simp) q).hasMFDerivAt).2).hasFDerivAt hz₀
  have hDz : D z₀ = w (u q) := by simp only [D, z₀, extChartAt_to_inv]
  -- the square of the distance, and a linear function
  let Q (v : V) : ℝ := ‖toEuclidean (v - w (u q))‖ ^ 2
  have hQ : ContDiff ℝ ∞ Q :=
    (toEuclidean.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
  have hQ' : HasFDerivAt (𝕜 := ℝ) Q 0 (w (u q)) := by
    refine IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
    exact ((toEuclidean (E := V)).isBigO_comp (fun v => v - w (u q)) _).norm_norm.pow 2
  have h1 : (fun z => l (D z - D z₀)) =O[𝓝 z₀] fun z => Q (D z) := by
    have h2 : HasFDerivAt (𝕜 := ℝ) (fun z => l (D z)) 0 z₀ :=
      (l.hasFDerivAt.comp z₀ hD').congr_fderiv
        (ContinuousLinearMap.ext fun b => (hl _).trans (ha b))
    have h3 := isBigO_sq_of_hasFDerivAt_zero (l.contDiff.contDiffAt.comp z₀ hD) h2.fderiv
    have h4 := (hD'.isTheta_sub (LinearMap.isClosedEmbedding_of_injective
      (f := (W.comp (curveDeriv u q)).toLinearMap)
      (LinearMap.ker_eq_bot.2 (hW.comp hi))).isInducing).isBigO_symm
    have h5 := h4.trans ((toEuclidean (E := V)).isBigO_comp_rev (fun z => D z - D z₀) _)
    simp only [map_sub]
    refine h3.trans ((h5.norm_norm.pow 2).congr_right fun z => ?_)
    simp only [Q, hDz]
  have hQp {p : S} (hp : p ≠ q) : 0 < Q (w (u p)) := by
    refine pow_pos (norm_pos_iff.2 fun h => hp (hqu p (hw.isEmbedding.injective ?_))) 2
    exact sub_eq_zero.1 ((map_eq_zero_iff _ toEuclidean.injective).1 h)
  obtain ⟨C, hC⟩ := exists_forall_le_mul (F := fun p => l (w (u p) - w (u q)))
    (G := fun p => Q (w (u p))) (l.continuous.comp (hwu.continuous.sub continuous_const))
    (hQ.continuous.comp hwu.continuous) (by positivity) (fun p hp => hQp hp) (by
      refine (h1.comp_tendsto (continuousAt_extChartAt (I := 𝓡∂ 2) q)).congr' ?_ ?_ <;>
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) q] with p hp
      · simp only [Function.comp_apply, hDz, D, (extChartAt (𝓡∂ 2) q).left_inv hp]
      · simp only [Function.comp_apply, D, (extChartAt (𝓡∂ 2) q).left_inv hp])
  let k (v : V) : ℝ := l (v - w (u q)) - (C + 1) * Q v
  have hk : ContDiff ℝ ∞ k :=
    (l.contDiff.comp (contDiff_id.sub contDiff_const)).sub (contDiff_const.mul hQ)
  have hk' : HasFDerivAt k l (w (u q)) := by
    refine ((l.hasFDerivAt.comp _ ((hasFDerivAt_id (w (u q))).sub_const (w (u q)))).sub
      (hQ'.const_mul (C + 1))).congr_fderiv ?_
    ext v
    simp
  refine ⟨k ∘ w, hk.contMDiff.comp hws, fun p hp => ?_, fun e => ?_⟩
  · have h2 : k (w (u q)) = 0 := by simp [k, Q]
    have h3 := hC p
    have h4 := hQp hp
    simp only [Function.comp_apply, h2, k]
    linarith
  · have h2 := hk'.hasMFDerivAt.comp (u q) (hws.mdifferentiable (by simp) (u q)).hasMFDerivAt
    exact (DFunLike.congr_fun h2.mfderiv e).trans (hl e)

end BareCurves
