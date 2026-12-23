/-
The punctured triangle as the strip without the origin.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscCorners
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Basic

/-!
# The triangle as a strip with a puncture

The map of the strip onto the disc carries the strip `0 ≤ Re w ≤ 1` without `0` onto the closed
disc without the vertices `-i`, `-1`, `i` of a triangle: the line `Re w = 1` onto the edge of the
first family, the two halves of the line `Re w = 0` onto the edges of the other two.  So a
triangle is the same as a map of this punctured strip with limits at its three ends, and triangles
converge uniformly when they converge uniformly on compact sets and their tails are uniformly
close to the vertices.

## Main results

* `FloerAnalysis.stripInv_stripMap`, `FloerAnalysis.stripMap_stripInv_of_ne`,
  `FloerAnalysis.continuousOn_stripInv`: the two maps on the closed strip and disc.
* `FloerAnalysis.re_stripInv_eq_one`, `FloerAnalysis.re_stripInv_eq_zero`,
  `FloerAnalysis.im_stripMap_pos_iff`: the edges.
* `FloerAnalysis.tendsto_stripInv_inv_mul_atBot`, `FloerAnalysis.tendsto_stripInv_inv_mul_atTop`:
  small neighbourhoods of a vertex lie deep in an end.
* `FloerAnalysis.exists_continuousMap_of_ends`: the triangle of a map with limits at the ends.
* `FloerAnalysis.tendstoUniformly_of_compl_finite`: uniform convergence from tails.
-/

open Complex Filter Set Topology HeegaardFloer
open scoped Real

namespace FloerAnalysis

/-- The map of the disc onto the strip undoes that of the closed strip onto the disc. -/
theorem stripInv_stripMap {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) : stripInv (stripMap w) = w := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have him : ((π : ℂ) * I * w).im = π * w.re := by simp
  rw [stripInv, halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2),
    log_exp (by rw [him]; nlinarith [Real.pi_pos, hw.1]) (by rw [him]; nlinarith [Real.pi_pos, hw.2]),
    mul_div_cancel_left₀ _ hπ]

/-- In the closed disc without `±i` the point of the upper half plane lies in the closed half
plane and is not zero. -/
theorem halfPlanePoint_mem {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ -I) (h' : z ≠ I) :
    0 ≤ (halfPlanePoint z).im ∧ halfPlanePoint z ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [im_halfPlanePoint, normSq_eq_norm_sq]
    exact div_nonneg (by nlinarith [norm_nonneg z]) (normSq_nonneg _)
  · refine div_ne_zero (mul_ne_zero I_ne_zero fun h0 => h' ?_) (one_sub_I_mul_ne_zero h)
    linear_combination (-I) * h0 + z * I_mul_I

/-- A point of the closed disc other than `±i` corresponds to a point of the closed strip. -/
theorem re_stripInv_mem {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ -I) (h' : z ≠ I) :
    (stripInv z).re ∈ Icc (0 : ℝ) 1 := by
  rw [re_stripInv]
  exact ⟨div_nonneg (arg_nonneg_iff.2 (halfPlanePoint_mem hz h h').1) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩

/-- The map of the strip onto the disc undoes that of the closed disc without `±i`. -/
theorem stripMap_stripInv_of_ne {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ -I) (h' : z ≠ I) :
    stripMap (stripInv z) = z := by
  rw [stripMap, exp_pi_I_mul_stripInv (halfPlanePoint_mem hz h h').2]
  exact (eq_of_halfPlanePoint h).symm

/-- The closed strip does not reach `i`. -/
theorem stripMap_ne_I {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) : stripMap w ≠ I := by
  intro h
  have h' := halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)
  rw [h] at h'
  exact exp_ne_zero _ (h'.symm.trans (by simp [halfPlanePoint]))

/-- The origin of the strip is the vertex `-1`. -/
theorem stripMap_zero_eq : stripMap 0 = -1 := by
  have hne : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg re h
  rw [stripMap, mul_zero, exp_zero, div_eq_iff hne]
  linear_combination I_mul_I

/-- Away from `±i` a point of the strip is sent to `-1` only from the origin. -/
theorem stripMap_eq_neg_one_iff {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    stripMap w = -1 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ stripMap_zero_eq⟩
  rw [← stripInv_stripMap hw, h, ← stripMap_zero_eq, stripInv_stripMap (by simp)]

/-- The map of the disc onto the strip is continuous up to the boundary off `±i`. -/
theorem continuousOn_stripInv :
    ContinuousOn stripInv (Metric.closedBall 0 1 \ {-I, I}) := by
  intro z hz
  simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  obtain ⟨him, hne⟩ := halfPlanePoint_mem hz.1 hz.2.1 hz.2.2
  have hp : ContinuousAt halfPlanePoint z :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (one_sub_I_mul_ne_zero hz.2.1)
  have hmaps : MapsTo halfPlanePoint (Metric.closedBall 0 1 \ {-I, I}) {p : ℂ | 0 ≤ p.im} := by
    intro y hy
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
    exact (halfPlanePoint_mem hy.1 hy.2.1 hy.2.2).1
  have harg : ContinuousWithinAt arg {p : ℂ | 0 ≤ p.im} (halfPlanePoint z) := by
    by_cases hs : halfPlanePoint z ∈ slitPlane
    · exact (continuousAt_arg hs).continuousWithinAt
    · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne hs.1 fun h0 => hne ?_) hs.2
      exact Complex.ext h0 hs.2
  have hlog : ContinuousWithinAt log {p : ℂ | 0 ≤ p.im} (halfPlanePoint z) := by
    have h1 : ContinuousWithinAt (fun p : ℂ => (Real.log ‖p‖ : ℂ)) {p : ℂ | 0 ≤ p.im}
        (halfPlanePoint z) :=
      (continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (norm_ne_zero_iff.2 hne)).comp
          continuous_norm.continuousAt)).continuousWithinAt
    exact h1.add ((continuous_ofReal.continuousAt.comp_continuousWithinAt harg).mul
      continuousWithinAt_const)
  exact (hlog.comp hp.continuousWithinAt hmaps).div_const _

/-- The height of `stripMap w` has the sign of `t = Im w`. -/
theorem im_stripMap {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    (stripMap w).im = (1 - Real.exp (-(π * w.im)) ^ 2) / normSq (cexp (π * I * w) + I) := by
  have hE : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by rw [norm_exp]; simp
  rw [← hE, ← normSq_eq_norm_sq, stripMap, div_im]
  have := exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
  generalize cexp (π * I * w) = e
  simp [normSq_apply]
  ring

/-- The upper half of the disc corresponds to `t > 0`. -/
theorem im_stripMap_pos_iff {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    0 < (stripMap w).im ↔ 0 < w.im := by
  rw [im_stripMap hw, div_pos_iff_of_pos_right (normSq_pos.2 (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)),
    sub_pos, sq_lt_one_iff₀ (Real.exp_pos _).le, Real.exp_lt_one_iff, Left.neg_neg_iff]
  exact mul_pos_iff_of_pos_left Real.pi_pos

/-- The lower half of the disc corresponds to `t < 0`. -/
theorem im_stripMap_neg_iff {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    (stripMap w).im < 0 ↔ w.im < 0 := by
  rw [im_stripMap hw, div_lt_iff₀ (normSq_pos.2 (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)), zero_mul,
    sub_neg, one_lt_sq_iff₀ (Real.exp_pos _).le, Real.one_lt_exp_iff, neg_pos, mul_neg_iff]
  simp [Real.pi_pos, Real.pi_pos.not_gt]

/-- The open arc of positive real part is the line `Re w = 1`. -/
theorem re_stripInv_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) : (stripInv z).re = 1 := by
  have hI : z ≠ I ∧ z ≠ -I := ⟨fun h => by simp [h] at hre, fun h => by simp [h] at hre⟩
  have hm := re_stripInv_mem hz.le hI.2 hI.1
  have hz' := stripMap_stripInv_of_ne hz.le hI.2 hI.1
  by_contra h1
  rcases hm.1.eq_or_lt with h0 | h0
  · have := re_stripMap_neg_of_re_eq_zero h0.symm
    rw [hz'] at this
    linarith
  · have := norm_stripMap_lt h0 (lt_of_le_of_ne hm.2 h1)
    rw [hz'] at this
    linarith

/-- The open arc of negative real part is the line `Re w = 0`. -/
theorem re_stripInv_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re < 0) : (stripInv z).re = 0 := by
  have hI : z ≠ I ∧ z ≠ -I := ⟨fun h => by simp [h] at hre, fun h => by simp [h] at hre⟩
  have hm := re_stripInv_mem hz.le hI.2 hI.1
  have hz' := stripMap_stripInv_of_ne hz.le hI.2 hI.1
  by_contra h0
  rcases hm.2.eq_or_lt with h1 | h1
  · have := re_stripMap_pos_of_re_eq_one h1
    rw [hz'] at this
    linarith
  · have := norm_stripMap_lt (lt_of_le_of_ne hm.1 (Ne.symm h0)) h1
    rw [hz'] at this
    linarith

/-- The height in the strip is read from the modulus of the point of the half plane. -/
theorem im_stripInv (z : ℂ) : (stripInv z).im = -(Real.log ‖halfPlanePoint z‖) / π := by
  have h : stripInv z = -I * log (halfPlanePoint z) / π := by
    rw [stripInv, div_eq_div_iff (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
      (ofReal_ne_zero.2 Real.pi_ne_zero)]
    linear_combination ((π : ℂ) * log (halfPlanePoint z)) * I_mul_I
  rw [h, div_ofReal_im]
  simp [log_re]

/-- Near the vertex `-i r` the strip coordinate at that vertex is deep in the negative end. -/
theorem tendsto_stripInv_inv_mul_atBot {r : ℂ} (hr : r ≠ 0) :
    Tendsto (fun z => (stripInv (r⁻¹ * z)).im) (𝓝[≠] (r * -I)) atBot := by
  have hlim : Tendsto (fun z : ℂ => r⁻¹ * z) (𝓝[≠] (r * -I)) (𝓝[≠] (-I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun z : ℂ => r⁻¹ * z := by fun_prop
      have h' := h.tendsto (r * -I)
      rw [inv_mul_cancel_left₀ hr] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz h0
      rw [mem_singleton_iff] at h0
      exact hz (by rw [mem_singleton_iff, ← h0, mul_inv_cancel_left₀ hr])
  refine Tendsto.comp (g := fun z => (stripInv z).im) ?_ hlim
  simp only [im_stripInv, halfPlanePoint, norm_div]
  have hden : Tendsto (fun z : ℂ => ‖1 - I * z‖) (𝓝[≠] (-I)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun z : ℂ => ‖1 - I * z‖ := by fun_prop
      simpa using (h.tendsto (-I)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.2 (one_sub_I_mul_ne_zero hz)
  have hnum : Tendsto (fun z : ℂ => ‖I * (1 + I * z)‖) (𝓝[≠] (-I)) (𝓝 2) := by
    have h : Continuous fun z : ℂ => ‖I * (1 + I * z)‖ := by fun_prop
    have h' := (h.tendsto (-I)).mono_left (nhdsWithin_le_nhds (s := {-I}ᶜ))
    norm_num at h' ⊢
    exact h'
  have hq : Tendsto (fun z : ℂ => ‖I * (1 + I * z)‖ / ‖1 - I * z‖) (𝓝[≠] (-I)) atTop := by
    simp only [div_eq_mul_inv]
    exact hnum.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp hden)
  exact (Tendsto.atBot_div_const Real.pi_pos (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_log_atTop.comp hq)))

/-- Near the vertex `i r` the strip coordinate at that vertex is deep in the positive end. -/
theorem tendsto_stripInv_inv_mul_atTop {r : ℂ} (hr : r ≠ 0) :
    Tendsto (fun z => (stripInv (r⁻¹ * z)).im)
      (𝓝[Metric.closedBall 0 ‖r‖ \ {r * I}] (r * I)) atTop := by
  have hlim : Tendsto (fun z : ℂ => r⁻¹ * z) (𝓝[Metric.closedBall 0 ‖r‖ \ {r * I}] (r * I))
      (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun z : ℂ => r⁻¹ * z := by fun_prop
      have h' := h.tendsto (r * I)
      rw [inv_mul_cancel_left₀ hr] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz h0
      rw [mem_singleton_iff] at h0
      exact hz.2 (by rw [mem_singleton_iff, ← h0, mul_inv_cancel_left₀ hr])
  refine Tendsto.comp (g := fun z => (stripInv z).im) ?_ hlim
  simp only [im_stripInv]
  have hp : Tendsto (fun z => ‖halfPlanePoint z‖) (𝓝[≠] I) (𝓝[>] 0) := by
    have h1 : (1 : ℂ) - I * I ≠ 0 := by norm_num
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun z : ℂ => I * (1 + I * z) / (1 - I * z)) I :=
        ContinuousAt.div (by fun_prop) (by fun_prop) h1
      have h' : Tendsto (fun z : ℂ => ‖I * (1 + I * z) / (1 - I * z)‖) (𝓝[≠] I)
          (𝓝 ‖I * (1 + I * I) / (1 - I * I)‖) := h.norm.tendsto.mono_left nhdsWithin_le_nhds
      simp only [I_mul_I, add_neg_cancel, mul_zero, zero_div, norm_zero] at h'
      exact h'
    · have hne : ∀ᶠ z in 𝓝[≠] I, 1 - I * z ≠ 0 :=
        nhdsWithin_le_nhds ((show Continuous fun z : ℂ => 1 - I * z by fun_prop).continuousAt
          |>.eventually_ne h1)
      filter_upwards [self_mem_nhdsWithin, hne] with z hz hz'
      refine norm_pos_iff.2 (div_ne_zero (mul_ne_zero I_ne_zero fun h0 => hz ?_) hz')
      rw [mem_singleton_iff]
      linear_combination (-I) * h0 + z * I_mul_I
  exact Tendsto.atTop_div_const Real.pi_pos
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hp))

section Glue

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map of the punctured strip with limits at the two ends and at the puncture is a
continuous map of the closed disc, with these limits at the three vertices. -/
theorem exists_continuousMap_of_ends {f : ℂ → X} {x y v : X}
    (hf : ContinuousOn f ({w | w.re ∈ Icc (0 : ℝ) 1} \ {0}))
    (hx : Tendsto f (comap im atBot ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 x))
    (hv : Tendsto f (comap im atTop ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 v))
    (hy : Tendsto f (𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝 y)) :
    ∃ U : C(Metric.closedBall (0 : ℂ) 1, X),
      (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = -I → U z = x) ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = -1 → U z = y) ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = I → U z = v) ∧
      ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ≠ -I → (z : ℂ) ≠ -1 → (z : ℂ) ≠ I →
        U z = f (stripInv z) := by
  classical
  set F : ℂ → X := fun z =>
    if z = -I then x else if z = -1 then y else if z = I then v else f (stripInv z) with hF
  have hxy : (-1 : ℂ) ≠ -I := fun h => by simpa using congrArg re h
  have hIy : I ≠ -1 := fun h => by simpa using congrArg re h
  have hIx : I ≠ -I := fun h => by norm_num [Complex.ext_iff] at h
  have hne : ∀ a b : ℂ, ∀ᶠ z in 𝓝[≠] a, z ≠ b := fun a b => by
    by_cases h : a = b
    · exact h ▸ self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin h
  have hnear : ∀ v₀ : ℂ, F =ᶠ[𝓝[≠] v₀] fun z => f (stripInv z) := by
    intro v₀
    have h : ∀ᶠ z in 𝓝[≠] v₀, z ≠ -I ∧ z ≠ -1 ∧ z ≠ I :=
      (hne _ _).and ((hne _ _).and (hne _ _))
    filter_upwards [h] with z hz
    simp [hF, hz.1, hz.2.1, hz.2.2]
  have hcont : ContinuousOn F (Metric.closedBall 0 1) := by
    intro z hz
    rw [← continuousWithinAt_sdiff_self]
    have hle : 𝓝[Metric.closedBall 0 1 \ {z}] z ≤ 𝓝[≠] z :=
      nhdsWithin_mono _ (sdiff_subset_compl _ _)
    have hstrip : ∀ᶠ p in 𝓝[Metric.closedBall 0 1 \ {z}] z,
        (stripInv p).re ∈ Icc (0 : ℝ) 1 ∧ stripInv p ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hle (hne z (-I)), hle (hne z I),
        hle (hne z (-1))] with p hp h1 h2 h3
      have hp' : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1
      refine ⟨re_stripInv_mem hp' h1 h2, fun h => h3 ?_⟩
      rw [← stripMap_stripInv_of_ne hp' h1 h2, h, stripMap_zero_eq]
    refine Tendsto.congr' ((hnear z).filter_mono hle).symm ?_
    by_cases h1 : z = -I
    · subst h1
      have hval : F (-I) = x := by simp [hF]
      rw [hval]
      refine hx.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (hstrip.mono
        fun p hp => hp.1)⟩)
      have h := tendsto_stripInv_inv_mul_atBot one_ne_zero
      simp only [inv_one, one_mul] at h
      exact h.mono_left hle
    by_cases h2 : z = I
    · subst h2
      have hval : F I = v := by simp [hF, hIx, hIy]
      rw [hval]
      refine hv.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (hstrip.mono
        fun p hp => hp.1)⟩)
      have h := tendsto_stripInv_inv_mul_atTop one_ne_zero
      simpa [Function.comp_def] using h
    have hzD : z ∈ Metric.closedBall (0 : ℂ) 1 \ {-I, I} :=
      ⟨hz, by simp [h1, h2]⟩
    have hs : Tendsto stripInv (𝓝[Metric.closedBall 0 1 \ {z}] z) (𝓝 (stripInv z)) := by
      refine (continuousOn_stripInv z hzD).mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin, hle (hne z (-I)), hle (hne z I)] with p hp h h'
      exact ⟨hp.1, by simp [h, h']⟩
    by_cases h3 : z = -1
    · subst h3
      have hval : F (-1) = y := by simp [hF, hxy]
      rw [hval]
      refine hy.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hstrip.mono fun p hp => ⟨hp.1, hp.2⟩⟩)
      rw [← stripMap_zero_eq, stripInv_stripMap (by simp)] at hs
      rw [← stripMap_zero_eq]
      exact hs
    · have hval : F z = f (stripInv z) := by simp [hF, h1, h2, h3]
      rw [hval]
      have hmem : stripInv z ∈ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} \ {0} := by
        refine ⟨re_stripInv_mem (mem_closedBall_zero_iff.1 hz) h1 h2, fun h => h3 ?_⟩
        rw [← stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 hz) h1 h2,
          mem_singleton_iff.1 h, stripMap_zero_eq]
      exact (hf _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hs, hstrip.mono fun p hp => ⟨hp.1, hp.2⟩⟩)
  refine ⟨⟨(Metric.closedBall (0 : ℂ) 1).domRestrict F, hcont.domRestrict⟩,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z h1 h2 h3 => ?_⟩ <;>
      simp_all [Set.domRestrict]

end Glue

/-- Maps of a compact space converge uniformly to a continuous map when they converge uniformly
on every compact set that avoids a given set of points and, near each of these points, are
uniformly close to the value of the limit there. -/
theorem tendstoUniformly_of_compl_finite {Z X ι : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [UniformSpace X] {l : Filter ι} {F : ι → Z → X} {G : Z → X} (hG : Continuous G) {P : Set Z}
    (hfin : P.Finite)
    (hloc : ∀ K : Set Z, IsCompact K → Disjoint K P → TendstoUniformlyOn F G l K)
    (hend : ∀ p ∈ P, ∀ u ∈ uniformity X, ∃ O ∈ 𝓝 p, ∀ᶠ i in l, ∀ z ∈ O, (G p, F i z) ∈ u) :
    TendstoUniformly F G l := by
  intro u hu
  obtain ⟨s, hs, hss⟩ := comp_symm_mem_uniformity_sets hu
  obtain ⟨hsym, hsu⟩ := hss
  have hex : ∀ p ∈ P, ∃ O : Set Z, IsOpen O ∧ p ∈ O ∧ ∀ᶠ i in l, ∀ z ∈ O, (G z, F i z) ∈ u := by
    intro p hp
    obtain ⟨O, hO, hev⟩ := hend p hp s hs
    have hGp : {z | (G p, G z) ∈ s} ∈ 𝓝 p :=
      hG.continuousAt (mem_nhds_left (G p) hs)
    obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 (inter_mem hO hGp)
    refine ⟨W, hWo, hpW, hev.mono fun i hi z hz => hsu ⟨G p, ?_, hi z (hW hz).1⟩⟩
    exact hsym.symm _ _ (hW hz).2
  choose O hOo hpO hOev using hex
  have hK : IsCompact ((⋃ p, ⋃ hp : p ∈ P, O p hp)ᶜ) :=
    (isOpen_iUnion fun p => isOpen_iUnion fun hp => hOo p hp).isClosed_compl.isCompact
  have hdisj : Disjoint ((⋃ p, ⋃ hp : p ∈ P, O p hp)ᶜ) P :=
    disjoint_left.2 fun p hp hpP => hp (mem_iUnion₂.2 ⟨p, hpP, hpO p hpP⟩)
  have := hfin.to_subtype
  filter_upwards [eventually_all.2 fun q : P => hOev q.1 q.2, hloc _ hK hdisj u hu] with i h1 h2 z
  by_cases hz : z ∈ (⋃ p, ⋃ hp : p ∈ P, O p hp)ᶜ
  · exact h2 z hz
  · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (not_not.1 hz)
    exact h1 ⟨p, hp⟩ z hzp

end FloerAnalysis
