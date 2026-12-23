/-
Pushing a regular sublevel set along the gradient.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushing a regular sublevel set along the gradient

Let `ρ ≥ 0` be smooth on a finite-dimensional inner product space, with `{ρ ≤ ε}` compact and
without critical points of positive value in it.  The flow of the gradient, cut off outside the
sublevel set, carries each point with `0 < ρ ≤ ε` through every level in `(0, ε]` exactly once,
at a time that depends continuously on the point.

## Main results

* `RegularSublevel.exists_push`: the deformation of `{0 < ρ ≤ ε}` onto a level, along the flow.
* `RegularSublevel.frontier_eq`: the frontier of the sublevel set is the level.
-/

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff Gradient

noncomputable section

namespace RegularSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ρ : E → ℝ} {ε : ℝ}

/-- A compactly supported flow along which `ρ` does not decrease, and increases strictly where
it takes a positive value at most `ε`. -/
theorem exists_flow (hρ : ContDiff ℝ ∞ ρ) (hN : IsCompact {x | ρ x ≤ ε})
    (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0) :
    ∃ (Θ : ℝ → E → E) (w : E → ℝ), Continuous w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x, ρ x ≤ ε → 0 < ρ x → 0 < w x) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ t x, HasDerivAt (fun s => ρ (Θ s x)) (w (Θ t x)) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨R, hR⟩ := hN.isBounded.subset_closedBall 0
  let φ : ContDiffBump (0 : E) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hgrad : ContDiff ℝ ∞ (∇ ρ) :=
    (toDual ℝ E).symm.contDiff.comp (hρ.fderiv_right (by simp))
  let v : E → E := fun x => φ x • (∇ ρ) x
  have hv : ContDiff ℝ ∞ v := φ.contDiff.smul hgrad
  have hsupp : HasCompactSupport v := φ.hasCompactSupport.smul_right
  obtain ⟨Θ, hΘ, h0, hd, hadd, -⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  have hw : ∀ x, fderiv ℝ ρ x (v x) = φ x * ‖(∇ ρ) x‖ ^ 2 := fun x => by
    have h : fderiv ℝ ρ x ((∇ ρ) x) = inner ℝ ((∇ ρ) x) ((∇ ρ) x) := toDual_symm_apply.symm
    simp [v, h]
  refine ⟨Θ, fun x => φ x * ‖(∇ ρ) x‖ ^ 2, φ.continuous.mul (hgrad.continuous.norm.pow 2),
    fun x => mul_nonneg φ.nonneg (sq_nonneg _), fun x hx hpos => ?_, hΘ, h0, hadd, fun t x => ?_⟩
  · have hφ : φ x = 1 := φ.one_of_mem_closedBall
      (closedBall_subset_closedBall (by simp only [φ]; linarith [le_max_left R 0]) (hR hx))
    have hne : (∇ ρ) x ≠ 0 := fun h => hreg x hx hpos ((toDual ℝ E).symm.injective (by
      simpa [gradient] using h))
    show 0 < φ x * ‖(∇ ρ) x‖ ^ 2
    rw [hφ, one_mul]
    positivity
  · show HasDerivAt _ (φ (Θ t x) * ‖(∇ ρ) (Θ t x)‖ ^ 2) t
    rw [← hw]
    exact ((hρ.differentiable (by simp)) (Θ t x)).hasFDerivAt.comp_hasDerivAt t (hd t x)

variable {Θ : ℝ → E → E} {w : E → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The value of `ρ` is monotone along the flow. -/
theorem monotone_flow (hw : ∀ x, 0 ≤ w x)
    (hd : ∀ t x, HasDerivAt (fun s => ρ (Θ s x)) (w (Θ t x)) t) (x : E) :
    Monotone fun s => ρ (Θ s x) :=
  monotone_of_hasDerivAt_nonneg (fun t => hd t x) fun _ => hw _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A level in `(0, ε]` is met at most once along an orbit. -/
theorem flow_level_unique (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, ρ x ≤ ε → 0 < ρ x → 0 < w x)
    (hd : ∀ t x, HasDerivAt (fun s => ρ (Θ s x)) (w (Θ t x)) t) {x : E} {c s t : ℝ}
    (hc : 0 < c) (hcε : c ≤ ε) (hs : ρ (Θ s x) = c) (ht : ρ (Θ t x) = c) : s = t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  by_contra hne
  have hlt : s < t := lt_of_le_of_ne hst hne
  have hm := monotone_flow hw hd x
  have hconst : (fun r => ρ (Θ r x)) =ᶠ[𝓝 ((s + t) / 2)] fun _ => c := by
    filter_upwards [Ioo_mem_nhds (show s < (s + t) / 2 by linarith)
      (show (s + t) / 2 < t by linarith)] with r hr
    exact le_antisymm (ht ▸ hm hr.2.le) (hs ▸ hm hr.1.le)
  have h0 := ((hd ((s + t) / 2) x).congr_of_eventuallyEq hconst.symm).unique
    (hasDerivAt_const _ c)
  have hmid : ρ (Θ ((s + t) / 2) x) = c := hconst.self_of_nhds
  have := hw' (Θ ((s + t) / 2) x) (hmid.trans_le hcε) (hmid ▸ hc)
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every level in `(0, ε]` is met along the orbit of every point with `0 < ρ ≤ ε`. -/
theorem exists_flow_level (hρ : Continuous ρ) (hN : IsCompact {x | ρ x ≤ ε}) (hwc : Continuous w)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, ρ x ≤ ε → 0 < ρ x → 0 < w x) (h0 : ∀ x, Θ 0 x = x)
    (hd : ∀ t x, HasDerivAt (fun s => ρ (Θ s x)) (w (Θ t x)) t) {x : E} {c : ℝ}
    (hc : 0 < c) (hcε : c ≤ ε) (hx : 0 < ρ x) (hxε : ρ x ≤ ε) : ∃ t, ρ (Θ t x) = c := by
  set lo := min c (ρ x)
  set hi := max c (ρ x)
  have hK : IsCompact {y | lo ≤ ρ y ∧ ρ y ≤ hi} :=
    hN.of_isClosed_subset ((isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const))
      fun y hy => hy.2.trans (max_le hcε hxε)
  obtain ⟨m, hm, hmw⟩ : ∃ m > 0, ∀ y, lo ≤ ρ y → ρ y ≤ hi → m ≤ w y := by
    rcases ({y | lo ≤ ρ y ∧ ρ y ≤ hi} : Set E).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y h1 h2 => absurd (show y ∈ {y | lo ≤ ρ y ∧ ρ y ≤ hi} from ⟨h1, h2⟩)
        (by simp [he])⟩
    · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hwc.continuousOn
      exact ⟨w y, hw' y (hy.2.trans (max_le hcε hxε)) ((lt_min hc hx).trans_le hy.1),
        fun z h1 h2 => hmin ⟨h1, h2⟩⟩
  have hcont : Continuous fun s => ρ (Θ s x) :=
    continuous_iff_continuousAt.2 fun t => (hd t x).continuousAt
  have hmono := monotone_flow hw hd x
  set T := (hi - lo) / m + 1
  have hT : 0 < T := by
    have : 0 ≤ (hi - lo) / m := div_nonneg (sub_nonneg.2 min_le_max) hm.le
    linarith
  have hmT : hi - lo < m * T := by
    simp only [T, mul_add, mul_div_cancel₀ _ hm.ne']
    linarith
  have hgrow : ∀ a b, a ≤ b → lo ≤ ρ (Θ a x) → ρ (Θ b x) ≤ hi →
      m * (b - a) ≤ ρ (Θ b x) - ρ (Θ a x) := fun a b hab ha hb =>
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      (fun r _ => (hd r x).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [interior_Icc] at hr
        rw [(hd r x).deriv]
        exact hmw _ (ha.trans (hmono hr.1.le)) ((hmono hr.2.le).trans hb))
      a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  rcases le_total (ρ x) c with hle | hle
  · by_contra hno
    push Not at hno
    have hlt : ρ (Θ T x) < c := by
      by_contra h
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc hT.le hcont.continuousOn
        (show c ∈ Icc (ρ (Θ 0 x)) (ρ (Θ T x)) from ⟨by rwa [h0], le_of_not_gt h⟩)
      exact hno r hr
    have := hgrow 0 T hT.le (by rw [h0]; exact min_le_right _ _) (hlt.le.trans (le_max_left _ _))
    rw [h0] at this
    linarith [le_max_left c (ρ x), min_le_right c (ρ x)]
  · by_contra hno
    push Not at hno
    have hlt : c < ρ (Θ (-T) x) := by
      by_contra h
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc (show -T ≤ 0 by linarith) hcont.continuousOn
        (show c ∈ Icc (ρ (Θ (-T) x)) (ρ (Θ 0 x)) from ⟨le_of_not_gt h, by rwa [h0]⟩)
      exact hno r hr
    have := hgrow (-T) 0 (by linarith) ((min_le_left _ _).trans hlt.le)
      (by rw [h0]; exact le_max_right _ _)
    rw [h0] at this
    linarith [le_max_right c (ρ x), min_le_left c (ρ x)]

/-- **Pushing onto a level.**  The set `{0 < ρ ≤ ε}` deforms inside itself onto the level `c`,
each point moving through values between its own and `c`. -/
theorem exists_push (hρ : ContDiff ℝ ∞ ρ) (hN : IsCompact {x | ρ x ≤ ε})
    (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0) {c : ℝ} (hc : 0 < c) (hcε : c ≤ ε) :
    ∃ P : ℝ × E → E, ContinuousOn P (univ ×ˢ {x | 0 < ρ x ∧ ρ x ≤ ε}) ∧
      (∀ x, P (0, x) = x) ∧
      (∀ x, 0 < ρ x → ρ x ≤ ε → ρ (P (1, x)) = c) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ x → ρ x ≤ ε → ρ (P (s, x)) ∈ uIcc (ρ x) c) ∧
      ∀ s x, ρ x = c → P (s, x) = x := by
  classical
  obtain ⟨Θ, w, hwc, hw, hw', hΘ, h0, -, hd⟩ := exists_flow hρ hN hreg
  let τ : E → ℝ := fun x => if h : ∃ t, ρ (Θ t x) = c then h.choose else 0
  have hτ : ∀ x, 0 < ρ x → ρ x ≤ ε → ρ (Θ (τ x) x) = c := fun x hx hxε => by
    have h := exists_flow_level hρ.continuous hN hwc hw hw' h0 hd hc hcε hx hxε
    simp only [τ, dif_pos h]
    exact h.choose_spec
  have hfix : ∀ x, ρ x = c → τ x = 0 := fun x hx =>
    flow_level_unique hw hw' hd hc hcε (hτ x (hx ▸ hc) (hx.trans_le hcε)) (by rwa [h0])
  set D : Set E := {x | 0 < ρ x ∧ ρ x ≤ ε}
  have hτc : ContinuousOn τ D := by
    intro x hx
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have hm := monotone_flow hw hd x
    have h1 : ρ (Θ (τ x - η / 2) x) < c := by
      refine lt_of_le_of_ne ((hτ x hx.1 hx.2) ▸ hm (by linarith)) fun h => ?_
      linarith [flow_level_unique hw hw' hd hc hcε h (hτ x hx.1 hx.2)]
    have h2 : c < ρ (Θ (τ x + η / 2) x) := by
      refine lt_of_le_of_ne ((hτ x hx.1 hx.2) ▸ hm (by linarith)) fun h => ?_
      linarith [flow_level_unique hw hw' hd hc hcε h.symm (hτ x hx.1 hx.2)]
    have hcts : ∀ t, Continuous fun y => ρ (Θ t y) := fun t =>
      hρ.continuous.comp (hΘ.continuous.comp (continuous_const.prodMk continuous_id))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hcts _).continuousAt.eventually (gt_mem_nhds h1)),
      mem_nhdsWithin_of_mem_nhds ((hcts _).continuousAt.eventually (lt_mem_nhds h2))]
      with y hy hy1 hy2
    have hmy := monotone_flow hw hd y
    have hτy := hτ y hy.1 hy.2
    have hlo : τ x - η / 2 < τ y := by
      by_contra h
      have := hmy (le_of_not_gt h)
      simp only [hτy] at this
      linarith
    have hhi : τ y < τ x + η / 2 := by
      by_contra h
      have := hmy (le_of_not_gt h)
      simp only [hτy] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨fun q => Θ (q.1 * τ q.2) q.2, ?_, fun x => by simp [h0],
    fun x hx hxε => by simpa using hτ x hx hxε, fun s hs x hx hxε => ?_,
    fun s x hx => by simp [hfix x hx, h0]⟩
  · exact hΘ.continuous.comp_continuousOn
      ((continuousOn_fst.mul (hτc.comp continuousOn_snd fun q hq => hq.2)).prodMk continuousOn_snd)
  · have hm := monotone_flow hw hd x
    simp only [mem_uIcc]
    rcases le_total 0 (τ x) with ht | ht
    · left
      exact ⟨by simpa [h0] using hm (mul_nonneg hs.1 ht),
        (hτ x hx hxε) ▸ hm (mul_le_of_le_one_left ht hs.2)⟩
    · right
      exact ⟨(hτ x hx hxε) ▸ hm (by nlinarith [hs.1, hs.2] : τ x ≤ s * τ x),
        by simpa [h0] using hm (mul_nonpos_of_nonneg_of_nonpos hs.1 ht)⟩

/-- The frontier of the sublevel set is the level. -/
theorem frontier_eq (hρ : ContDiff ℝ ∞ ρ) (hN : IsCompact {x | ρ x ≤ ε})
    (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0) (hε : 0 < ε) :
    frontier {x | ρ x ≤ ε} = {x | ρ x = ε} := by
  refine (frontier_le_subset_eq hρ.continuous continuous_const).antisymm fun x (hx : ρ x = ε) => ?_
  obtain ⟨Θ, w, -, hw, hw', hΘ, h0, -, hd⟩ := exists_flow hρ hN hreg
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hx.le, ?_⟩
  have htend : Tendsto (fun t => Θ t x) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun t => Θ t x :=
      hΘ.continuous.comp (continuous_id.prodMk continuous_const)
    have h := hc.tendsto 0
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hm := monotone_flow hw hd x
  show ¬ρ (Θ t x) ≤ ε
  refine not_le.2 (lt_of_le_of_ne ?_ fun h => ?_)
  · simpa [h0, hx] using hm (le_of_lt (mem_Ioi.1 ht))
  · linarith [flow_level_unique hw hw' hd hε le_rfl (s := 0) (t := t) (by rw [h0]; exact hx) h.symm,
      mem_Ioi.1 ht]

end RegularSublevel
