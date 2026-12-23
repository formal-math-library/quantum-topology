/-
Change of parameter making a periodic family of continuous local coordinates smooth.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smoothing a parameter

On the line, periodically, local coordinates are given: continuous increasing functions `r t` on
the intervals `[t - δ t, t + δ t]`, the changes of coordinates being smooth.  Then an increasing
homeomorphism `τ` of the line, commuting with the translation by one, turns the coordinates into
smooth functions with nonvanishing derivative.

The inverse of `τ` is a finite sum of steps, each a smooth monotone function of one coordinate.

## Main results

* `Real.exists_periodic_reparam`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Real

/-- The smooth step from `0` at `lo` to `1` at `hi`. -/
def smoothStep (lo hi x : ℝ) : ℝ := smoothTransition ((x - lo) / (hi - lo))

theorem contDiff_smoothStep (lo hi : ℝ) : ContDiff ℝ ∞ (smoothStep lo hi) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem monotone_smoothStep {lo hi : ℝ} (h : lo < hi) : Monotone (smoothStep lo hi) :=
  fun _ _ hxy => smoothTransition.monotone (by gcongr)

theorem smoothStep_of_le {lo hi x : ℝ} (h : lo < hi) (hx : x ≤ lo) : smoothStep lo hi x = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 h.le))

theorem smoothStep_of_ge {lo hi x : ℝ} (h : lo < hi) (hx : hi ≤ x) : smoothStep lo hi x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h)).2 (by linarith))

theorem deriv_smoothStep_pos {lo hi x : ℝ} (h₁ : lo < x) (h₂ : x < hi) :
    0 < deriv (smoothStep lo hi) x := by
  have h : 0 < hi - lo := by linarith
  have hd : HasDerivAt (smoothStep lo hi)
      (deriv smoothTransition ((x - lo) / (hi - lo)) * (1 / (hi - lo))) x :=
    HasDerivAt.comp x ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      (((hasDerivAt_id x).sub_const lo).div_const _)
  rw [hd.deriv]
  exact mul_pos (deriv_smoothTransition_pos (div_pos (by linarith) h)
    ((div_lt_one h).2 (by linarith))) (by positivity)

theorem strictMonoOn_smoothStep {lo hi : ℝ} : StrictMonoOn (smoothStep lo hi) (Icc lo hi) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_smoothStep lo hi).continuous.continuousOn
    fun x hx => by
      rw [interior_Icc] at hx
      exact deriv_smoothStep_pos hx.1 hx.2

/-- A function whose composite with an increasing continuous one increases has a nonnegative
derivative. -/
theorem deriv_nonneg_of_monotoneOn_comp {f g : ℝ → ℝ} {a b s : ℝ} (has : a < s) (hsb : s < b)
    (hgc : ContinuousOn g (Icc a b)) (hg : StrictMonoOn g (Icc a b))
    (h : MonotoneOn (f ∘ g) (Icc a b)) (hf : DifferentiableAt ℝ f (g s)) :
    0 ≤ deriv f (g s) := by
  have hab : a ≤ b := (has.trans hsb).le
  have hI : g '' Icc a b ∈ 𝓝 (g s) := mem_of_superset
    (Icc_mem_nhds (hg (left_mem_Icc.2 hab) ⟨has.le, hsb.le⟩ has)
      (hg ⟨has.le, hsb.le⟩ (right_mem_Icc.2 hab) hsb))
    (intermediate_value_Icc hab hgc)
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hI, self_mem_nhdsWithin] with y ⟨u, hu, huy⟩ hne
  subst huy
  rw [slope_def_field]
  rcases lt_trichotomy u s with hus | hus | hus
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (h hu ⟨has.le, hsb.le⟩ hus.le))
      (sub_nonpos.2 (hg hu ⟨has.le, hsb.le⟩ hus).le)
  · exact absurd (congrArg g hus) hne
  · exact div_nonneg (sub_nonneg.2 (h ⟨has.le, hsb.le⟩ hu hus.le))
      (sub_nonneg.2 (hg ⟨has.le, hsb.le⟩ hu hus).le)

/-- A step in one coordinate, continued to the line with one step in each period. -/
def periodicStep (t δ : ℝ) (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  ⌊u - t + 1 / 2⌋ + smoothStep (r (t - δ / 2)) (r (t + δ / 2))
    (r (max (t - δ) (min (t + δ) (u - ⌊u - t + 1 / 2⌋))))

section periodicStep

variable {t δ : ℝ} {r : ℝ → ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
  (hc : ContinuousOn r (Icc (t - δ) (t + δ))) (hm : StrictMonoOn r (Icc (t - δ) (t + δ)))

theorem periodicStep_add_int (u : ℝ) (k : ℤ) :
    periodicStep t δ r (u + k) = periodicStep t δ r u + k := by
  rw [periodicStep, periodicStep, show u + k - t + 1 / 2 = u - t + 1 / 2 + k by ring,
    Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]
  ring

include hδ hm

theorem step_ends_lt : r (t - δ / 2) < r (t + δ / 2) :=
  hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

include hδ'

/-- The step in a long interval around its window. -/
theorem periodicStep_eq {u : ℝ} {k : ℤ} (h : u - k ∈ Icc (t + δ / 2 - 1) (t - δ / 2 + 1)) :
    periodicStep t δ r u =
      k + smoothStep (r (t - δ / 2)) (r (t + δ / 2)) (r (max (t - δ) (min (t + δ) (u - k)))) := by
  have hlh := step_ends_lt hδ hm
  have hlow : ∀ v, v ≤ t - δ / 2 →
      smoothStep (r (t - δ / 2)) (r (t + δ / 2)) (r (max (t - δ) (min (t + δ) v))) = 0 :=
    fun v hv => smoothStep_of_le hlh (hm.monotoneOn
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩ ⟨by linarith, by linarith⟩
      (max_le (by linarith) ((min_le_right _ _).trans hv)))
  have hhigh : ∀ v, t + δ / 2 ≤ v →
      smoothStep (r (t - δ / 2)) (r (t + δ / 2)) (r (max (t - δ) (min (t + δ) v))) = 1 :=
    fun v hv => smoothStep_of_ge hlh (hm.monotoneOn ⟨by linarith, by linarith⟩
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      (le_max_of_le_right (le_min (by linarith) hv)))
  set k' := ⌊u - t + 1 / 2⌋ with hk'
  have h1 : (k' : ℝ) ≤ u - t + 1 / 2 := Int.floor_le _
  have h2 : u - t + 1 / 2 < k' + 1 := Int.lt_floor_add_one _
  have h3 : k - 1 ≤ k' ∧ k' ≤ k + 1 := by
    constructor
    · have : ((k - 1 : ℤ) : ℝ) < k' + 1 := by push_cast; linarith [h.1]
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    · have : ((k' : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith [h.2]
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  obtain rfl | rfl | rfl : k' = k ∨ k = k' + 1 ∨ k = k' - 1 := by omega
  · rfl
  · rw [periodicStep, ← hk']
    push_cast at h ⊢
    rw [hhigh (u - k') (by linarith [h.1]), hlow (u - (k' + 1)) (by linarith)]
    ring
  · rw [periodicStep, ← hk']
    push_cast at h ⊢
    rw [hlow (u - k') (by linarith [h.2]), hhigh (u - (k' - 1)) (by linarith)]
    ring

include hc

theorem continuous_periodicStep : Continuous (periodicStep t δ r) := by
  have hg : Continuous fun v => smoothStep (r (t - δ / 2)) (r (t + δ / 2))
      (r (max (t - δ) (min (t + δ) v))) :=
    (contDiff_smoothStep _ _).continuous.comp (hc.comp_continuous (by fun_prop) fun v =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  refine continuous_iff_continuousAt.2 fun u => ?_
  set k := ⌊u - t + 1 / 2⌋
  have h1 : (k : ℝ) ≤ u - t + 1 / 2 := Int.floor_le _
  have h2 : u - t + 1 / 2 < k + 1 := Int.lt_floor_add_one _
  refine ((continuous_const (y := (k : ℝ))).add
    (hg.comp (continuous_id'.sub (continuous_const (y := (k : ℝ)))))).continuousAt.congr
    (Filter.eventuallyEq_of_mem (s := Ioo (k + (t + δ / 2 - 1)) (k + (t - δ / 2 + 1))) ?_ ?_)
  · exact Ioo_mem_nhds (by linarith) (by linarith)
  · exact fun v hv => (periodicStep_eq hδ hδ' hm (k := k)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩).symm

omit hc

omit hδ' in
theorem monotone_periodicStep : Monotone (periodicStep t δ r) := by
  have hlh := step_ends_lt hδ hm
  intro u v huv
  have hk : ⌊u - t + 1 / 2⌋ ≤ ⌊v - t + 1 / 2⌋ := Int.floor_mono (by linarith)
  have hb : ∀ x : ℝ, 0 ≤ smoothStep (r (t - δ / 2)) (r (t + δ / 2)) x ∧
      smoothStep (r (t - δ / 2)) (r (t + δ / 2)) x ≤ 1 := fun x =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  simp only [periodicStep]
  rcases hk.eq_or_lt with he | hlt
  · rw [he]
    refine add_le_add le_rfl (monotone_smoothStep hlh (hm.monotoneOn
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩ ?_))
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  · have : (⌊u - t + 1 / 2⌋ : ℝ) + 1 ≤ ⌊v - t + 1 / 2⌋ := by exact_mod_cast hlt
    linarith [(hb (r (max (t - δ) (min (t + δ) (u - ⌊u - t + 1 / 2⌋))))).2,
      (hb (r (max (t - δ) (min (t + δ) (v - ⌊v - t + 1 / 2⌋))))).1]

/-- Near a point of its window the step is the smooth step in its coordinate. -/
theorem periodicStep_eq_smoothStep {u : ℝ} (h : u ∈ Icc (t - δ) (t + δ))
    (h' : u ∈ Icc (t + δ / 2 - 1) (t - δ / 2 + 1)) :
    periodicStep t δ r u = smoothStep (r (t - δ / 2)) (r (t + δ / 2)) (r u) := by
  rw [periodicStep_eq hδ hδ' hm (k := 0) (by simpa using h')]
  simp [min_eq_right h.2, max_eq_right h.1]

end periodicStep

/-- **A periodic change of parameter which makes local coordinates smooth.** -/
theorem exists_periodic_reparam (r : ℝ → ℝ → ℝ) (δ : ℝ → ℝ)
    (hδ : ∀ t ∈ Ico (0 : ℝ) 1, 0 < δ t ∧ δ t ≤ 1 / 4)
    (hc : ∀ t ∈ Ico (0 : ℝ) 1, ContinuousOn (r t) (Icc (t - δ t) (t + δ t)))
    (hm : ∀ t ∈ Ico (0 : ℝ) 1, StrictMonoOn (r t) (Icc (t - δ t) (t + δ t)))
    (hcompat : ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ioo (t - δ t) (t + δ t),
      ∀ m : ℤ, s + m ∈ Ioo (t' - δ t') (t' + δ t') →
        ∃ φ : ℝ → ℝ, ContDiffAt ℝ ∞ φ (r t s) ∧ ∀ᶠ u in 𝓝 s, r t' (u + m) = φ (r t u)) :
    ∃ τ : ℝ ≃ₜ ℝ, StrictMono τ ∧ τ 0 = 0 ∧ (∀ x, ∀ k : ℤ, τ (x + k) = τ x + k) ∧
      ∀ x, ∃ t ∈ Ico (0 : ℝ) 1, ∃ k : ℤ, τ x + k ∈ Ioo (t - δ t) (t + δ t) ∧
        ContDiffAt ℝ ∞ (fun y => r t (τ y + k)) x ∧ 0 < deriv (fun y => r t (τ y + k)) x := by
  classical
  -- finitely many windows cover a period
  have hnb : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, ∃ k : ℤ,
      s + k ∈ Ioo (t - δ t / 2) (t + δ t / 2) := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have := (hδ 0 ⟨le_rfl, one_pos⟩).1
      exact ⟨0, ⟨le_rfl, one_pos⟩, -1, by push_cast; constructor <;> linarith⟩
    · have := (hδ s ⟨hs.1, hlt⟩).1
      exact ⟨s, ⟨hs.1, hlt⟩, 0, by push_cast; constructor <;> linarith⟩
  choose! θ hθ κ hκ using hnb
  obtain ⟨F₀, hF₀, hcover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun s => (fun u => u + (κ s : ℝ)) ⁻¹' Ioo (θ s - δ (θ s) / 2) (θ s + δ (θ s) / 2))
    fun s hs => (isOpen_Ioo.preimage (by fun_prop)).mem_nhds (hκ s hs)
  set Θ : Finset ℝ := F₀.image θ
  have hΘ : ∀ t ∈ Θ, t ∈ Ico (0 : ℝ) 1 := by
    simp only [Θ, Finset.mem_image]
    rintro _ ⟨s, hs, rfl⟩
    exact hθ s (hF₀ s hs)
  have hcov : ∀ u : ℝ, ∃ t ∈ Θ, ∃ k : ℤ, u + k ∈ Ioo (t - δ t / 2) (t + δ t / 2) := fun u => by
    obtain ⟨s, hs, hu⟩ := mem_iUnion₂.1
      (hcover ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)
    refine ⟨θ s, Finset.mem_image_of_mem θ hs, κ s - ⌊u⌋, ?_⟩
    have : u + ((κ s - ⌊u⌋ : ℤ) : ℝ) = Int.fract u + κ s := by
      rw [Int.fract]; push_cast; ring
    rw [this]
    exact hu
  set N : ℝ := (Θ.card : ℝ)
  have hN : 0 < N := by
    obtain ⟨t, ht, -⟩ := hcov 0
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨t, ht⟩)
  -- the sum of the steps
  set F : ℝ → ℝ := fun u => ∑ t ∈ Θ, periodicStep t (δ t) (r t) u with hF
  have hδ1 : ∀ t ∈ Θ, 0 < δ t ∧ δ t < 1 := fun t ht =>
    ⟨(hδ t (hΘ t ht)).1, (hδ t (hΘ t ht)).2.trans_lt (by norm_num)⟩
  have hFper : ∀ u, ∀ k : ℤ, F (u + k) = F u + N * k := fun u k => by
    simp only [hF, periodicStep_add_int, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hFc : Continuous F := continuous_finsetSum _ fun t ht =>
    continuous_periodicStep (hδ1 t ht).1 (hδ1 t ht).2 (hc t (hΘ t ht)) (hm t (hΘ t ht))
  have hGm : ∀ t ∈ Θ, Monotone (periodicStep t (δ t) (r t)) := fun t ht =>
    monotone_periodicStep (hδ1 t ht).1 (hm t (hΘ t ht))
  have hstep : ∀ t ∈ Θ, ∀ u ∈ Ioo (t - δ t) (t + δ t), periodicStep t (δ t) (r t) u =
      smoothStep (r t (t - δ t / 2)) (r t (t + δ t / 2)) (r t u) := fun t ht u hu =>
    periodicStep_eq_smoothStep (hδ1 t ht).1 (hδ1 t ht).2 (hm t (hΘ t ht)) (Ioo_subset_Icc_self hu)
      ⟨by linarith [hu.1, (hδ t (hΘ t ht)).2], by linarith [hu.2, (hδ t (hΘ t ht)).2]⟩
  have hFm : StrictMono F := fun u v huv => by
    obtain ⟨t, ht, k, hk⟩ := hcov u
    have hd := (hδ1 t ht).1
    suffices h : F (u + k) < F (v + k) by
      rw [hFper, hFper] at h
      linarith
    obtain ⟨w, hw₁, hw₂⟩ := exists_between
      (lt_min (show u + (k : ℝ) < v + k by linarith) hk.2)
    rw [lt_min_iff] at hw₂
    refine Finset.sum_lt_sum (fun i hi => hGm i hi (by linarith)) ⟨t, ht, ?_⟩
    refine lt_of_lt_of_le ?_ (hGm t ht hw₂.1.le)
    have hu' : u + (k : ℝ) ∈ Ioo (t - δ t) (t + δ t) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hw' : w ∈ Ioo (t - δ t) (t + δ t) := ⟨by linarith [hk.1], by linarith⟩
    rw [hstep t ht _ hu', hstep t ht _ hw']
    have hmm := (hm t (hΘ t ht)).monotoneOn
    exact strictMonoOn_smoothStep
      ⟨hmm ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self hu') hk.1.le,
        hmm (Ioo_subset_Icc_self hu') ⟨by linarith, by linarith⟩ hk.2.le⟩
      ⟨hmm ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self hw') (hk.1.trans hw₁).le,
        hmm (Ioo_subset_Icc_self hw') ⟨by linarith, by linarith⟩ hw₂.2.le⟩
      (hm t (hΘ t ht) (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hw') hw₁)
  -- its inverse
  set Λ : ℝ → ℝ := fun u => (F u - F 0) / N with hΛ
  have hΛm : StrictMono Λ := fun u v h => by
    simp only [hΛ]
    gcongr
    exact hFm h
  have hΛper : ∀ u, ∀ k : ℤ, Λ (u + k) = Λ u + k := fun u k => by
    simp only [hΛ, hFper]
    field_simp
    ring
  have hΛ0 : Λ 0 = 0 := by simp [hΛ]
  have hΛc : Continuous Λ := (hFc.sub continuous_const).div_const _
  have hΛs : Function.Surjective Λ := fun y => by
    have hk : ∀ k : ℤ, Λ k = k := fun k => by simpa [hΛ0] using hΛper 0 k
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show (⌊y⌋ : ℝ) ≤ (⌊y⌋ + 1 : ℤ) by simp)
      hΛc.continuousOn (show y ∈ Icc (Λ ⌊y⌋) (Λ (⌊y⌋ + 1 : ℤ)) by
        rw [hk, hk]
        push_cast
        exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩)
    exact ⟨u, hu⟩
  set e := hΛm.orderIsoOfSurjective Λ hΛs
  have hτ : ∀ y, Λ (e.symm y) = y := fun y => e.apply_symm_apply y
  have hτper : ∀ x, ∀ k : ℤ, e.symm (x + k) = e.symm x + k := fun x k =>
    hΛm.injective (by rw [hτ, hΛper, hτ])
  refine ⟨e.symm.toHomeomorph, e.symm.strictMono, hΛm.injective ((hτ 0).trans hΛ0.symm), hτper,
    fun x => ?_⟩
  obtain ⟨t, ht, k, hk⟩ := hcov (e.symm x)
  have hd := (hδ1 t ht).1
  set s := e.symm x + (k : ℝ) with hs
  have hsw : s ∈ Ioo (t - δ t) (t + δ t) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  refine ⟨t, hΘ t ht, k, hsw, ?_⟩
  -- the inverse in the coordinate of the window
  set x₀ := r t s with hx₀
  have hsI : s ∈ Icc (t - δ t) (t + δ t) := Ioo_subset_Icc_self hsw
  have hrc : ContinuousAt (r t) s :=
    (hc t (hΘ t ht)).continuousAt (Icc_mem_nhds hsw.1 hsw.2)
  have hone : ∀ t' ∈ Θ, ∃ Φ : ℝ → ℝ, ContDiffAt ℝ ∞ Φ x₀ ∧ (t' = t → 0 < deriv Φ x₀) ∧
      ∀ᶠ u in 𝓝 s, periodicStep t' (δ t') (r t') u = Φ (r t u) := by
    intro t' ht'
    by_cases he : t' = t
    · subst he
      refine ⟨smoothStep (r t' (t' - δ t' / 2)) (r t' (t' + δ t' / 2)),
        (contDiff_smoothStep _ _).contDiffAt, fun _ => deriv_smoothStep_pos
          (hm t' (hΘ t' ht') ⟨by linarith, by linarith⟩ hsI hk.1)
          (hm t' (hΘ t' ht') hsI ⟨by linarith, by linarith⟩ hk.2), ?_⟩
      filter_upwards [Ioo_mem_nhds hsw.1 hsw.2] with u hu
      exact hstep t' ht' u hu
    obtain ⟨hd', hd''⟩ := hδ t' (hΘ t' ht')
    have hlh := step_ends_lt (hδ1 t' ht').1 (hm t' (hΘ t' ht'))
    set j := ⌊s - t' + 1 / 2⌋
    have h1 : (j : ℝ) ≤ s - t' + 1 / 2 := Int.floor_le _
    have h2 : s - t' + 1 / 2 < j + 1 := Int.lt_floor_add_one _
    have hev : ∀ᶠ u in 𝓝 s, periodicStep t' (δ t') (r t') u = j + smoothStep (r t' (t' - δ t' / 2))
        (r t' (t' + δ t' / 2)) (r t' (max (t' - δ t') (min (t' + δ t') (u - j)))) := by
      filter_upwards [Ioo_mem_nhds (show (j : ℝ) + (t' + δ t' / 2 - 1) < s by linarith)
        (show s < j + (t' - δ t' / 2 + 1) by linarith)] with u hu
      exact periodicStep_eq (hδ1 t' ht').1 (hδ1 t' ht').2 (hm t' (hΘ t' ht'))
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmono := (hm t' (hΘ t' ht')).monotoneOn
    rcases lt_or_ge (s - (j : ℝ)) (t' - δ t' / 2) with hlo | hlo
    · refine ⟨fun _ => j, contDiffAt_const, fun h => absurd h he, ?_⟩
      filter_upwards [hev, Iio_mem_nhds (show s < j + (t' - δ t' / 2) by linarith)] with u hu hu'
      rw [hu, smoothStep_of_le hlh (hmono ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        ⟨by linarith, by linarith⟩
        (max_le (by linarith) ((min_le_right _ _).trans (by linarith [mem_Iio.1 hu'])))), add_zero]
    rcases lt_or_ge (t' + δ t' / 2) (s - (j : ℝ)) with hhi | hhi
    · refine ⟨fun _ => j + 1, contDiffAt_const, fun h => absurd h he, ?_⟩
      filter_upwards [hev, Ioi_mem_nhds (show (j : ℝ) + (t' + δ t' / 2) < s by linarith)]
        with u hu hu'
      rw [hu, smoothStep_of_ge hlh (hmono ⟨by linarith, by linarith⟩
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        (le_max_of_le_right (le_min (by linarith) (by linarith [mem_Ioi.1 hu']))))]
    have hwin : s + ((-j : ℤ) : ℝ) ∈ Ioo (t' - δ t') (t' + δ t') := by
      push_cast
      constructor <;> linarith
    obtain ⟨φ, hφ, hφe⟩ := hcompat t (hΘ t ht) t' (hΘ t' ht') s hsw (-j) hwin
    refine ⟨fun y => j + smoothStep (r t' (t' - δ t' / 2)) (r t' (t' + δ t' / 2)) (φ y),
      contDiffAt_const.add ((contDiff_smoothStep _ _).contDiffAt.comp x₀ hφ),
      fun h => absurd h he, ?_⟩
    push_cast at hwin hφe
    filter_upwards [hev, hφe, Ioo_mem_nhds (show (j : ℝ) + (t' - δ t') < s by linarith [hwin.1])
      (show s < j + (t' + δ t') by linarith [hwin.2])] with u hu hu' hu''
    rw [hu, ← hu', min_eq_right (by linarith [hu''.2]), max_eq_right (by linarith [hu''.1]),
      sub_eq_add_neg u]
  choose! Φ hΦs hΦpos hΦe using hone
  have hΦ0 : ∀ t' ∈ Θ, 0 ≤ deriv (Φ t') x₀ := fun t' ht' => by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hΦe t' ht').and (Ioo_mem_nhds hsw.1 hsw.2))
    have hK : ∀ u ∈ Icc (s - ε / 2) (s + ε / 2),
        periodicStep t' (δ t') (r t') u = Φ t' (r t u) ∧ u ∈ Icc (t - δ t) (t + δ t) := fun u hu =>
      (hball (show dist u s < ε by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])).imp id
          fun h => Ioo_subset_Icc_self h
    refine deriv_nonneg_of_monotoneOn_comp (a := s - ε / 2) (b := s + ε / 2) (by linarith)
      (by linarith) ((hc t (hΘ t ht)).mono fun u hu => (hK u hu).2)
      ((hm t (hΘ t ht)).mono fun u hu => (hK u hu).2) (fun u hu v hv huv => ?_)
      ((hΦs t' ht').differentiableAt (by simp))
    simp only [Function.comp_apply, ← (hK u hu).1, ← (hK v hv).1]
    exact hGm t' ht' huv
  set Ψ : ℝ → ℝ := fun y => ∑ t' ∈ Θ, Φ t' y with hΨ
  have hΨs : ContDiffAt ℝ ∞ Ψ x₀ := ContDiffAt.sum fun t' ht' => hΦs t' ht'
  set D := deriv Ψ x₀ with hD
  have hDpos : 0 < D := by
    rw [hD, hΨ, deriv_fun_sum fun t' ht' => (hΦs t' ht').differentiableAt (by simp)]
    exact Finset.sum_pos' hΦ0 ⟨t, ht, hΦpos t ht rfl⟩
  have hder : HasFDerivAt Ψ
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 D hDpos.ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      x₀ := by
    have h := (hΨs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    simp [hD]
  set P := hΨs.toOpenPartialHomeomorph Ψ hder (by simp)
  have hx₀P : x₀ ∈ P.source := hΨs.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hinv : ContDiffAt ℝ ∞ P.symm (Ψ x₀) := hΨs.to_localInverse hder (by simp)
  have hcomp : ∀ᶠ y in 𝓝 x, Ψ (r t (e.symm y + k)) = N * (y + k) + F 0 ∧
      r t (e.symm y + k) ∈ P.source := by
    have hcs : Tendsto (fun y => e.symm y + (k : ℝ)) (𝓝 x) (𝓝 s) :=
      ((e.symm.toHomeomorph.continuous.tendsto x).add_const _)
    have hΨe : ∀ᶠ u in 𝓝 s, F u = Ψ (r t u) := by
      filter_upwards [(Finset.eventually_all _).2 hΦe] with u hu
      exact Finset.sum_congr rfl hu
    filter_upwards [hcs.eventually hΨe,
      (hrc.tendsto.comp hcs).eventually (P.open_source.mem_nhds hx₀P)] with y hy hy'
    refine ⟨?_, hy'⟩
    rw [← hy, hFper]
    have h := hτ y
    simp only [hΛ, div_eq_iff hN.ne'] at h
    linear_combination h
  have heq : (fun y => r t (e.symm y + k)) =ᶠ[𝓝 x] fun y => P.symm (N * (y + k) + F 0) :=
    hcomp.mono fun y hy => by
      simp only
      rw [← hy.1]
      exact (P.left_inv hy.2).symm
  have hat : N * (x + k) + F 0 = Ψ x₀ := hcomp.self_of_nhds.1.symm
  have hsmooth : ContDiffAt ℝ ∞ (fun y => P.symm (N * (y + k) + F 0)) x :=
    (show ContDiffAt ℝ ∞ P.symm (N * (x + k) + F 0) from hat.symm ▸ hinv).comp x (by fun_prop)
  refine ⟨hsmooth.congr_of_eventuallyEq heq, ?_⟩
  have hψd := ((hsmooth.congr_of_eventuallyEq heq).differentiableAt (by simp)).hasDerivAt
  set ψ' := deriv (fun y => r t (e.symm y + k)) x
  have h1 := (hΨs.differentiableAt (by simp)).hasDerivAt.comp x hψd
  have h2 : HasDerivAt (fun y => N * (y + k) + F 0) (N * 1) x :=
    (((hasDerivAt_id x).add_const _).const_mul N).add_const _
  have h3 := h1.unique (h2.congr_of_eventuallyEq (hcomp.mono fun y hy => hy.1))
  rw [mul_one] at h3
  have h4 : 0 < ψ' := by
    refine pos_of_mul_pos_right (a := D) ?_ hDpos.le
    show 0 < deriv Ψ x₀ * ψ'
    linarith
  exact h4

end Real
