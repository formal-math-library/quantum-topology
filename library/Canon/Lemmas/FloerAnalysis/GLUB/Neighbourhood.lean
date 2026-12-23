/-
Neighbourhoods of broken trajectories in the uniform topology.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Sequences

/-!
# Neighbourhoods of broken trajectories

A trajectory is a map `u : σ → ℝ → X`, of `(s, t)`, with limits at both ends, uniform in `s`.  It
is near the broken pair `(f₁, f₂)` when, for two times `a < b` far apart, it is uniformly close to
the translate of `f₁` to `a` up to the middle time and to the translate of `f₂` to `b` after it.

## Main results

* `FloerAnalysis.GLUB.IsNearBroken.shift`, `FloerAnalysis.GLUB.isOpen_isNearBroken`: these
  neighbourhoods are invariant under translation and open for uniform convergence.
* `FloerAnalysis.GLUB.not_tendstoUniformly_splice`: a sequence near a broken pair of non-constant
  pieces, at times growing apart, converges to no trajectory.
* `FloerAnalysis.GLUB.exists_forall_not_isNearBroken`: two broken pairs which are not translates
  of one another have disjoint neighbourhoods.
* `FloerAnalysis.GLUB.exists_lift_subseq`: sequences lift along open maps, after passing to a
  subsequence.
-/

open Set Filter Topology

namespace FloerAnalysis.GLUB

variable {σ X : Type*} [MetricSpace X]

/-- The map `f` of `(s, t)` tends to `x` as `t → -∞` and to `y` as `t → ∞`, uniformly in `s`. -/
structure HasLimits (f : σ → ℝ → X) (x y : X) : Prop where
  /-- The limit at `-∞`. -/
  atBot : ∀ ε > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (f s t) x < ε
  /-- The limit at `+∞`. -/
  atTop : ∀ ε > 0, ∃ R : ℝ, ∀ s, ∀ t, R ≤ t → dist (f s t) y < ε

/-- The map `f₁` moved to the time `a` up to the middle of `a` and `b`, followed by the map `f₂`
moved to the time `b`. -/
noncomputable def splice (f₁ f₂ : σ → ℝ → X) (a b : ℝ) : σ → ℝ → X :=
  fun s t => if t ≤ (a + b) / 2 then f₁ s (t - a) else f₂ s (t - b)

omit [MetricSpace X] in
/-- Up to the middle the spliced map is the first piece. -/
theorem splice_add_left (f₁ f₂ : σ → ℝ → X) {a b t : ℝ} (ht : t < (b - a) / 2) (s : σ) :
    splice f₁ f₂ a b s (a + t) = f₁ s t := by
  have : a + t ≤ (a + b) / 2 := by linarith
  simp [splice, this]

omit [MetricSpace X] in
/-- After the middle the spliced map is the second piece. -/
theorem splice_add_right (f₁ f₂ : σ → ℝ → X) {a b t : ℝ} (ht : -((b - a) / 2) < t) (s : σ) :
    splice f₁ f₂ a b s (b + t) = f₂ s t := by
  have : ¬ b + t ≤ (a + b) / 2 := by linarith
  simp [splice, this]

omit [MetricSpace X] in
/-- Translating both times translates the spliced map. -/
theorem splice_sub (f₁ f₂ : σ → ℝ → X) (a b c : ℝ) (s : σ) (t : ℝ) :
    splice f₁ f₂ (a - c) (b - c) s t = splice f₁ f₂ a b s (t + c) := by
  have h : t ≤ (a - c + (b - c)) / 2 ↔ t + c ≤ (a + b) / 2 := by
    constructor <;> intro <;> linarith
  simp only [splice, h, sub_sub_eq_add_sub]

/-- The map `u` is within less than `ε` of the broken pair `(f₁, f₂)`, spliced at two times more
than `1/ε` apart. -/
def IsNearBroken (f₁ f₂ : σ → ℝ → X) (ε : ℝ) (u : σ → ℝ → X) : Prop :=
  ∃ a b δ : ℝ, δ < ε ∧ ε⁻¹ < b - a ∧ ∀ s t, dist (u s t) (splice f₁ f₂ a b s t) ≤ δ

namespace IsNearBroken

variable {f₁ f₂ u : σ → ℝ → X} {ε ε' : ℝ}

/-- A smaller neighbourhood lies in a larger one. -/
theorem mono (h : IsNearBroken f₁ f₂ ε u) (hε : 0 < ε) (hle : ε ≤ ε') :
    IsNearBroken f₁ f₂ ε' u := by
  obtain ⟨a, b, δ, hδ, hab, hd⟩ := h
  exact ⟨a, b, δ, hδ.trans_le hle, (inv_anti₀ hε hle).trans_lt hab, hd⟩

/-- The neighbourhoods are invariant under translation. -/
theorem shift (h : IsNearBroken f₁ f₂ ε u) (c : ℝ) :
    IsNearBroken f₁ f₂ ε fun s t => u s (t + c) := by
  obtain ⟨a, b, δ, hδ, hab, hd⟩ := h
  refine ⟨a - c, b - c, δ, hδ, by linarith, fun s t => ?_⟩
  rw [splice_sub]
  exact hd s (t + c)

end IsNearBroken

/-- The neighbourhoods of a broken pair are open for uniform convergence. -/
theorem isOpen_isNearBroken {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (π : σ → ℝ → K) (f₁ f₂ : σ → ℝ → X) (ε : ℝ) :
    IsOpen {u : C(K, X) | IsNearBroken f₁ f₂ ε fun s t => u (π s t)} := by
  refine Metric.isOpen_iff.2 fun u hu => ?_
  obtain ⟨a, b, δ, hδ, hab, hd⟩ := hu
  refine ⟨(ε - δ) / 2, by linarith, fun v hv => ⟨a, b, (ε + δ) / 2, by linarith, hab,
    fun s t => ?_⟩⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := v) (g := u) (π s t)
  have h2 := dist_triangle (v (π s t)) (u (π s t)) (splice f₁ f₂ a b s t)
  have h3 := hd s t
  have h4 := Metric.mem_ball.1 hv
  linarith

/-- The times of a piece that stays away from the incoming limit of a uniform limit are bounded
below. -/
theorem eventually_le_of_tendstoUniformly {u : ℕ → σ → ℝ → X} {v : σ → ℝ → X} {x : X} {ε : ℝ}
    (hv : ∀ η > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (v s t) x < η)
    (hu : ∀ η > 0, ∀ᶠ n in atTop, ∀ s t, dist (u n s t) (v s t) < η) {a : ℕ → ℝ} {s₀ : σ}
    {t₀ : ℝ} {p : X} (hp : ε < dist p x)
    (hclose : ∀ᶠ n in atTop, dist (u n s₀ (a n + t₀)) p ≤ ε) :
    ∃ C : ℝ, ∀ᶠ n in atTop, C < a n := by
  obtain ⟨R, hR⟩ := hv ((dist p x - ε) / 2) (by linarith)
  refine ⟨R - t₀, ?_⟩
  filter_upwards [hclose, hu ((dist p x - ε) / 2) (by linarith)] with n hn hn'
  by_contra hle
  have h1 := hR s₀ (a n + t₀) (by linarith [not_lt.1 hle])
  have h2 := hn' s₀ (a n + t₀)
  have h3 := dist_triangle4 p (u n s₀ (a n + t₀)) (v s₀ (a n + t₀)) x
  rw [dist_comm] at hn
  linarith

/-- A sequence close to a broken pair of non-constant pieces, spliced at times growing apart,
converges uniformly to no trajectory between the ends of the pair. -/
theorem not_tendstoUniformly_splice {u : ℕ → σ → ℝ → X} {v f₁ f₂ : σ → ℝ → X} {x z : X} {ε : ℝ}
    (hv : HasLimits v x z) (h₁ : ∃ s t, ε < dist (f₁ s t) x) (h₂ : ∃ s t, ε < dist (f₂ s t) z)
    {a b : ℕ → ℝ} (hab : Tendsto (fun n => b n - a n) atTop atTop)
    (hclose : ∀ᶠ n in atTop, ∀ s t, dist (u n s t) (splice f₁ f₂ (a n) (b n) s t) ≤ ε) :
    ¬ ∀ η > 0, ∀ᶠ n in atTop, ∀ s t, dist (u n s t) (v s t) < η := by
  intro hu
  obtain ⟨s₁, t₁, ht₁⟩ := h₁
  obtain ⟨s₂, t₂, ht₂⟩ := h₂
  obtain ⟨C, hC⟩ := eventually_le_of_tendstoUniformly (a := a) hv.atBot hu ht₁ (by
    filter_upwards [hclose, hab.eventually_gt_atTop (2 * t₁)] with n hn hg
    simpa [splice_add_left f₁ f₂ (show t₁ < (b n - a n) / 2 by linarith)] using
      hn s₁ (a n + t₁))
  obtain ⟨D, hD⟩ := eventually_le_of_tendstoUniformly (u := fun n s t => u n s (-t))
    (v := fun s t => v s (-t)) (a := fun n => -b n) (s₀ := s₂) (t₀ := -t₂)
    (fun η hη => by
      obtain ⟨R, hR⟩ := hv.atTop η hη
      exact ⟨-R, fun s t ht => hR s (-t) (by linarith)⟩)
    (fun η hη => (hu η hη).mono fun n hn s t => hn s (-t)) ht₂ (by
    filter_upwards [hclose, hab.eventually_gt_atTop (-2 * t₂)] with n hn hg
    show dist (u n s₂ (-(-b n + -t₂))) (f₂ s₂ t₂) ≤ ε
    rw [neg_add, neg_neg, neg_neg,
      ← splice_add_right f₁ f₂ (show -((b n - a n) / 2) < t₂ by linarith) s₂]
    exact hn s₂ (b n + t₂))
  obtain ⟨n, hCn, hDn, hn⟩ := (hC.and (hD.and (hab.eventually_gt_atTop (-D - C)))).exists
  linarith

section Translates

variable {f f' : σ → ℝ → X} {x : X} {u : ℕ → σ → ℝ → X} {a a' g g' ε : ℕ → ℝ}

/-- If one sequence follows `f` from the times `a n` and `f'` from the times `a' n`, and `f` is
somewhere away from the incoming limit of `f'`, then `a' n - a n` is bounded above. -/
theorem eventually_sub_lt (hf' : ∀ η > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (f' s t) x < η)
    (hne : ∃ s t, f s t ≠ x) (hg : Tendsto g atTop atTop) (hg' : Tendsto g' atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n s t, t < g n → dist (u n s (a n + t)) (f s t) ≤ ε n)
    (h' : ∀ n s t, t < g' n → dist (u n s (a' n + t)) (f' s t) ≤ ε n) :
    ∃ C : ℝ, ∀ᶠ n in atTop, a' n - a n < C := by
  obtain ⟨s₀, t₀, hne⟩ := hne
  have hd : 0 < dist (f s₀ t₀) x := dist_pos.2 hne
  obtain ⟨R, hR⟩ := hf' (dist (f s₀ t₀) x / 3) (by positivity)
  refine ⟨t₀ - R, ?_⟩
  filter_upwards [hg.eventually_gt_atTop t₀, hg'.eventually_gt_atTop R,
    hε.eventually_lt_const (show 0 < dist (f s₀ t₀) x / 3 by positivity)] with n hn hn' hεn
  by_contra hle
  have hlt : t₀ + a n - a' n ≤ R := by linarith [not_lt.1 hle]
  have h1 := h n s₀ t₀ hn
  have h2 := h' n s₀ (t₀ + a n - a' n) (hlt.trans_lt hn')
  rw [show a' n + (t₀ + a n - a' n) = a n + t₀ by ring] at h2
  have h3 := hR s₀ (t₀ + a n - a' n) hlt
  have h4 := dist_triangle4 (f s₀ t₀) (u n s₀ (a n + t₀)) (f' s₀ (t₀ + a n - a' n)) x
  rw [dist_comm] at h1
  linarith

/-- If one sequence follows two non-constant maps with the same incoming limit, on windows
growing to the right and from times of its own choice, then a subsequence of the differences of
the times converges, and by the limit one map is a translate of the other. -/
theorem exists_eq_translate (hf : ∀ η > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (f s t) x < η)
    (hf' : ∀ η > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (f' s t) x < η) (hne : ∃ s t, f s t ≠ x)
    (hne' : ∃ s t, f' s t ≠ x) (hcont : ∀ s, Continuous (f' s)) (hg : Tendsto g atTop atTop)
    (hg' : Tendsto g' atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n s t, t < g n → dist (u n s (a n + t)) (f s t) ≤ ε n)
    (h' : ∀ n s t, t < g' n → dist (u n s (a' n + t)) (f' s t) ≤ ε n) :
    ∃ (τ : ℝ) (k : ℕ → ℕ), StrictMono k ∧ Tendsto (fun n => a' (k n) - a (k n)) atTop (𝓝 τ) ∧
      ∀ s t, f s t = f' s (t - τ) := by
  obtain ⟨C, hC⟩ := eventually_sub_lt hf' hne hg hg' hε h h'
  obtain ⟨D, hD⟩ := eventually_sub_lt hf hne' hg' hg hε h' h
  have hmem : ∀ᶠ n in atTop, a' n - a n ∈ Icc (-D) C := by
    filter_upwards [hC, hD] with n h1 h2
    constructor <;> linarith
  obtain ⟨τ, -, k, hk, hτ⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  refine ⟨τ, k, hk, hτ, fun s t => dist_le_zero.1 ?_⟩
  have hlim : Tendsto (fun n => dist (f s t) (f' s (t - (a' (k n) - a (k n))))) atTop
      (𝓝 (dist (f s t) (f' s (t - τ)))) :=
    (((continuous_const.dist (hcont s)).comp (continuous_const.sub continuous_id)).tendsto τ).comp
      hτ
  refine le_of_tendsto_of_tendsto hlim
    (show Tendsto (fun n => ε (k n) + ε (k n)) atTop (𝓝 0) by
      simpa using (hε.comp hk.tendsto_atTop).add (hε.comp hk.tendsto_atTop)) ?_
  filter_upwards [(hg.comp hk.tendsto_atTop).eventually_gt_atTop t,
    (hg'.comp hk.tendsto_atTop).eventually_gt_atTop (t + D),
    hk.tendsto_atTop.eventually hmem] with n hn hn' hτn
  have h1 := h (k n) s t hn
  have h2 := h' (k n) s (t - (a' (k n) - a (k n))) (by
    simp only [Function.comp_apply] at hn'
    linarith [hτn.1])
  rw [show a' (k n) + (t - (a' (k n) - a (k n))) = a (k n) + t by ring] at h2
  have h3 := dist_triangle (f s t) (u (k n) s (a (k n) + t))
    (f' s (t - (a' (k n) - a (k n))))
  rw [dist_comm] at h1
  linarith

end Translates

/-- **Disjointness.**  Two broken pairs of non-constant trajectories with the same outer ends,
not both pieces of which are translates of one another, have disjoint neighbourhoods. -/
theorem exists_forall_not_isNearBroken {f₁ f₂ f₁' f₂' : σ → ℝ → X} {x y y' z : X}
    (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z) (h₁' : HasLimits f₁' x y')
    (h₂' : HasLimits f₂' y' z) (hne₁ : ∃ s t, f₁ s t ≠ x) (hne₁' : ∃ s t, f₁' s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hne₂' : ∃ s t, f₂' s t ≠ z)
    (hc₁ : ∀ s, Continuous (f₁' s)) (hc₂ : ∀ s, Continuous (f₂' s))
    (hdiff : ¬((∃ τ : ℝ, ∀ s t, f₁ s t = f₁' s (t - τ)) ∧
      ∃ τ : ℝ, ∀ s t, f₂ s t = f₂' s (t - τ))) :
    ∃ ε > 0, ∀ ε', 0 < ε' → ε' ≤ ε → ∀ u : σ → ℝ → X,
      ¬(IsNearBroken f₁ f₂ ε' u ∧ IsNearBroken f₁' f₂' ε' u) := by
  by_contra hno
  push Not at hno
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  choose ε hε hεle u hu hu' using fun n : ℕ => hno (1 / (n + 1)) (hpos n)
  choose a b δ hδ hgap hd using hu
  choose a' b' δ' hδ' hgap' hd' using hu'
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n => (hε n).le) hεle tendsto_one_div_add_atTop_nhds_zero_nat
  have hinv : Tendsto (fun n => (ε n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨hε0, .of_forall hε⟩).inv_tendsto_nhdsGT_zero
  have hg : Tendsto (fun n => (b n - a n) / 2) atTop atTop :=
    (tendsto_atTop_mono (fun n => (hgap n).le) hinv).atTop_div_const two_pos
  have hg' : Tendsto (fun n => (b' n - a' n) / 2) atTop atTop :=
    (tendsto_atTop_mono (fun n => (hgap' n).le) hinv).atTop_div_const two_pos
  refine hdiff ⟨(exists_eq_translate h₁.atBot h₁'.atBot hne₁ hne₁' hc₁ hg hg' hε0
    (u := u) (a := a) (a' := a') (fun n s t ht => ?_) fun n s t ht => ?_).imp
      fun _ ⟨_, _, _, h⟩ => h, ?_⟩
  · rw [← splice_add_left (f₁) (f₂) ht s]
    exact (hd n s (a n + t)).trans (hδ n).le
  · rw [← splice_add_left (f₁') (f₂') ht s]
    exact (hd' n s (a' n + t)).trans (hδ' n).le
  · have hrev : ∀ {f : σ → ℝ → X} {p q : X}, HasLimits f p q →
        ∀ η > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (f s (-t)) q < η := fun hf η hη => by
      obtain ⟨R, hR⟩ := hf.atTop η hη
      exact ⟨-R, fun s t ht => hR s (-t) (by linarith)⟩
    obtain ⟨τ, -, -, -, hτ⟩ := exists_eq_translate (f := fun s t => f₂ s (-t))
      (f' := fun s t => f₂' s (-t)) (u := fun n s t => u n s (-t)) (a := fun n => -b n)
      (a' := fun n => -b' n) (hrev h₂) (hrev h₂')
      (hne₂.imp fun s ⟨t, ht⟩ => ⟨-t, by simpa using ht⟩)
      (hne₂'.imp fun s ⟨t, ht⟩ => ⟨-t, by simpa using ht⟩)
      (fun s => (hc₂ s).comp continuous_neg) hg hg' hε0
      (fun n s t ht => by
        show dist (u n s (-(-b n + t))) (f₂ s (-t)) ≤ ε n
        rw [← splice_add_right f₁ f₂ (neg_lt_neg ht) s, neg_add_rev, neg_neg, add_comm]
        exact (hd n s _).trans (hδ n).le)
      (fun n s t ht => by
        show dist (u n s (-(-b' n + t))) (f₂' s (-t)) ≤ ε n
        rw [← splice_add_right f₁' f₂' (neg_lt_neg ht) s, neg_add_rev, neg_neg, add_comm]
        exact (hd' n s _).trans (hδ' n).le)
    refine ⟨-τ, fun s t => ?_⟩
    simpa [sub_eq_add_neg, add_comm] using hτ s (-t)

/-- A sequence converging to the image of a point under an open map lifts, after passing to a
subsequence, to a sequence converging to the point. -/
theorem exists_lift_subseq {A B : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [TopologicalSpace B] {q : A → B} (hq : IsOpenMap q) {p : A} {x : ℕ → B}
    (hx : Tendsto x atTop (𝓝 (q p))) :
    ∃ (k : ℕ → ℕ) (y : ℕ → A), StrictMono k ∧ Tendsto y atTop (𝓝 p) ∧
      ∀ n, q (y n) = x (k n) := by
  obtain ⟨U, hU⟩ := (𝓝 p).exists_antitone_basis
  obtain ⟨k, hk, hmem⟩ := extraction_forall_of_eventually fun m =>
    hx (hq.image_mem_nhds (hU.toHasBasis.mem_of_mem (i := m) trivial))
  choose y hy hyx using hmem
  exact ⟨k, y, hk, hU.tendsto hy, hyx⟩

end FloerAnalysis.GLUB
