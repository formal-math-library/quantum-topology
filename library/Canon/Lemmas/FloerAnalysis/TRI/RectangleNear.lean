/-
The ends of a space of rectangles at which the modulus degenerates.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes

/-!
# Rectangles near two triangles

In the coordinate of the strip in which the first left vertex is the origin a rectangle of
modulus `h` has its second one at the height `h`.  It is near a pair of triangles when it is
uniformly close to the first triangle followed by the second moved to a height that differs
little from `h` and is large.  So the modulus is the neck length: it is continuous, and gluing
stated for rectangles of a given modulus gives an end of the space of rectangles (Ozsváth and
Szabó, §8.4.3).

## Main results

* `FloerAnalysis.IsNearSplit`: the neighbourhoods.
* `FloerAnalysis.isOpen_isNearSplit`, `FloerAnalysis.IsNearSplit.mono`.
* `FloerAnalysis.exists_forall_not_isNearSplit`: different pairs have disjoint neighbourhoods.
* `FloerAnalysis.exists_isSplicedAt_of_isNearSplit`: very near a pair maps are spliced at the
  modulus.
* `FloerAnalysis.exists_modulus_end`: the end of one pair, from existence and uniqueness for
  large moduli.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

open GLUB

variable {σ X : Type*} [MetricSpace X]

/-- The map `u` of modulus `h` is within less than `ε` of `f₁` followed by `f₂` moved to a height
that is greater than `1/ε` and within less than `ε` of `h`. -/
def IsNearSplit (f₁ f₂ : σ → ℝ → X) (ε h : ℝ) (u : σ → ℝ → X) : Prop :=
  ∃ b δ : ℝ, δ < ε ∧ ε⁻¹ < b ∧ |b - h| < ε ∧
    ∀ s t, dist (u s t) (GLUB.splice f₁ f₂ 0 b s t) ≤ δ

variable {f₁ f₂ f₁' f₂' u : σ → ℝ → X} {ε ε' h : ℝ}

/-- A smaller neighbourhood lies in a larger one. -/
theorem IsNearSplit.mono (hu : IsNearSplit f₁ f₂ ε h u) (hε : 0 < ε) (hle : ε ≤ ε') :
    IsNearSplit f₁ f₂ ε' h u := by
  obtain ⟨b, δ, hδ, hb, hbh, hd⟩ := hu
  exact ⟨b, δ, hδ.trans_le hle, (inv_anti₀ hε hle).trans_lt hb, hbh.trans_le hle, hd⟩

/-- A map spliced at the modulus is near the pair. -/
theorem isNearSplit_of_isSplicedAt (hu : IsSplicedAt f₁ f₂ ε 0 h u) (hε : 0 < ε) (hlt : ε < ε') :
    IsNearSplit f₁ f₂ ε' h u :=
  ⟨h, ε, hlt, (inv_anti₀ hε hlt.le).trans_lt (by simpa using hu.1),
    by simpa using hε.trans hlt, hu.2⟩

/-- Very near a pair the modulus is large. -/
theorem IsNearSplit.inv_sub_lt (hu : IsNearSplit f₁ f₂ ε h u) : ε⁻¹ - ε < h := by
  obtain ⟨b, δ, -, hb, hbh, -⟩ := hu
  linarith [(abs_lt.1 hbh).2]

/-- The second pieces are read at heights that differ by less than twice the size. -/
theorem IsNearSplit.exists_dist_le (hu : IsNearSplit f₁ f₂ ε h u)
    (hu' : IsNearSplit f₁' f₂' ε h u) :
    ∃ b b', ε⁻¹ < b ∧ ε⁻¹ < b' ∧ |b - b'| < 2 * ε ∧
      ∀ s t, dist (GLUB.splice f₁ f₂ 0 b s t) (GLUB.splice f₁' f₂' 0 b' s t) < 2 * ε := by
  obtain ⟨b, δ, hδ, hb, hbh, hd⟩ := hu
  obtain ⟨b', δ', hδ', hb', hbh', hd'⟩ := hu'
  refine ⟨b, b', hb, hb', ?_, fun s t => ?_⟩
  · rw [abs_lt] at hbh hbh' ⊢
    constructor <;> linarith
  · linarith [dist_triangle_left (GLUB.splice f₁ f₂ 0 b s t) (GLUB.splice f₁' f₂' 0 b' s t) (u s t),
      hd s t, hd' s t]

variable {A K : Type*} [TopologicalSpace A] [TopologicalSpace K] [CompactSpace K]
  {ev : A → C(K, X)} {L : A → ℝ} {π : σ → ℝ → K}

/-- The neighbourhoods are open. -/
theorem isOpen_isNearSplit (hev : Continuous ev) (hL : Continuous L) (π : σ → ℝ → K)
    (f₁ f₂ : σ → ℝ → X) (ε : ℝ) :
    IsOpen {a : A | IsNearSplit f₁ f₂ ε (L a) fun s t => ev a (π s t)} := by
  refine isOpen_iff_eventually.2 fun a ⟨b, δ, hδ, hb, hbh, hd⟩ => ?_
  filter_upwards [(hev.tendsto a).eventually (Metric.ball_mem_nhds _ (show 0 < (ε - δ) / 2 by
    linarith)), (((continuous_const.sub hL).abs).tendsto a).eventually_lt_const hbh] with a' ha' hh
  refine ⟨b, (ε + δ) / 2, by linarith, hb, hh, fun s t => ?_⟩
  have h1 := (ContinuousMap.dist_apply_le_dist (f := ev a') (g := ev a) (π s t)).trans_lt ha'
  linarith [dist_triangle (ev a' (π s t)) (ev a (π s t)) (GLUB.splice f₁ f₂ 0 b s t), hd s t]

omit [TopologicalSpace A] [CompactSpace K] in
/-- **Different pairs.**  Pairs that differ in one of the two pieces have disjoint
neighbourhoods. -/
theorem exists_forall_not_isNearSplit (hc₂ : ∀ s, Continuous (f₂' s))
    (hne : (∃ s t, f₁ s t ≠ f₁' s t) ∨ ∃ s t, f₂ s t ≠ f₂' s t) :
    ∃ ε > 0, ∀ a : A, ¬ (IsNearSplit f₁ f₂ ε (L a) (fun s t => ev a (π s t)) ∧
      IsNearSplit f₁' f₂' ε (L a) fun s t => ev a (π s t)) := by
  rcases hne with ⟨s, t, hne⟩ | ⟨s, t, hne⟩
  · have hd : 0 < dist (f₁ s t) (f₁' s t) := dist_pos.2 hne
    have hD : 0 < 2 * |t| + 1 := by positivity
    set ε := min (dist (f₁ s t) (f₁' s t) / 3) (2 * |t| + 1)⁻¹
    have hε : 0 < ε := lt_min (by positivity) (inv_pos.2 hD)
    refine ⟨ε, hε, fun a ⟨hu, hu'⟩ => ?_⟩
    obtain ⟨b, b', hb, hb', -, hdist⟩ := hu.exists_dist_le hu'
    have hinv : 2 * |t| + 1 ≤ ε⁻¹ :=
      (inv_inv _).symm.trans_le (inv_anti₀ hε (min_le_right _ _))
    have ht := le_abs_self t
    have h1 := hdist s t
    rw [← zero_add t, splice_add_left f₁ f₂ (show t < (b - 0) / 2 by linarith),
      splice_add_left f₁' f₂' (show t < (b' - 0) / 2 by linarith)] at h1
    linarith [show ε ≤ dist (f₁ s t) (f₁' s t) / 3 from min_le_left _ _]
  · have hd : 0 < dist (f₂ s t) (f₂' s t) := dist_pos.2 hne
    obtain ⟨η, hη, hcont⟩ :=
      Metric.continuousAt_iff.1 (hc₂ s).continuousAt (dist (f₂ s t) (f₂' s t) / 3) (by positivity)
    have hD : 0 < 2 * |t| + 3 := by positivity
    set ε := min (min (dist (f₂ s t) (f₂' s t) / 3) (η / 2)) (2 * |t| + 3)⁻¹
    have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (inv_pos.2 hD)
    refine ⟨ε, hε, fun a ⟨hu, hu'⟩ => ?_⟩
    obtain ⟨b, b', hb, hb', hbb, hdist⟩ := hu.exists_dist_le hu'
    have hinv : 2 * |t| + 3 ≤ ε⁻¹ :=
      (inv_inv _).symm.trans_le (inv_anti₀ hε (min_le_right _ _))
    have hle₁ : ε ≤ dist (f₂ s t) (f₂' s t) / 3 := (min_le_left _ _).trans (min_le_left _ _)
    have hle₂ : ε ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hone : ε ≤ 1 :=
      (min_le_right _ _).trans (inv_le_one_of_one_le₀ (by linarith [abs_nonneg t]))
    have hbb' := abs_lt.1 hbb
    have ht := neg_abs_le t
    have h1 := hdist s (b + t)
    rw [splice_add_right f₁ f₂ (show -((b - 0) / 2) < t by linarith),
      show b + t = b' + (t + (b - b')) by ring,
      splice_add_right f₁' f₂' (show -((b' - 0) / 2) < t + (b - b') by linarith)] at h1
    have h2 : dist (f₂' s (t + (b - b'))) (f₂' s t) < dist (f₂ s t) (f₂' s t) / 3 :=
      hcont (by rw [Real.dist_eq, add_sub_cancel_left]; linarith)
    linarith [dist_triangle (f₂ s t) (f₂' s (t + (b - b'))) (f₂' s t)]

omit [TopologicalSpace A] [CompactSpace K] in
/-- **Very near a pair a map is spliced at its modulus.** -/
theorem exists_isSplicedAt_of_isNearSplit [TopologicalSpace σ] [CompactSpace σ] {x y z : X}
    (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2) {εU : ℝ} (hεU : 0 < εU) :
    ∃ ε > 0, ∀ (h : ℝ) (w : σ → ℝ → X), IsNearSplit f₁ f₂ ε h w →
      IsSplicedAt f₁ f₂ εU 0 h w := by
  obtain ⟨η, hη, G, hS⟩ := exists_dist_splice_le h₁ h₂ hc₁ hc₂ (half_pos hεU)
  set D := |G| + εU⁻¹ + 1
  have hD : 0 < D := by positivity
  set ε := min (min (εU / 2) (min η 1)) D⁻¹
  have hε : 0 < ε := by positivity
  have hεU' : ε ≤ εU / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεD : D ≤ ε⁻¹ := (inv_inv D).symm.trans_le (inv_anti₀ hε (min_le_right _ _))
  refine ⟨ε, hε, fun h w ⟨b, δ, hδ, hb, hbh, hd⟩ => ?_⟩
  have hG := le_abs_self G
  have hG' := abs_nonneg G
  have hDdef : D = |G| + εU⁻¹ + 1 := rfl
  have hinv : 0 < εU⁻¹ := inv_pos.2 hεU
  refine ⟨by linarith [(abs_lt.1 hbh).2], fun s t => ?_⟩
  have h3 := hS 0 b 0 h (by linarith) (by simpa using hη.le)
    (by rw [abs_sub_comm]; linarith) s t
  linarith [dist_triangle (w s t) (GLUB.splice f₁ f₂ 0 b s t)
    (GLUB.splice f₁ f₂ 0 h s t), hd s t]

omit [CompactSpace K] in
/-- **The end of one pair.**  With a map of every large modulus spliced at the modulus and
uniqueness of these, the modulus is a neck length with the properties that an end needs. -/
theorem exists_modulus_end [TopologicalSpace σ] [CompactSpace σ] (hL : Continuous L) {x y z : X}
    (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2)
    (hex : ∀ ε > 0, ∃ T : ℝ, ∀ g > T, ∃ a,
      L a = g ∧ IsSplicedAt f₁ f₂ ε 0 g fun s t => ev a (π s t))
    (huniq : ∃ ε > 0, ∃ T : ℝ, ∀ a a', T < L a → L a = L a' →
      IsSplicedAt f₁ f₂ ε 0 (L a) (fun s t => ev a (π s t)) →
      IsSplicedAt f₁ f₂ ε 0 (L a) (fun s t => ev a' (π s t)) → a = a') :
    (∀ T, ∃ ε > 0, ∀ a, IsNearSplit f₁ f₂ ε (L a) (fun s t => ev a (π s t)) → T < L a) ∧
      (∀ ε > 0, ∃ T, ∀ g > T, ∃ a,
        IsNearSplit f₁ f₂ ε (L a) (fun s t => ev a (π s t)) ∧ L a = g) ∧
      (∃ ε > 0, InjOn L {a | IsNearSplit f₁ f₂ ε (L a) fun s t => ev a (π s t)}) ∧
      ∀ p, ∃ ε > 0, ∀ᶠ a in 𝓝 p, ¬ IsNearSplit f₁ f₂ ε (L a) fun s t => ev a (π s t) := by
  have hlarge : ∀ T, ∃ ε > 0, ∀ a,
      IsNearSplit f₁ f₂ ε (L a) (fun s t => ev a (π s t)) → T < L a := fun T => by
    refine ⟨(|T| + 2)⁻¹, by positivity, fun a ha => ?_⟩
    have h1 := ha.inv_sub_lt
    rw [inv_inv] at h1
    have h2 : (|T| + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg T])
    linarith [le_abs_self T]
  refine ⟨hlarge, fun ε hε => ?_, ?_, fun p => ?_⟩
  · obtain ⟨T, hT⟩ := hex (ε / 2) (half_pos hε)
    refine ⟨T, fun g hg => ?_⟩
    obtain ⟨a, rfl, ha⟩ := hT g hg
    exact ⟨a, isNearSplit_of_isSplicedAt ha (half_pos hε) (by linarith), rfl⟩
  · obtain ⟨εU, hεU, TU, hU⟩ := huniq
    obtain ⟨εS, hεS, hspl⟩ := exists_isSplicedAt_of_isNearSplit h₁ h₂ hc₁ hc₂ hεU
    obtain ⟨εT, hεT, hT⟩ := hlarge TU
    have hε : 0 < min εS εT := lt_min hεS hεT
    refine ⟨_, hε, fun a ha a' ha' heq => hU a a' (hT a (ha.mono hε (min_le_right _ _))) heq
      (hspl _ _ (ha.mono hε (min_le_left _ _))) ?_⟩
    rw [heq]
    exact hspl _ _ (ha'.mono hε (min_le_left _ _))
  · obtain ⟨ε, hε, hεp⟩ := hlarge (L p + 1)
    refine ⟨ε, hε, ((hL.tendsto p).eventually_lt_const (lt_add_one _)).mono fun a ha hnear => ?_⟩
    linarith [hεp a hnear]

end FloerAnalysis
