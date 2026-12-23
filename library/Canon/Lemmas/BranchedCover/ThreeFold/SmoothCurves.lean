/-
Sets of smooth curves are images of links.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.UnitSpeedArc
import Canon.Lemmas.Knot.CarrierComponents
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Sets of smooth curves are links

A compact set that is near each of its points a regular smooth arc is the image of a link.  A
curve of unit speed in the set extends to all times, as every point leaves room for a fixed
amount of time; it is periodic, with embedded image, and finitely many of these images fill the
set.

## Main results

* `BranchedCover.IsSmoothCurves.exists_link`: the set is the image of a link.
* `BranchedCover.IsSmoothCurves.exists_knot`: a connected one is the image of a knot.
* `Knot.Link.nonempty_homeomorph_carrier`: the image of a link is a sum of circles.
* `Knot.Link.isPreconnected_range_diff_singleton`: a component less a point stays connected.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace BranchedCover

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ρ : X → F} {K : Set X}
  (h : IsSmoothCurves I K) (hρ : ContMDiff I 𝓘(ℝ, F) ∞ ρ)
  (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) ρ x))

include h hρ himm

/-- Every track can be continued for a fixed amount of time. -/
theorem exists_continuation_radius :
    ∃ ε > 0, ∀ (g : ℝ → X) (s : Set ℝ) (t : ℝ), IsTrack I ρ K g s → IsOpen s → t ∈ s →
      ∃ k : ℝ → X, IsTrack I ρ K k (Ioo (t - ε) (t + ε)) ∧ k t = g t ∧
        deriv (ρ ∘ k) t = deriv (ρ ∘ g) t := by
  have hloc : ∀ y ∈ K, ∃ W ∈ 𝓝 y, ∃ d > 0, ∃ Γ a b O, IsUnitArc I ρ K Γ a b O ∧
      Ioo (-(2 * d)) (2 * d) ⊆ Ioo a b ∧ K ∩ W ⊆ Γ '' Ioo (-d) d := by
    intro y hy
    obtain ⟨Γ, a, b, O, hΓ, -, ha, hb, h0⟩ := h.exists_isUnitArc hρ himm hy
    have hd : 0 < min (-a) b / 2 := by
      have := lt_min (neg_pos.2 ha) hb
      linarith
    have h1 := min_le_left (-a) b
    have h2 := min_le_right (-a) b
    obtain ⟨W, hW, hWim⟩ := hΓ.image_open (Ioo (-(min (-a) b / 2)) (min (-a) b / 2))
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) isOpen_Ioo
    have hyW : y ∈ K ∩ W := hWim ▸ h0 ▸ mem_image_of_mem Γ ⟨neg_lt_zero.2 hd, hd⟩
    exact ⟨W, hW.mem_nhds hyW.2, _, hd, Γ, a, b, O, hΓ,
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, hWim.ge⟩
  choose! W hW d hd Γ a b O hΓ hsub hWim using hloc
  obtain ⟨T, hTK, hT⟩ := h.isCompact.elim_nhds_subcover W hW
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > 0, ∀ y ∈ T, ε ≤ d y := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨T.inf' hne d, (Finset.lt_inf'_iff hne).2 fun y hy => hd y (hTK y hy),
        fun y hy => Finset.inf'_le d hy⟩
  refine ⟨ε, hε, fun g s t hg hs ht => ?_⟩
  obtain ⟨y, hy, hgW⟩ := mem_iUnion₂.1 (hT (hg t ht).1)
  have hyK := hTK y hy
  obtain ⟨u₀, hu₀, hgu⟩ := hWim y hyK ⟨(hg t ht).1, hgW⟩
  have hsub0 : Ioo (-d y) (d y) ⊆ Ioo (a y) (b y) := fun x hx =>
    hsub y hyK ⟨by linarith [hd y hyK, hx.1], by linarith [hd y hyK, hx.2]⟩
  have hgO : g t ∈ O y := by
    have : Γ y u₀ ∈ K ∩ O y := (hΓ y hyK).image_eq ▸ mem_image_of_mem _ (hsub0 hu₀)
    exact hgu ▸ this.2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and
    (hs.mem_nhds ht) ((hg.continuousAt ht).preimage_mem_nhds ((hΓ y hyK).isOpen.mem_nhds hgO)))
  obtain ⟨e, c, he, hgc⟩ := (hΓ y hyK).exists_eq_affine hρ Metric.isOpen_ball
    (convex_ball t r).isPreconnected (hg.mono fun u hu => (hball u hu).1)
    fun u hu => (hball u hu).2
  obtain ⟨htm, htv⟩ := hgc t (Metric.mem_ball_self hr)
  have hu : e * t + c = u₀ := (hΓ y hyK).injOn htm (hsub0 hu₀) (htv.symm.trans hgu.symm)
  refine ⟨fun u => Γ y (e * u + c), ((hΓ y hyK).track.comp_affine hρ he c).mono fun u hu' => ?_,
    htv.symm, ?_⟩
  · refine hsub y hyK ?_
    have := hεd y hy
    constructor <;> rcases he with rfl | rfl <;> linarith [hu'.1, hu'.2, hu₀.1, hu₀.2]
  · refine EventuallyEq.deriv_eq ?_
    filter_upwards [Metric.ball_mem_nhds t hr] with u hu'
    simp [(hgc u hu').2]

/-- **Every point lies on a track through all times.** -/
theorem exists_isTrack_univ {y : X} (hy : y ∈ K) :
    ∃ g : ℝ → X, IsTrack I ρ K g univ ∧ g 0 = y := by
  obtain ⟨ε, hε, hext⟩ := exists_continuation_radius h hρ himm
  obtain ⟨Γ, a, b, O, hΓ, -, ha, hb, hΓ0⟩ := h.exists_isUnitArc hρ himm hy
  set R : ℕ → ℝ := fun n => ε * (n + 1) / 2 with hR
  have hRpos : ∀ n, ε / 2 ≤ R n := fun n => by
    have : 0 ≤ ε * n := by positivity
    simp only [hR]
    linarith
  have key : ∀ n : ℕ, ∃ k : ℝ → X, IsTrack I ρ K k (Ioo (-R n) (R n)) ∧ k 0 = y ∧
      deriv (ρ ∘ k) 0 = deriv (ρ ∘ Γ) 0 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨k, hk, hk0, hkd⟩ := hext Γ _ 0 hΓ.track isOpen_Ioo ⟨ha, hb⟩
      refine ⟨k, hk.mono fun x hx => ?_, hk0.trans hΓ0, hkd⟩
      simp only [hR, Nat.cast_zero, mem_Ioo] at hx ⊢
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨k, hk, hk0, hkd⟩ := ih
      have hn := hRpos n
      have hsucc : R (n + 1) = R n + ε / 2 := by simp only [hR]; push_cast; ring
      obtain ⟨kR, hkR, hkR0, hkRd⟩ := hext k _ (R n - ε / 4) hk isOpen_Ioo
        ⟨by linarith, by linarith⟩
      obtain ⟨kL, hkL, hkL0, hkLd⟩ := hext k _ (-R n + ε / 4) hk isOpen_Ioo
        ⟨by linarith, by linarith⟩
      have eR : EqOn k kR (Ioo (R n - ε / 2) (R n)) :=
        (hk.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩).eqOn h hρ himm isOpen_Ioo
          isPreconnected_Ioo (hkR.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (t₀ := R n - ε / 4) ⟨by linarith, by linarith⟩ hkR0.symm hkRd.symm
      have eL : EqOn k kL (Ioo (-R n) (-R n + ε / 2)) :=
        (hk.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩).eqOn h hρ himm isOpen_Ioo
          isPreconnected_Ioo (hkL.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (t₀ := -R n + ε / 4) ⟨by linarith, by linarith⟩ hkL0.symm hkLd.symm
      classical
      set k' : ℝ → X := fun u => if u ∈ Ioo (-R n) (R n) then k u else if 0 < u then kR u else kL u
        with hk'
      have h0 : k' =ᶠ[𝓝 0] k := by
        filter_upwards [Ioo_mem_nhds (show -R n < 0 by linarith) (show 0 < R n by linarith)]
          with u hu
        simp only [hk', if_pos hu]
      refine ⟨k', IsTrack.of_eventuallyEq fun t ht => ?_, h0.eq_of_nhds.trans hk0,
        (EventuallyEq.deriv_eq (h0.fun_comp ρ)).trans hkd⟩
      rw [hsucc] at ht
      by_cases htn : t ∈ Ioo (-R n) (R n)
      · refine ⟨k, _, hk, htn, ?_⟩
        filter_upwards [Ioo_mem_nhds htn.1 htn.2] with u hu
        simp only [hk', if_pos (show u ∈ Ioo (-R n) (R n) from hu)]
      by_cases htp : 0 < t
      · have htR : R n ≤ t := not_lt.1 fun hlt => htn ⟨by linarith, hlt⟩
        refine ⟨kR, _, hkR, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        filter_upwards [Ioi_mem_nhds (show R n - ε / 2 < t by linarith)] with u hu
        simp only [mem_Ioi] at hu
        simp only [hk']
        by_cases hun : u ∈ Ioo (-R n) (R n)
        · rw [if_pos hun]
          exact eR ⟨hu, hun.2⟩
        · rw [if_neg hun, if_pos (by linarith)]
      · have htL : t ≤ -R n := not_lt.1 fun hlt => htn ⟨hlt, by linarith [not_lt.1 htp]⟩
        refine ⟨kL, _, hkL, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        filter_upwards [Iio_mem_nhds (show t < -R n + ε / 2 by linarith)] with u hu
        simp only [mem_Iio] at hu
        simp only [hk']
        by_cases hun : u ∈ Ioo (-R n) (R n)
        · rw [if_pos hun]
          exact eL ⟨hun.1, hu⟩
        · rw [if_neg hun, if_neg (by linarith)]
  choose k hk hk0 hkd using key
  set N : ℝ → ℕ := fun u => ⌈2 * |u| / ε⌉₊ with hN
  have hNm : ∀ u, u ∈ Ioo (-R (N u)) (R (N u)) := fun u => by
    have h1 : 2 * |u| / ε < (N u : ℝ) + 1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
    rw [div_lt_iff₀ hε] at h1
    refine abs_lt.1 (?_ : |u| < R (N u))
    simp only [hR]
    linarith
  have hagree : ∀ m n, ∀ u, |u| < R m → |u| < R n → k m u = k n u := fun m n u hm hn =>
    ((hk m).mono fun x hx => abs_lt.1 ((abs_lt.2 hx).trans_le (min_le_left _ _))).eqOn h hρ himm
      isOpen_Ioo isPreconnected_Ioo
      ((hk n).mono fun x hx => abs_lt.1 ((abs_lt.2 hx).trans_le (min_le_right _ _)))
      (t₀ := 0) ⟨neg_lt_zero.2 (lt_min (by linarith [hRpos m]) (by linarith [hRpos n])),
        lt_min (by linarith [hRpos m]) (by linarith [hRpos n])⟩
      ((hk0 m).trans (hk0 n).symm) ((hkd m).trans (hkd n).symm) (abs_lt.1 (lt_min hm hn))
  refine ⟨fun u => k (N u) u, IsTrack.of_eventuallyEq fun t _ =>
    ⟨k (N t), _, hk _, hNm t, ?_⟩, hk0 _⟩
  filter_upwards [Ioo_mem_nhds (hNm t).1 (hNm t).2] with u hu
  exact hagree _ _ u (abs_lt.2 (hNm u)) (abs_lt.2 hu)

/-- A track through all times maps open sets of times to open pieces of the set. -/
theorem IsTrack.exists_image_eq {g : ℝ → X} (hg : IsTrack I ρ K g univ) {S : Set ℝ}
    (hS : IsOpen S) : ∃ W, IsOpen W ∧ g '' S = K ∩ W := by
  have hloc : ∀ t ∈ S, ∃ W, IsOpen W ∧ g t ∈ W ∧ K ∩ W ⊆ g '' S := by
    intro t ht
    obtain ⟨Γ, a, b, O, hΓ, htO, -, -, -⟩ := h.exists_isUnitArc hρ himm (hg t (mem_univ t)).1
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and
      (hS.mem_nhds ht) ((hg.continuousAt (mem_univ t)).preimage_mem_nhds (hΓ.isOpen.mem_nhds htO)))
    obtain ⟨e, c, he, hgc⟩ := hΓ.exists_eq_affine hρ Metric.isOpen_ball
      (convex_ball t r).isPreconnected (hg.mono (subset_univ _)) fun u hu => (hball u hu).2
    obtain ⟨W, hW, hWim⟩ := hΓ.image_open ((fun u => e * u + c) '' Metric.ball t r)
      (image_subset_iff.2 fun u hu => (hgc u hu).1) (by
        rcases he with rfl | rfl
        · exact ((Homeomorph.mulLeft₀ (1 : ℝ) one_ne_zero).trans
            (Homeomorph.addRight c)).isOpenMap _ Metric.isOpen_ball
        · exact ((Homeomorph.mulLeft₀ (-1 : ℝ) (by norm_num)).trans
            (Homeomorph.addRight c)).isOpenMap _ Metric.isOpen_ball)
    have hgim : g '' Metric.ball t r = K ∩ W := by
      rw [← hWim, image_image]
      exact image_congr fun u hu => (hgc u hu).2
    have htW : g t ∈ K ∩ W := hgim ▸ mem_image_of_mem g (Metric.mem_ball_self hr)
    exact ⟨W, hW, htW.2, hgim.ge.trans (image_mono fun u hu => (hball u hu).1)⟩
  choose! W hW htW hsub using hloc
  refine ⟨⋃ t ∈ S, W t, isOpen_biUnion hW, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hg t (mem_univ t)).1, mem_biUnion ht (htW t ht)⟩
  · rintro x ⟨hxK, hx⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    exact hsub t ht ⟨hxK, hxt⟩

/-- The image of a track through all times is compact. -/
theorem IsTrack.isCompact_range {g : ℝ → X} (hg : IsTrack I ρ K g univ) :
    IsCompact (range g) := by
  refine h.isCompact.of_isClosed_subset (closure_subset_iff_isClosed.1 fun y hy => ?_)
    (range_subset_iff.2 fun t => (hg t (mem_univ t)).1)
  have hyK : y ∈ K := h.isCompact.isClosed.closure_subset
    (closure_mono (range_subset_iff.2 fun t => (hg t (mem_univ t)).1) hy)
  obtain ⟨Γ, a, b, O, hΓ, hyO, ha, hb, hΓ0⟩ := h.exists_isUnitArc hρ himm hyK
  obtain ⟨_, hO, t, rfl⟩ := mem_closure_iff.1 hy O hΓ.isOpen hyO
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hg.continuousAt (mem_univ t)).preimage_mem_nhds (hΓ.isOpen.mem_nhds hO))
  obtain ⟨e, c, he, hgc⟩ := hΓ.exists_eq_affine hρ Metric.isOpen_ball
    (convex_ball t r).isPreconnected (hg.mono (subset_univ _)) hball
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hinv : ∀ v, e * (e * v + -(e * c)) + c = v := fun v => by
    linear_combination (v - c) * hee
  have hev : Γ =ᶠ[𝓝 (e * t + c)] fun v => g (e * v + -(e * c)) := by
    have hc : ContinuousAt (fun v => e * v + -(e * c)) (e * t + c) := by fun_prop
    have : e * (e * t + c) + -(e * c) = t := by linear_combination t * hee
    filter_upwards [hc.preimage_mem_nhds (t := Metric.ball t r)
      (by rw [this]; exact Metric.ball_mem_nhds t hr)] with v hv
    rw [(hgc _ hv).2, hinv]
  have heq := hΓ.track.eqOn h hρ himm isOpen_Ioo isPreconnected_Ioo
    ((hg.comp_affine hρ he (-(e * c))).mono (by simp)) (hgc t (Metric.mem_ball_self hr)).1
    hev.eq_of_nhds (EventuallyEq.deriv_eq (hev.fun_comp ρ))
  exact ⟨_, (heq ⟨ha, hb⟩).symm.trans hΓ0⟩

/-- At a common point two tracks have equal or opposite velocities. -/
theorem IsTrack.deriv_eq_or_eq_neg {g g' : ℝ → X} (hg : IsTrack I ρ K g univ)
    (hg' : IsTrack I ρ K g' univ) {s t : ℝ} (he : g s = g' t) :
    deriv (ρ ∘ g') t = deriv (ρ ∘ g) s ∨ deriv (ρ ∘ g') t = -deriv (ρ ∘ g) s := by
  obtain ⟨Γ, a, b, O, hΓ, hsO, -, -, -⟩ := h.exists_isUnitArc hρ himm (hg s (mem_univ s)).1
  have haux : ∀ {k : ℝ → X}, IsTrack I ρ K k univ → ∀ u, k u ∈ O → ∃ p ∈ Ioo a b,
      k u = Γ p ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ deriv (ρ ∘ k) u = e • deriv (ρ ∘ Γ) p := by
    intro k hk u hu
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hk.continuousAt (mem_univ u)).preimage_mem_nhds (hΓ.isOpen.mem_nhds hu))
    obtain ⟨e, c, hec, hkc⟩ := hΓ.exists_eq_affine hρ Metric.isOpen_ball
      (convex_ball u r).isPreconnected (hk.mono (subset_univ _)) hball
    obtain ⟨hm, hv⟩ := hkc u (Metric.mem_ball_self hr)
    refine ⟨_, hm, hv, e, hec, ?_⟩
    rw [← hΓ.track.deriv_comp_affine hρ hm]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Metric.ball_mem_nhds u hr] with w hw
    simp [(hkc w hw).2]
  obtain ⟨p, hp, hps, e, hec, hd⟩ := haux hg s hsO
  obtain ⟨q, hq, hqt, e', hec', hd'⟩ := haux hg' t (he ▸ hsO)
  obtain rfl := hΓ.injOn hp hq (hps.symm.trans (he.trans hqt))
  rw [hd, hd']
  rcases hec with rfl | rfl <;> rcases hec' with rfl | rfl <;> simp

/-- Tracks that meet have one image. -/
theorem IsTrack.range_eq {g g' : ℝ → X} (hg : IsTrack I ρ K g univ)
    (hg' : IsTrack I ρ K g' univ) {s t : ℝ} (he : g s = g' t) : range g = range g' := by
  obtain ⟨e, hee, hd⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ deriv (ρ ∘ g') t = e • deriv (ρ ∘ g) s := by
    rcases hg.deriv_eq_or_eq_neg h hρ himm hg' he with h1 | h1
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h1⟩
  have hst : e * t + (s - e * t) = s := by ring
  have heq := hg'.eqOn h hρ himm isOpen_univ isPreconnected_univ
    ((hg.comp_affine hρ hee (s - e * t)).mono (by simp)) (mem_univ t)
    (by show g' t = g (e * t + (s - e * t)); rw [hst, he])
    (by rw [hd, hg.deriv_comp_affine hρ (mem_univ _), hst])
  have hee' : e * e = 1 := by rcases hee with rfl | rfl <;> norm_num
  refine Subset.antisymm (range_subset_iff.2 fun u => ⟨e * (u - (s - e * t)), ?_⟩)
    (range_subset_iff.2 fun u => ⟨_, (heq (mem_univ u)).symm⟩)
  rw [heq (mem_univ _)]
  show g _ = g u
  congr 1
  linear_combination (u - (s - e * t)) * hee'

/-- Two times at one point differ by a period. -/
theorem IsTrack.periodic_of_eq {g : ℝ → X} (hg : IsTrack I ρ K g univ) {s t : ℝ}
    (he : g s = g t) : Periodic g (t - s) := by
  rcases hg.deriv_eq_or_eq_neg h hρ himm hg he with hd | hd
  · intro u
    have hst : (1 : ℝ) * s + (t - s) = t := by ring
    have heq := hg.eqOn h hρ himm isOpen_univ isPreconnected_univ
      ((hg.comp_affine hρ (Or.inl rfl) (t - s)).mono (by simp)) (mem_univ s)
      (by show g s = g (1 * s + (t - s)); rw [hst, he])
      (by rw [hg.deriv_comp_affine hρ (mem_univ _), hst, hd, one_smul])
    have := heq (mem_univ u)
    simpa using this.symm
  · exfalso
    have hst : (-1 : ℝ) * s + (s + t) = t := by ring
    have heq := hg.eqOn h hρ himm isOpen_univ isPreconnected_univ
      ((hg.comp_affine hρ (Or.inr rfl) (s + t)).mono (by simp)) (mem_univ s)
      (by show g s = g (-1 * s + (s + t)); rw [hst, he])
      (by rw [hg.deriv_comp_affine hρ (mem_univ _), hst, hd, smul_neg, neg_one_smul, neg_neg])
    have hm : (-1 : ℝ) * ((s + t) / 2) + (s + t) = (s + t) / 2 := by ring
    have h1 : deriv (ρ ∘ g) ((s + t) / 2) =
        deriv (ρ ∘ fun u => g (-1 * u + (s + t))) ((s + t) / 2) :=
      congrArg (fun k => deriv (ρ ∘ k) _) (funext fun u => heq (mem_univ u))
    rw [hg.deriv_comp_affine hρ (mem_univ _), hm, neg_one_smul, ← sub_eq_zero, sub_neg_eq_add,
      ← two_smul ℝ, smul_eq_zero] at h1
    have h2 := (hg ((s + t) / 2) (mem_univ _)).2.2
    rw [h1.resolve_left two_ne_zero, norm_zero] at h2
    exact zero_ne_one h2

/-- A track through all times runs around a circle. -/
theorem IsTrack.exists_period {g : ℝ → X} (hg : IsTrack I ρ K g univ) :
    ∃ T > 0, Periodic g T ∧ ∀ s t, g s = g t → ∃ k : ℤ, s - t = k * T := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t => hg.continuousAt (mem_univ t)
  have hne : ¬ Injective g := by
    intro hinj
    have hW : ∀ n : ℕ, ∃ W, IsOpen W ∧ g '' Ioo (-(n : ℝ) - 1) (n + 1) = K ∩ W :=
      fun n => hg.exists_image_eq h hρ himm isOpen_Ioo
    choose W hWo hWim using hW
    have hcov : range g ⊆ ⋃ n, W n := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt |t|
      have : g t ∈ K ∩ W n := hWim n ▸ mem_image_of_mem g
        ⟨by linarith [(abs_lt.1 hn).1], by linarith [(abs_lt.1 hn).2]⟩
      exact mem_iUnion.2 ⟨n, this.2⟩
    obtain ⟨T, hT⟩ := (hg.isCompact_range h hρ himm).elim_finite_subcover W hWo hcov
    obtain ⟨n, hn⟩ := T.bddAbove
    obtain ⟨m, hm, hgm⟩ := mem_iUnion₂.1 (hT ⟨(n : ℝ) + 1, rfl⟩)
    obtain ⟨u, hu, hgu⟩ : g ((n : ℝ) + 1) ∈ g '' Ioo (-(m : ℝ) - 1) (m + 1) := by
      rw [hWim]
      exact ⟨(hg _ (mem_univ _)).1, hgm⟩
    have : (m : ℝ) ≤ n := by exact_mod_cast hn hm
    linarith [hinj hgu, hu.2]
  obtain ⟨s, t, he, hst⟩ : ∃ s t, g s = g t ∧ s ≠ t := by simpa [Injective] using hne
  set P : Set ℝ := {T | 0 < T ∧ Periodic g T}
  have hPne : P.Nonempty := by
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · exact ⟨t - s, sub_pos.2 hlt, hg.periodic_of_eq h hρ himm he⟩
    · exact ⟨s - t, sub_pos.2 hlt, hg.periodic_of_eq h hρ himm he.symm⟩
  obtain ⟨Γ, a, b, O, hΓ, h0O, -, -, -⟩ := h.exists_isUnitArc hρ himm (hg 0 (mem_univ 0)).1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hg.continuousAt (mem_univ 0)).preimage_mem_nhds (hΓ.isOpen.mem_nhds h0O))
  obtain ⟨e, c, hec, hgc⟩ := hΓ.exists_eq_affine hρ Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected (hg.mono (subset_univ _)) hball
  have hlow : ∀ T ∈ P, r ≤ T := fun T hT => by
    by_contra hlt
    have hTb : T ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hT.1]
      exact not_le.1 hlt
    have h0b : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
    have hgT : g T = g 0 := by simpa using hT.2 0
    have := hΓ.injOn (hgc T hTb).1 (hgc 0 h0b).1
      ((hgc T hTb).2.symm.trans (hgT.trans (hgc 0 h0b).2))
    rcases hec with rfl | rfl <;> linarith [hT.1]
  have hbdd : BddBelow P := ⟨r, hlow⟩
  have hT0 : r ≤ sInf P := le_csInf hPne hlow
  have hperT : Periodic g (sInf P) := fun u =>
    (isClosed_eq (hc.comp (continuous_const.add continuous_id)) continuous_const
      : IsClosed {T | g (u + T) = g u}).closure_subset_iff.2 (fun T hT => hT.2 u)
      (csInf_mem_closure hPne hbdd)
  have hpos : 0 < sInf P := hr.trans_le hT0
  refine ⟨sInf P, hpos, hperT, fun u v huv => ⟨toIcoDiv hpos 0 (u - v), ?_⟩⟩
  by_contra hne'
  have hmem := toIcoMod_mem_Ico hpos 0 (u - v)
  rw [zero_add] at hmem
  have heq : toIcoMod hpos 0 (u - v) = (u - v) - toIcoDiv hpos 0 (u - v) • sInf P := rfl
  rw [zsmul_eq_mul] at heq
  have hper : Periodic g (toIcoMod hpos 0 (u - v)) := by
    rw [heq]
    exact (hg.periodic_of_eq h hρ himm huv.symm).sub_period (hperT.int_mul _)
  have hnz : toIcoMod hpos 0 (u - v) ≠ 0 := fun h0 => hne' (by rw [heq] at h0; linarith)
  exact absurd (csInf_le hbdd ⟨hmem.1.lt_of_ne hnz.symm, hper⟩) (not_le.2 hmem.2)

/-- The set is the image of a link, for a given immersion of the manifold. -/
theorem exists_link_of_immersion [IsManifold I ∞ X] :
    ∃ (m : ℕ) (L : Knot.Link I X m), L.carrier = K := by
  choose! g hg hg0 using fun y (hy : y ∈ K) => exists_isTrack_univ h hρ himm hy
  have hnhds : ∀ y ∈ K, ∃ W ∈ 𝓝 y, K ∩ W ⊆ range (g y) := by
    intro y hy
    obtain ⟨W, hW, hWim⟩ := (hg y hy).exists_image_eq h hρ himm isOpen_univ
    rw [image_univ] at hWim
    have : g y 0 ∈ K ∩ W := hWim ▸ mem_range_self 0
    exact ⟨W, hW.mem_nhds (hg0 y hy ▸ this.2), hWim.ge⟩
  choose! W hW hWsub using hnhds
  obtain ⟨T, hTK, hT⟩ := h.isCompact.elim_nhds_subcover W hW
  classical
  set C : Finset (Set X) := T.image fun y => range (g y)
  obtain ⟨e⟩ : Nonempty (Fin C.card ≃ C) := ⟨C.equivFin.symm⟩
  choose y hy hye using fun i => Finset.mem_image.1 (e i).2
  choose p hp hper hpinj using fun i => (hg (y i) (hTK _ (hy i))).exists_period h hρ himm
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  set γ : Fin C.card → ℝ → X := fun i t => g (y i) (p i / (2 * Real.pi) * t)
  have hrange : ∀ i, range (γ i) = range (g (y i)) := fun i =>
    (mul_left_surjective₀ (div_ne_zero (hp i).ne' hpi)).range_comp (g (y i))
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) := fun i t =>
    ContMDiffAt.comp t ((hg (y i) (hTK _ (hy i)) _ (mem_univ _)).2.1)
      (contMDiffAt_iff_contDiffAt.2 (by fun_prop))
  refine ⟨C.card,
    { toFun := γ
      contMDiff' := hsm
      periodic' := fun i t => ?_
      mfderiv_ne_zero' := fun i t h0 => ?_
      injective' := fun i j s t hst => ?_ }, ?_⟩
  · show g (y i) _ = g (y i) _
    rw [mul_add, div_mul_cancel₀ _ hpi, hper i]
  · have h1 : deriv (ρ ∘ γ i) t = (p i / (2 * Real.pi)) •
        deriv (ρ ∘ g (y i)) (p i / (2 * Real.pi) * t) := by
      have hlin : HasDerivAt (fun u => p i / (2 * Real.pi) * u) (p i / (2 * Real.pi)) t := by
        simpa using HasDerivAt.const_mul (p i / (2 * Real.pi)) (hasDerivAt_id t)
      exact ((((hg (y i) (hTK _ (hy i))).contDiffAt hρ (mem_univ _)).differentiableAt
        (by simp)).hasDerivAt.scomp t hlin).deriv
    have h2 : deriv (ρ ∘ γ i) t = 0 := by
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (ρ ∘ γ i) t (1 : ℝ) = deriv (ρ ∘ γ i) t := by
        rw [mfderiv_eq_fderiv]
        exact fderiv_apply_one_eq_deriv (f := ρ ∘ γ i)
      have h5 := mfderiv_comp_apply (I' := I) t ((hρ (γ i t)).mdifferentiableAt (by simp))
        ((hsm i t).mdifferentiableAt (by simp)) (1 : ℝ)
      rw [h0] at h5
      exact h3.symm.trans (h5.trans (map_zero _))
    have h4 := (hg (y i) (hTK _ (hy i)) (p i / (2 * Real.pi) * t) (mem_univ _)).2.2
    rw [h1, smul_eq_zero] at h2
    rw [h2.resolve_left (div_ne_zero (hp i).ne' hpi), norm_zero] at h4
    exact zero_ne_one h4
  · have hr := (hg _ (hTK _ (hy i))).range_eq h hρ himm (hg _ (hTK _ (hy j))) hst
    obtain rfl : i = j := e.injective (Subtype.ext (by rw [← hye, ← hye, hr]))
    obtain ⟨k, hk⟩ := hpinj i _ _ hst
    refine ⟨rfl, k, ?_⟩
    have := (hp i).ne'
    field_simp at hk
    linear_combination hk
  · show ⋃ i, range (γ i) = K
    refine Subset.antisymm (iUnion_subset fun i => range_subset_iff.2 fun t =>
      (hg _ (hTK _ (hy i)) _ (mem_univ _)).1) fun x hx => ?_
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hT hx)
    obtain ⟨i, hi⟩ := e.surjective ⟨range (g z), Finset.mem_image_of_mem _ hz⟩
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [hrange, hye, hi]
    exact hWsub z (hTK z hz) ⟨hx, hxz⟩

omit h hρ himm

/-- **A compact set of smooth curves is the image of a link.** -/
theorem IsSmoothCurves.exists_link [FiniteDimensional ℝ E] [CompactSpace X] [IsManifold I ∞ X]
    (hK : IsSmoothCurves I K) : ∃ (m : ℕ) (L : Knot.Link I X m), L.carrier = K := by
  obtain ⟨n, e, he, -, him⟩ := exists_embedding_euclidean_of_compact (I := I) (M := X)
  exact exists_link_of_immersion hK he him

/-- **A connected compact set of smooth curves is the image of a knot.** -/
theorem IsSmoothCurves.exists_knot [FiniteDimensional ℝ E] [CompactSpace X] [IsManifold I ∞ X]
    (hK : IsSmoothCurves I K) (hc : IsConnected K) :
    ∃ L : Knot.Link I X 1, L.carrier = K := by
  obtain ⟨m, L, hL⟩ := hK.exists_link
  have hconn : ConnectedSpace L.carrier := isConnected_iff_connectedSpace.1 (hL ▸ hc)
  obtain rfl : m = 1 := by
    rw [← L.card_connectedComponents_carrier]
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk
      ⟨_, (hL ▸ hc.nonempty).some_mem⟩⟩⟩
  exact ⟨L, hL⟩

end BranchedCover

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The image of a link is a sum of circles. -/
theorem nonempty_homeomorph_carrier [T2Space M] (L : Link I M n) :
    Nonempty (Fin n × Circle ≃ₜ L.carrier) := by
  have hf : Continuous fun p : Fin n × AddCircle (2 * Real.pi) => (L.periodic p.1).lift p.2 := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    refine continuous_coinduced_dom.2 ?_
    exact (L.contMDiff i).continuous
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmem : ∀ p : Fin n × AddCircle (2 * Real.pi), (L.periodic p.1).lift p.2 ∈ L.carrier := by
    rintro ⟨i, x⟩
    induction x using QuotientAddGroup.induction_on with
    | H t => exact mem_iUnion.2 ⟨i, t, rfl⟩
  have hbij : Bijective fun p => (⟨_, hmem p⟩ : L.carrier) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ he
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        induction y using QuotientAddGroup.induction_on with
        | H t =>
          obtain ⟨rfl, k, hk⟩ := L.injective (Subtype.ext_iff.1 he)
          refine Prod.ext rfl (QuotientAddGroup.eq.2 ?_)
          exact AddSubgroup.mem_zmultiples_iff.2 ⟨-k, by rw [neg_zsmul, zsmul_eq_mul]; linarith⟩
    · rintro ⟨x, hx⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(i, t), rfl⟩
  exact ⟨((Homeomorph.refl _).prodCongr AddCircle.homeomorphCircle'.symm).trans
    ((hf.subtype_mk hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij))⟩

/-- A component of a link less one point is connected. -/
theorem isPreconnected_range_diff_singleton (L : Link I M n) (i : Fin n) (x : M) :
    IsPreconnected (range (L i) \ {x}) := by
  by_cases hx : x ∈ range (L i)
  · obtain ⟨t₀, rfl⟩ := hx
    have heq : range (L i) \ {L i t₀} = L i '' Ioo t₀ (t₀ + 2 * Real.pi) := by
      refine Subset.antisymm ?_ ?_
      · rw [← Function.Periodic.image_Ioc (L.periodic i) Real.two_pi_pos t₀]
        rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
        exact ⟨t, ⟨ht.1, ht.2.lt_of_ne fun h => hne (by simp [h, L.periodic i t₀])⟩, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨mem_range_self t, fun h => ?_⟩
        obtain ⟨-, k, hk⟩ := L.injective h
        have h1 : (0 : ℝ) < k * (2 * Real.pi) := by linarith [ht.1]
        have h2 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
        have h3 : (0 : ℝ) < k := (mul_pos_iff_of_pos_right Real.two_pi_pos).1 h1
        have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
        norm_cast at h3 h4
        omega
    rw [heq]
    exact isPreconnected_Ioo.image _ (L.contMDiff i).continuous.continuousOn
  · rw [sdiff_singleton_eq_self hx]
    exact (L.isConnected_range i).isPreconnected

end Knot.Link
