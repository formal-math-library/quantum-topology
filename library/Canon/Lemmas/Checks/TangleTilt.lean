/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.MapImage
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.TransversalEnds
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Lifting the tangent ends of a family of tangles

An arc of a tangle may be tangent to the face of the box at which it ends.  A smooth function on
space that grows linearly along the arc from its end point on lifts the arc off the face.  Along
the tangle this function agrees with a continuous one that vanishes outside the open box and
decreases slowly along vertical lines, so that adding it to the height is a homeomorphism of the
box.  For a smooth family of tangles with fixed end points one smooth function does for all nearby
times, and the continuous functions depend continuously on the time.

## Main results

* `Checks.TangleBoxIsotopy.exists_familyLift`: from functions along the tangles to functions on
  the box.
* `Checks.TangleBoxIsotopy.exists_endLift`: the functions that lift one end.
-/

open Set Filter Topology TangleB
open scoped ContDiff

namespace Checks.TangleBoxIsotopy

variable {a c : ℕ}

/-- The members of a smooth family of tangles at nearby times are uniformly close. -/
theorem eventually_dist_lt {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (s₀ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ s in 𝓝 s₀, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((F s).arc i t) ((F s₀).arc i t) < ρ) ∧
      ∀ j t, dist ((F s).circle j t) ((F s₀).circle j t) < ρ := by
  have key : ∀ {γ : ℝ → ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2) →
      ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s t) (γ s₀ t) < ρ := by
    intro γ hγ
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun p : ℝ × ℝ => dist (γ p.1 p.2) (γ s₀ p.2) :=
      hγ.continuous.dist (hγ.continuous.comp (continuous_const.prodMk continuous_snd))
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hρ))
  filter_upwards [eventually_all.2 fun i => key (γ := fun s t => (F s).arc i t) (hF.contDiff_arc i),
    eventually_all.2 fun j => key (γ := fun s t => (F s).circle j t) (hF.contDiff_circle j)]
    with s h1 h2
  refine ⟨h1, fun j t => ?_⟩
  have h := h2 j (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have e : ∀ T : TangleB a c, T.circle j (Int.fract t) = T.circle j t := fun T => by
    conv_rhs => rw [← Int.fract_add_floor t]
    exact (T.circle_add_int j _ _).symm
  rwa [e, e] at h

/-- The distance of a point from the members of a smooth family of tangles is continuous. -/
theorem continuous_infDist_carrier {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) :
    Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => Metric.infDist q.2 (F q.1).carrier := by
  have hne : ∀ s s', (F s).carrier.Nonempty → (F s').carrier.Nonempty := by
    rintro s s' ⟨p, hp | hp⟩
    · obtain ⟨i, t, ht, -⟩ := mem_iUnion.1 hp
      exact ⟨_, (F s').arc_mem_carrier i ht⟩
    · obtain ⟨j, t, -⟩ := mem_iUnion.1 hp
      exact ⟨_, (F s').circle_mem_carrier j t⟩
  rcases (F 0).carrier.eq_empty_or_nonempty with h0 | h0
  · have e : ∀ s, (F s).carrier = ∅ := fun s =>
      not_nonempty_iff_eq_empty.1 fun h => (hne s 0 h).ne_empty h0
    simp only [e, Metric.infDist_empty]
    exact continuous_const
  refine continuous_iff_continuousAt.2 fun ⟨s₀, p₀⟩ => Metric.continuousAt_iff'.2 fun ε hε => ?_
  filter_upwards [(eventually_dist_lt hF s₀ (half_pos hε)).prod_inl_nhds p₀,
    (show ∀ᶠ p in 𝓝 p₀, dist p p₀ < ε / 2 from
      Metric.ball_mem_nhds p₀ (half_pos hε)).prod_inr_nhds s₀] with q h1 h2
  have key : ∀ s s' p p', dist p p' < ε / 2 →
      (∀ x ∈ (F s').carrier, ∃ y ∈ (F s).carrier, dist y x < ε / 2) →
      Metric.infDist p (F s).carrier < Metric.infDist p' (F s').carrier + ε := by
    intro s s' p p' hp hx
    by_contra hcon
    obtain ⟨x, hxC, hx1⟩ := (Metric.infDist_lt_iff (hne 0 s' h0)).1
      (show Metric.infDist p' (F s').carrier < Metric.infDist p (F s).carrier - dist p p' - ε / 2 by
        linarith)
    obtain ⟨y, hyC, hy⟩ := hx x hxC
    have h3 := Metric.infDist_le_dist_of_mem (x := p) hyC
    have h4 := dist_triangle4 p p' x y
    rw [dist_comm x y] at h4
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · have := key q.1 s₀ q.2 p₀ h2 (by
      rintro x (hx | hx)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, (F q.1).arc_mem_carrier i ht, h1.1 i t ht⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, (F q.1).circle_mem_carrier j t, h1.2 j t⟩)
    linarith
  · have := key s₀ q.1 p₀ q.2 (by rwa [dist_comm]) (by
      rintro x (hx | hx)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, (F s₀).arc_mem_carrier i ht, by rw [dist_comm]; exact h1.1 i t ht⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, (F s₀).circle_mem_carrier j t, by rw [dist_comm]; exact h1.2 j t⟩)
    linarith

/-- The share `ζ / max ζ d` of a height `ζ` grows with the height. -/
theorem div_max_mono {ζ ζ' d : ℝ} (h0 : 0 ≤ ζ) (h : ζ ≤ ζ') : ζ / max ζ d ≤ ζ' / max ζ' d := by
  rcases h0.eq_or_lt with rfl | h1
  · rw [zero_div]
    exact div_nonneg h (h.trans (le_max_left _ _))
  · rw [div_le_div_iff₀ (h1.trans_le (le_max_left _ _))
      ((h1.trans_le h).trans_le (le_max_left _ _))]
    rcases le_total ζ' d with hd | hd
    · rw [max_eq_right hd, max_eq_right (h.trans hd)]
      exact mul_le_mul_of_nonneg_right h (h0.trans (h.trans hd))
    · rw [max_eq_left hd, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h0.trans h)

/-- **Lifting one end of a family of tangles off its face.**  Let `E` be an end point of all members
of a smooth family of tangles, and let `K` be a function with Lipschitz constant `C` that vanishes
away from `E` and on the vertical line through `E` and that is nonnegative on the tangles.  Up to
the sign of the face, `K` is on each of the tangles the restriction of a function that vanishes
outside the open box and decreases slowly along vertical lines, and these functions depend
continuously on the time. -/
theorem exists_familyLift {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {w h : ℝ}
    {E : ℝ × ℝ × ℝ} (hEc : ∀ u, E ∈ (G u).carrier) {σ : ℝ}
    (hσ : σ = 1 ∧ E.2.2 = 0 ∨ σ = -1 ∧ E.2.2 = h) {K : ℝ × ℝ × ℝ → ℝ} {C : ℝ}
    (hK : Continuous K) (hKC : ∀ p q, |K p - K q| ≤ C * dist p q)
    (hbox : ∀ p, K p ≠ 0 →
      0 < p.1 ∧ p.1 < w ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ |p.2.2 - E.2.2| < h)
    (hin : ∀ u, ∀ p ∈ (G u).carrier, K p ≠ 0 → p ∈ openBox w h ∧ 0 ≤ K p)
    (hface : ∀ u, ∀ p ∈ (G u).carrier, p.2.2 = E.2.2 → ∀ z, K (p.1, p.2.1, z) = 0) :
    ∃ b : ℝ → ℝ × ℝ × ℝ → ℝ, Continuous (fun q : ℝ × (ℝ × ℝ × ℝ) => b q.1 q.2) ∧
      (∀ u (p : ℝ × ℝ × ℝ) (z : ℝ), p.2.2 ≤ z →
        b u p - b u (p.1, p.2.1, z) ≤ C * (z - p.2.2)) ∧
      (∀ u, ∀ p ∉ openBox w h, b u p = 0) ∧ ∀ u, ∀ p ∈ (G u).carrier, b u p = σ * K p := by
  have hs1 : |σ| = 1 := by
    rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  -- the share of the lift that a point of the box takes part in
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ × ℝ × ℝ → ℝ, ∀ p, ζ p = max (σ * (p.2.2 - E.2.2)) 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ × ℝ × ℝ → ℝ,
      ∀ u p, d u p = Metric.infDist ((p.1, p.2.1, E.2.2) : ℝ × ℝ × ℝ) (G u).carrier :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ, ∀ u p, Θ u p = ζ p / max (ζ p) (d u p) :=
    ⟨_, fun _ _ => rfl⟩
  have hζ0 : ∀ p, 0 ≤ ζ p := fun p => by rw [hζ]; exact le_max_right _ _
  have hζc : Continuous ζ := by rw [funext hζ]; fun_prop
  have hdc : Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => d q.1 q.2 := by
    simp only [hd]
    exact (continuous_infDist_carrier hG).comp
      (f := fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1, ((q.2.1, q.2.2.1, E.2.2) : ℝ × ℝ × ℝ))) (by fun_prop)
  have hΘ0 : ∀ u p, 0 ≤ Θ u p := fun u p => by
    rw [hΘ]
    exact div_nonneg (hζ0 p) ((hζ0 p).trans (le_max_left _ _))
  have hΘ1 : ∀ u p, Θ u p ≤ 1 := fun u p => by
    rw [hΘ]
    exact div_le_one_of_le₀ (le_max_left _ _) ((hζ0 p).trans (le_max_left _ _))
  -- the open box is the side of the face on which `ζ` is positive
  have hpos : ∀ p ∈ openBox w h, 0 < σ * (p.2.2 - E.2.2) := by
    intro p hp
    rcases hσ with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩ <;> rw [hβ]
    · linarith [hp.2.2.2.2.1]
    · linarith [hp.2.2.2.2.2]
  have hoff : ∀ u, ∀ p ∉ openBox w h, max (K p) 0 * Θ u p = 0 := by
    intro u p hp
    by_cases hKp : K p = 0
    · rw [hKp, max_self, zero_mul]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hbox p hKp
      rw [abs_lt] at h5
      have h6 : ζ p = 0 := by
        rw [hζ]
        refine max_eq_right (not_lt.1 fun h7 => hp ⟨h1, h2, h3, h4, ?_, ?_⟩) <;>
          rcases hσ with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩ <;> rw [hβ] at h5 h7 <;> linarith [h5.1, h5.2]
      rw [hΘ, h6, zero_div, mul_zero]
  have hon : ∀ u, ∀ p ∈ (G u).carrier, max (K p) 0 * Θ u p = K p := by
    intro u p hp
    by_cases hKp : K p = 0
    · rw [hKp, max_self, zero_mul]
    · obtain ⟨hpo, h3⟩ := hin u p hp hKp
      have h1 : ζ p = σ * (p.2.2 - E.2.2) := by
        rw [hζ]
        exact max_eq_left (hpos p hpo).le
      have h2 : d u p ≤ ζ p := by
        rw [hd]
        refine (Metric.infDist_le_dist_of_mem hp).trans ?_
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, h1]
        refine max_le (hpos p hpo).le (max_le (hpos p hpo).le ?_)
        rw [Real.dist_eq, abs_sub_comm, ← abs_of_pos (hpos p hpo), abs_mul, hs1, one_mul]
      rw [hΘ, max_eq_left h2, max_eq_left h3, div_self, mul_one]
      rw [h1]
      exact (hpos p hpo).ne'
  have hcont : Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => max (K q.2) 0 * Θ q.1 q.2 := by
    have hm : Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => max (K q.2) 0 :=
      (hK.comp continuous_snd).max continuous_const
    refine continuous_iff_continuousAt.2 fun q => ?_
    rcases (le_max_right (K q.2) 0).eq_or_lt with h0 | h0
    · have h1 : Tendsto (fun q : ℝ × (ℝ × ℝ × ℝ) => max (K q.2) 0) (𝓝 q) (𝓝 0) := by
        have := hm.tendsto q
        rwa [← h0] at this
      have h2 : Tendsto (fun q : ℝ × (ℝ × ℝ × ℝ) => max (K q.2) 0 * Θ q.1 q.2) (𝓝 q) (𝓝 0) :=
        squeeze_zero (fun q => mul_nonneg (le_max_right _ _) (hΘ0 _ _))
          (fun q => mul_le_of_le_one_right (le_max_right _ _) (hΘ1 _ _)) h1
      rw [ContinuousAt, ← h0, zero_mul]
      exact h2
    · have hKq : K q.2 ≠ 0 := fun h1 => by
        rw [h1, max_self] at h0
        exact lt_irrefl _ h0
      refine hm.continuousAt.mul ?_
      simp only [hΘ]
      refine (hζc.comp continuous_snd).continuousAt.div
        ((hζc.comp continuous_snd).max hdc).continuousAt fun hz => hKq ?_
      have hd0 : d q.1 q.2 = 0 := le_antisymm (hz ▸ le_max_right _ _) (by
        rw [hd]
        exact Metric.infDist_nonneg)
      rw [hd] at hd0
      exact hface q.1 _ (((G q.1).isCompact_carrier.isClosed.mem_iff_infDist_zero
        ⟨E, hEc q.1⟩).2 hd0) rfl q.2.2.2
  refine ⟨fun u p => σ * (max (K p) 0 * Θ u p), continuous_const.mul hcont, fun u p z hz => ?_,
    fun u p hp => ?_, fun u p hp => ?_⟩
  · beta_reduce
    obtain ⟨q, hq⟩ : ∃ q : ℝ × ℝ × ℝ, q = (p.1, p.2.1, z) := ⟨_, rfl⟩
    have hdq : d u p = d u q := by rw [hd, hd, hq]
    have hpq : |max (K p) 0 - max (K q) 0| ≤ C * (z - p.2.2) := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ((hKC p q).trans_eq ?_)
      rw [hq, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 hz), max_eq_right, max_eq_right] <;>
        simp [hz]
    rw [← hq]
    rcases hσ with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩
    · have h1 : Θ u p ≤ Θ u q := by
        rw [hΘ, hΘ, ← hdq]
        refine div_max_mono (hζ0 p) ?_
        rw [hζ, hζ, hq]
        exact max_le_max (by linarith) le_rfl
      have h2 : max (K p) 0 * Θ u p ≤ max (K p) 0 * Θ u q :=
        mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      have h3 : (max (K p) 0 - max (K q) 0) * Θ u q ≤ |max (K p) 0 - max (K q) 0| * 1 :=
        mul_le_mul (le_abs_self _) (hΘ1 u q) (hΘ0 u q) (abs_nonneg _)
      linarith
    · have h1 : Θ u q ≤ Θ u p := by
        rw [hΘ, hΘ, ← hdq]
        refine div_max_mono (hζ0 q) ?_
        rw [hζ, hζ, hq]
        exact max_le_max (by linarith) le_rfl
      have h2 : max (K q) 0 * Θ u q ≤ max (K q) 0 * Θ u p :=
        mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      have h3 : (max (K q) 0 - max (K p) 0) * Θ u p ≤ |max (K q) 0 - max (K p) 0| * 1 :=
        mul_le_mul (le_abs_self _) (hΘ1 u p) (hΘ0 u p) (abs_nonneg _)
      rw [abs_sub_comm] at h3
      linarith
  · beta_reduce
    rw [hoff u p hp, mul_zero]
  · beta_reduce
    rw [hon u p hp]

/-- Near an end point at which the linear functional `ℓ` grows along the arc into the box, the
other points of the members of a smooth family with fixed end points lie in the open box and `ℓ` is
not smaller there, uniformly for all nearby times. -/
theorem exists_forall_mem_carrier_imp_le {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) (s₀ : ℝ) (i : Fin a) {τ : ℝ} (hτ : τ = 0 ∨ τ = 1)
    (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (h0 : ℓ (deriv ((F s₀).arc i) τ) ≠ 0)
    (hℓ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ (deriv ((F s₀).arc i) τ) * (t - τ)) :
    ∃ r > 0, ∀ᶠ s in 𝓝 s₀, ∀ p ∈ (F s).carrier, dist p ((F s₀).arc i τ) < r →
      p = (F s₀).arc i τ ∨
        p ∈ openBox (F s).width (F s).height ∧ ℓ ((F s₀).arc i τ) ≤ ℓ p := by
  have hτI : τ ∈ Icc (0 : ℝ) 1 := by
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hfix : ∀ s, (F s).arc i τ = (F s₀).arc i τ := fun s => by
    rcases hτ with rfl | rfl
    · exact hE.arc_zero s s₀ i
    · exact hE.arc_one s s₀ i
  obtain ⟨w, hw⟩ : ∃ w, w = ℓ (deriv ((F s₀).arc i) τ) := ⟨_, rfl⟩
  rw [← hw] at h0 hℓ
  -- the velocities of the members, as a function of the time and the parameter
  have hder : ∀ s t, HasDerivAt (fun t => ℓ ((F s).arc i t)) (ℓ (deriv ((F s).arc i) t)) t :=
    fun s t => ℓ.hasFDerivAt.comp_hasDerivAt t
      (((F s).arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hcd : Continuous fun q : ℝ × ℝ => ℓ (deriv ((F q.1).arc i) q.2) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (F q.1).arc i q.2 := hF.contDiff_arc i
    have h2 : Continuous fun q : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => (F q.1).arc i q.2) q (0, 1) :=
      (h1.continuous_fderiv (by simp)).clm_apply continuous_const
    refine ℓ.continuous.comp (h2.congr fun q => ?_)
    have h3 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((h1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2 h3).deriv.symm
  obtain ⟨ε, hε, hε1, hsign⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ s t, |s - s₀| < ε → |t - τ| < ε →
      0 < w * ℓ (deriv ((F s).arc i) t) := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, τ), 0 < w * ℓ (deriv ((F q.1).arc i) q.2) := by
      refine (continuous_const.mul hcd).continuousAt.eventually (lt_mem_nhds ?_)
      change 0 < w * ℓ (deriv ((F s₀).arc i) τ)
      rw [← hw]
      exact mul_self_pos.2 h0
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun s t hs ht => h2 (y := (s, t)) ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
      (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
  have hgrow : ∀ s t, |s - s₀| < ε → |t - τ| < ε → t ∈ Icc (0 : ℝ) 1 →
      ℓ ((F s₀).arc i τ) ≤ ℓ ((F s).arc i t) := by
    intro s t hs ht htI
    rw [← hfix s]
    have hmono : StrictMonoOn (fun t => w * ℓ ((F s).arc i t)) (Ioo (τ - ε) (τ + ε)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun x _ => ((hder s x).const_mul w).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ioo] at hx
      rw [((hder s x).const_mul w).deriv]
      exact hsign s x hs (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h1 : τ ∈ Ioo (τ - ε) (τ + ε) := ⟨by linarith, by linarith⟩
    have h2 : t ∈ Ioo (τ - ε) (τ + ε) := by
      rw [abs_lt] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases h0.lt_or_gt with h | h
    · have h3 : t ≤ τ := by
        by_contra hcon
        exact absurd (hℓ t htI) (not_le.2 (mul_neg_of_neg_of_pos h (sub_pos.2 (not_le.1 hcon))))
      exact (mul_le_mul_left_of_neg h).1 ((hmono.le_iff_le h2 h1).2 h3)
    · have h3 : τ ≤ t := by
        by_contra hcon
        exact absurd (hℓ t htI) (not_le.2 (mul_neg_of_pos_of_neg h (sub_neg.2 (not_le.1 hcon))))
      exact (mul_le_mul_iff_right₀ h).1 ((hmono.le_iff_le h1 h2).2 h3)
  -- the rest of the tangle stays away from the end point
  obtain ⟨U, hU, hUarc, hUcirc⟩ := (F s₀).arc_separated i hτI hε
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [eventually_dist_lt hF s₀ (half_pos hr), Metric.ball_mem_nhds s₀ hε]
    with s hs hsε p hp hpE
  rw [Metric.mem_ball, Real.dist_eq] at hsε
  have hmem : ∀ {x y : ℝ × ℝ × ℝ}, dist x y < r / 2 → dist x ((F s₀).arc i τ) < r / 2 → y ∈ U :=
    fun {x y} h1 h2 => hrU (by
      rw [Metric.mem_ball]
      have := dist_triangle_left y ((F s₀).arc i τ) x
      linarith)
  rcases hp with hp | hp
  · obtain ⟨i', t, ht, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨rfl, hlt⟩ := hUarc i' t ht (hmem (hs.1 i' t ht) hpE)
    rcases eq_or_ne t τ with rfl | hne
    · exact Or.inl (hfix s)
    · refine Or.inr ⟨(F s).arc_mem_openBox i' t ?_, hgrow s t hsε hlt ht⟩
      rw [abs_lt] at hlt
      rcases hτ with rfl | rfl
      · exact ⟨lt_of_le_of_ne ht.1 hne.symm, by linarith [hlt.2]⟩
      · exact ⟨by linarith [hlt.1], lt_of_le_of_ne ht.2 hne⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact absurd (hmem (hs.2 j t) hpE) (hUcirc j t)

/-- **Lifting one end of a family of tangles.**  Let an arc of the tangle `F s₀` end at a face of
the box.  There is a smooth function `k` on space whose derivative along the arc does not vanish at
this end if the arc is tangent to the face there.  Otherwise `k` is zero, and it always vanishes
near the other end points.  At nearby times `k` agrees on the tangles of the family with functions
`b u` that vanish outside the open box, decrease slowly along vertical lines and depend continuously
on the time. -/
theorem exists_endLift {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (hE : HasFixedEnds F) (s₀ : ℝ)
    (i : Fin a) {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) :
    ∃ (k : ℝ × ℝ × ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ k ∧ 0 ≤ C ∧ (∀ p q, |k p - k q| ≤ C * dist p q) ∧
      ((deriv ((F s₀).arc i) τ).2.2 ≠ 0 → k = 0) ∧
      ((deriv ((F s₀).arc i) τ).2.2 = 0 → deriv (fun t => k ((F s₀).arc i t)) τ ≠ 0) ∧
      (∀ q ∈ (F s₀).carrier, q ∉ openBox (F s₀).width (F s₀).height → q ≠ (F s₀).arc i τ →
        k =ᶠ[𝓝 q] 0) ∧
      ∃ η > 0, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (∀ u, |θ u - s₀| < η) →
        ∃ b : ℝ → ℝ × ℝ × ℝ → ℝ, Continuous (fun q : ℝ × (ℝ × ℝ × ℝ) => b q.1 q.2) ∧
          (∀ u (p : ℝ × ℝ × ℝ) (z : ℝ), p.2.2 ≤ z →
            b u p - b u (p.1, p.2.1, z) ≤ C * (z - p.2.2)) ∧
          (∀ u, ∀ p ∉ openBox (F s₀).width (F s₀).height, b u p = 0) ∧
          ∀ u, ∀ p ∈ (F (θ u)).carrier, b u p = k p := by
  by_cases hV : (deriv ((F s₀).arc i) τ).2.2 = 0
  swap
  · exact ⟨0, 0, contDiff_const, le_rfl, by simp, fun _ => rfl, fun h => absurd h hV,
      fun _ _ _ _ => EventuallyEq.rfl, 1, one_pos, fun _ _ _ =>
      ⟨fun _ _ => 0, continuous_const, by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  have hτI : τ ∈ Icc (0 : ℝ) 1 := by
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hfix : ∀ s, (F s).arc i τ = (F s₀).arc i τ := fun s => by
    rcases hτ with rfl | rfl
    · exact hE.arc_zero s s₀ i
    · exact hE.arc_one s s₀ i
  obtain ⟨V, hVdef⟩ : ∃ V, V = deriv ((F s₀).arc i) τ := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, E = (F s₀).arc i τ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (F s₀).width := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (F s₀).height := ⟨_, rfl⟩
  have hVne := sq_add_sq_pos_of_ne_zero ((F s₀).arc_deriv_ne_zero i τ hτI) hV
  -- the linear functional that grows along the arc into the box
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, η ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ η * (t - τ) := by
    rcases hτ with rfl | rfl
    · exact ⟨1, one_ne_zero, fun t ht => by linarith [ht.1]⟩
    · exact ⟨-1, by norm_num, fun t ht => by linarith [ht.2]⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ p, ℓ p = η * (V.1 * p.1 + V.2.1 * p.2.1) :=
    ⟨η • (V.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + V.2.1 •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))),
      fun p => by simp [mul_add]⟩
  have hℓV : ℓ (deriv ((F s₀).arc i) τ) = η * (V.1 ^ 2 + V.2.1 ^ 2) := by
    rw [hℓ, ← hVdef]
    ring
  rw [← hVdef] at hVne
  have hℓ0 : ℓ (deriv ((F s₀).arc i) τ) ≠ 0 := by
    rw [hℓV]
    exact mul_ne_zero hη0 hVne.ne'
  obtain ⟨r, hr, hnear⟩ := exists_forall_mem_carrier_imp_le hF hE s₀ i hτ ℓ hℓ0 fun t ht => by
    rw [hℓV, mul_right_comm]
    exact mul_nonneg (hη t ht) hVne.le
  have hnear₀ := hnear.self_of_nhds
  obtain ⟨T, hT, hnearT⟩ := Metric.eventually_nhds_iff.1 hnear
  rw [← hEdef, ← hw, ← hh] at hnear₀
  simp only [← hEdef, hF.width_eq _ s₀, hF.height_eq _ s₀, ← hw, ← hh] at hnearT
  -- the end point
  have hEl : E ∈ endLines w h := by
    rw [hEdef, hw, hh]
    rcases hτ with rfl | rfl
    · exact (F s₀).arc_zero_mem i
    · exact (F s₀).arc_one_mem i
  have hEc : ∀ s, E ∈ (F s).carrier := fun s => by
    rw [hEdef, ← hfix s]
    exact (F s).arc_mem_carrier i hτI
  obtain ⟨hE1, hE2, hE3, hE4⟩ := hEl
  have hh0 : 0 < h := hh ▸ (F s₀).height_pos
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 ∧ E.2.2 = 0 ∨ σ = -1 ∧ E.2.2 = h := by
    rcases hE4 with h | h
    · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, h⟩⟩
  have hs1 : |σ| = 1 := by
    rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  obtain ⟨δ, hδ, hδr, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ > 0, δ < r ∧ δ ≤ E.1 ∧ δ ≤ w - E.1 ∧ δ ≤ 1 ∧
      δ ≤ h := by
    refine ⟨min (r / 2) (min E.1 (min (w - E.1) (min 1 h))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (half_pos hr) (lt_min hE1 (lt_min (sub_pos.2 hE2) (lt_min one_pos hh0)))
    · exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  -- the smooth function, without its sign
  let φ : ContDiffBump E := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ × ℝ → ℝ, ∀ p, K p = φ p * (ℓ p - ℓ E) := ⟨_, fun _ => rfl⟩
  have hKs : ContDiff ℝ ∞ K := by
    rw [funext hK]
    exact φ.contDiff.mul (ℓ.contDiff.sub contDiff_const)
  obtain ⟨C, hKC⟩ : ∃ C : NNReal, LipschitzWith C K := by
    refine ContDiff.lipschitzWith_of_hasCompactSupport ?_ hKs (by simp)
    rw [funext hK]
    exact φ.hasCompactSupport.mul_right
  have hKd : ∀ p q, |K p - K q| ≤ C * dist p q := fun p q => by
    rw [← Real.dist_eq]
    exact hKC.dist_le_mul p q
  have hK0 : ∀ p, K p ≠ 0 → dist p E < δ := fun p hp => not_le.1 fun h => hp (by
    rw [hK, φ.zero_of_le_dist h, zero_mul])
  have hKE : ∀ z, K (E.1, E.2.1, z) = 0 := fun z => by
    rw [hK, hℓ, hℓ E, sub_self, mul_zero]
  refine ⟨fun p => σ * K p, C, contDiff_const.mul hKs, C.2, fun p q => ?_, fun h => absurd hV h,
    fun _ => ?_, fun q hq hqo hqE => ?_, T, hT, fun θ hθ hθT => ?_⟩
  · rw [← mul_sub, abs_mul, hs1, one_mul]
    exact hKd p q
  · have h1 : (fun t => σ * K ((F s₀).arc i t)) =ᶠ[𝓝 τ]
        fun t => σ * (ℓ ((F s₀).arc i t) - ℓ E) := by
      have h2 : ∀ᶠ t in 𝓝 τ, (F s₀).arc i t ∈ Metric.ball E (δ / 2) :=
        ((F s₀).arc_contDiff i).continuous.continuousAt.eventually
          (hEdef ▸ Metric.ball_mem_nhds E (half_pos hδ))
      filter_upwards [h2] with t ht
      rw [hK, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), one_mul]
    have hd1 : HasDerivAt ((F s₀).arc i) (deriv ((F s₀).arc i) τ) τ :=
      (((F s₀).arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun t => σ * (ℓ ((F s₀).arc i t) - ℓ E))
        (σ * ℓ (deriv ((F s₀).arc i) τ)) τ :=
      ((ℓ.hasFDerivAt.comp_hasDerivAt τ hd1).sub_const _).const_mul σ
    rw [h1.deriv_eq, hd2.deriv]
    refine mul_ne_zero (fun h => ?_) hℓ0
    rw [h, abs_zero] at hs1
    exact zero_ne_one hs1
  · have h1 : δ < dist q E := by
      refine hδr.trans_le (not_lt.1 fun h => ?_)
      rcases hnear₀ q hq h with h2 | h2
      · exact hqE (h2.trans hEdef)
      · exact hqo (hw ▸ hh ▸ h2.1)
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds h1)] with p hp
    rw [not_ne_iff.1 fun h => absurd (hK0 p h) (not_lt.2 (le_of_lt hp)), mul_zero]
    rfl
  · have hn : ∀ u, ∀ p ∈ (F (θ u)).carrier, dist p E < δ → p = E ∨ p ∈ openBox w h ∧ ℓ E ≤ ℓ p :=
      fun u p hp hd => hnearT (y := θ u) (by rw [Real.dist_eq]; exact hθT u) p hp (hd.trans hδr)
    have hbox : ∀ p, K p ≠ 0 →
        0 < p.1 ∧ p.1 < w ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ |p.2.2 - E.2.2| < h := by
      intro p hp
      have hd := hK0 p hp
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
        Real.dist_eq, abs_lt, abs_lt, hE3] at hd
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hd
      exact ⟨by linarith, by linarith, by linarith, by linarith, h5.trans_le hδ4⟩
    have hin : ∀ u, ∀ p ∈ (F (θ u)).carrier, K p ≠ 0 → p ∈ openBox w h ∧ 0 ≤ K p := by
      intro u p hp hKp
      rcases hn u p hp (hK0 p hKp) with rfl | ⟨hpo, hle⟩
      · exact absurd (hKE p.2.2) hKp
      · refine ⟨hpo, ?_⟩
        rw [hK]
        exact mul_nonneg φ.nonneg (sub_nonneg.2 hle)
    have hface : ∀ u, ∀ p ∈ (F (θ u)).carrier, p.2.2 = E.2.2 → ∀ z, K (p.1, p.2.1, z) = 0 := by
      intro u p hp hz z
      by_contra hne
      have hd := hK0 _ hne
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hd
      have hdp : dist p E < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, hz, dist_self]
        exact ⟨hd.1, hd.2.1, hδ⟩
      rcases hn u p hp hdp with rfl | ⟨hpo, -⟩
      · exact hne (hKE z)
      · have h1 := hpo.2.2.2.2.1
        have h2 := hpo.2.2.2.2.2
        rw [hz] at h1 h2
        rcases hE4 with h3 | h3 <;> rw [h3] at h1 h2 <;> linarith
    obtain ⟨b, hb, hbC, hb0, hbK⟩ := exists_familyLift (G := fun u => F (θ u)) (hF.comp hθ)
      (fun u => hEc (θ u)) hσ hKs.continuous hKd hbox hin hface
    exact ⟨b, hb, hbC, hw ▸ hh ▸ hb0, hbK⟩

end Checks.TangleBoxIsotopy
