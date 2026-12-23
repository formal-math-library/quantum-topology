/-
Annuli in `V × [0, 1]` can be made products near their ends.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Monotone.Union
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Annuli with product ends

Disjoint annuli in `V × [0, 1]` that run from height `0` to height `1` need not be products near
their ends: they may arrive there in any direction, even tangent to the end.  We bend them so that
they become products there.  The new annuli stand still at the end while the height rises, and only
then start to follow the old ones.

They stay embedded when the two motions overlap only close to the ends: there no point of the
annuli lies vertically above a point with a larger parameter, and no vector pointing towards the end
goes to an upward vertical vector.  Both facts hold at the end itself, since the maps and their
differentials are injective, and spread to a neighbourhood of the end by compactness.

## Main definition and result

* `Checks.AnnulusEnds.IsAnnuli`: disjoint annuli in `V × [0, 1]`, given by periodic maps.
* `Checks.AnnulusEnds.IsAnnuli.exists_bent`: the annuli after bending.
-/

open Set Filter
open scoped Topology ContDiff Pointwise

noncomputable section

namespace Checks.AnnulusEnds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The closed strip of the plane between the heights `0` and `1`. -/
abbrev strip : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1

/-- The strip is convex. -/
theorem convex_strip : Convex ℝ strip := convex_univ.prod (convex_Icc 0 1)

/-- Differentials within the strip are unique. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ strip :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc one_pos)

/-- A map of the strip of period `2π` has the same differential after any whole number of turns. -/
theorem fderivWithin_strip_add_int {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ × ℝ → W} (h : ∀ t u, g (t + 2 * Real.pi, u) = g (t, u)) (t u : ℝ) (k : ℤ) :
    fderivWithin ℝ g strip (t + k * (2 * Real.pi), u) = fderivWithin ℝ g strip (t, u) := by
  have h1 := fderivWithin_comp_add_right (𝕜 := ℝ) (f := g) (s := strip) (x := (t, u))
    (((k * (2 * Real.pi) : ℝ), (0 : ℝ)) : ℝ × ℝ)
  have h2 : (((k * (2 * Real.pi) : ℝ), (0 : ℝ)) : ℝ × ℝ) +ᵥ strip = strip := by
    ext z
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp [strip]
  have h3 : (fun x => g (x + ((k * (2 * Real.pi) : ℝ), (0 : ℝ)))) = g := by
    funext ⟨x, y⟩
    rw [Prod.mk_add_mk, add_zero]
    exact Function.Periodic.int_mul (f := fun t => g (t, y)) (c := 2 * Real.pi)
      (fun t => h t y) k x
  rw [h2, h3] at h1
  rw [h1]
  congr 1
  ext <;> simp

/-- Let `A` be an injective linear map of the plane that keeps the first axis on level zero and does
not turn the second one downwards.  The vectors that `A` makes of downward directions stay away
from the upward vertical ones. -/
theorem exists_lt_norm_sub {A : ℝ × ℝ →L[ℝ] V × ℝ} (hA : Function.Injective A)
    (h1 : (A (1, 0)).2 = 0) (h2 : 0 ≤ (A (0, 1)).2) :
    ∃ ε > 0, ∀ d : ℝ × ℝ, d.2 ≤ 0 → ∀ r : ℝ, 0 < r → ε * ‖d‖ < ‖((0, r) : V × ℝ) - A d‖ := by
  obtain ⟨K, hK, h⟩ := (A : ℝ × ℝ →ₗ[ℝ] V × ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hA)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨1 / (4 * K), by positivity, fun d hd r hr => ?_⟩
  have hle : ‖d‖ ≤ K * ‖A d‖ := by
    have := h.le_mul_dist d 0
    simpa using this
  have hsnd : (A d).2 = d.2 * (A (0, 1)).2 := by
    have h3 : A d = d.1 • A (1, 0) + d.2 • A (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [h3, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h1, smul_zero, zero_add, smul_eq_mul]
  have h3 : (A d).2 ≤ 0 := by
    rw [hsnd]
    exact mul_nonpos_of_nonpos_of_nonneg hd h2
  have h4 : r ≤ ‖((0, r) : V × ℝ) - A d‖ := by
    refine le_trans ?_ (norm_snd_le _)
    rw [Prod.snd_sub, Real.norm_eq_abs]
    exact (by linarith : r ≤ r - (A d).2).trans (le_abs_self _)
  have h5 : ‖A d‖ ≤ 2 * ‖((0, r) : V × ℝ) - A d‖ := by
    have h6 : ‖A d‖ ≤ ‖((0, r) : V × ℝ)‖ + ‖((0, r) : V × ℝ) - A d‖ := by
      have := norm_sub_le ((0, r) : V × ℝ) (((0, r) : V × ℝ) - A d)
      rwa [sub_sub_cancel] at this
    have h7 : ‖((0, r) : V × ℝ)‖ = r := by
      simp [Prod.norm_def, abs_of_pos hr, hr.le]
    linarith
  have h8 : 0 < ‖((0, r) : V × ℝ) - A d‖ := hr.trans_le h4
  have h9 : ‖d‖ ≤ K * (2 * ‖((0, r) : V × ℝ) - A d‖) := hle.trans (by gcongr)
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  nlinarith

variable {g : ℝ × ℝ → V × ℝ} {t : ℝ}

/-- At the lower end of an immersed strip, downward directions do not go to upward vertical
vectors, also near the end. -/
theorem eventually_fderivWithin_ne (hg : ContDiffOn ℝ 1 g strip)
    (hinj : Function.Injective (fderivWithin ℝ g strip (t, 0)))
    (h1 : (fderivWithin ℝ g strip (t, 0) (1, 0)).2 = 0)
    (h2 : 0 ≤ (fderivWithin ℝ g strip (t, 0) (0, 1)).2) :
    ∀ᶠ z in 𝓝 (t, (0 : ℝ)), z ∈ strip → ∀ d : ℝ × ℝ, d.2 ≤ 0 → ∀ r : ℝ, 0 < r →
      fderivWithin ℝ g strip z d ≠ (0, r) := by
  obtain ⟨ε, hε, h⟩ := exists_lt_norm_sub hinj h1 h2
  have hc : ContinuousWithinAt (fderivWithin ℝ g strip) strip (t, 0) :=
    hg.continuousOn_fderivWithin uniqueDiffOn_strip le_rfl _ ⟨mem_univ _, by simp⟩
  have := (Metric.continuousWithinAt_iff'.1 hc ε hε)
  filter_upwards [eventually_nhdsWithin_iff.1 this] with z hz hzs d hd r hr he
  have h3 := h d hd r hr
  rw [← he, ← sub_apply] at h3
  have h4 := (h3.trans_le (ContinuousLinearMap.le_opNorm _ _))
  have h5 : ‖fderivWithin ℝ g strip z - fderivWithin ℝ g strip (t, 0)‖ < ε := by
    simpa [dist_eq_norm] using hz hzs
  exact absurd h4 (not_lt.2 (by gcongr))

/-- Near the lower end of an immersed strip, no point lies vertically above a point of the strip
with a larger parameter. -/
theorem eventually_ne_add (hg : ContDiffOn ℝ 1 g strip)
    (hinj : Function.Injective (fderivWithin ℝ g strip (t, 0)))
    (h1 : (fderivWithin ℝ g strip (t, 0) (1, 0)).2 = 0)
    (h2 : 0 ≤ (fderivWithin ℝ g strip (t, 0) (0, 1)).2) :
    ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((t, (0 : ℝ)), (t, (0 : ℝ))), p.1 ∈ strip → p.2 ∈ strip →
      p.1.2 ≤ p.2.2 → ∀ r : ℝ, 0 < r → g p.1 ≠ g p.2 + (0, r) := by
  obtain ⟨ε, hε, h⟩ := exists_lt_norm_sub hinj h1 h2
  have hc : ContinuousWithinAt (fderivWithin ℝ g strip) strip (t, 0) :=
    hg.continuousOn_fderivWithin uniqueDiffOn_strip le_rfl _ ⟨mem_univ _, by simp⟩
  have h3 := eventually_nhdsWithin_iff.1 (Metric.continuousWithinAt_iff'.1 hc ε hε)
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have h5 : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((t, (0 : ℝ)), (t, (0 : ℝ))),
      p.1 ∈ Metric.ball (t, (0 : ℝ)) ρ ∧ p.2 ∈ Metric.ball (t, (0 : ℝ)) ρ :=
    ((continuous_fst.tendsto _).eventually (Metric.ball_mem_nhds _ hρ)).and
      ((continuous_snd.tendsto _).eventually (Metric.ball_mem_nhds _ hρ))
  filter_upwards [h5] with p hp h1s h2s hle r hr he
  have hconv : Convex ℝ (strip ∩ Metric.ball (t, (0 : ℝ)) ρ) :=
    convex_strip.inter (convex_ball _ _)
  have key := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g)
    (f' := fderivWithin ℝ g strip) (φ := fderivWithin ℝ g strip (t, 0)) (C := ε)
    (x := p.2) (y := p.1)
    (fun x hx => (hg.differentiableOn one_ne_zero x hx.1).hasFDerivWithinAt.mono inter_subset_left)
    (fun x hx => by
      have := h4 x hx.2 hx.1
      rw [dist_eq_norm] at this
      exact this.le)
    ⟨h2s, hp.2⟩ ⟨h1s, hp.1⟩
  have h6 := h (p.1 - p.2) (by simpa using hle) r hr
  have h7 : g p.1 - g p.2 = (0, r) := by rw [he, add_sub_cancel_left]
  rw [h7] at key
  exact absurd h6 (not_lt.2 key)

/-- The smooth function that is the identity up to `1 / 4` and constant from `q` on. -/
def bend (q u : ℝ) : ℝ := u + (q - u) * Real.smoothStep (1 / 4) q u

section Profiles

variable {q : ℝ}

/-- The bending function is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ (bend q) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul (Real.contDiff_smoothStep _ _))

/-- Up to `1 / 4` the bending function is the identity. -/
theorem bend_of_le (hq : 1 / 4 < q) {u : ℝ} (hu : u ≤ 1 / 4) : bend q u = u := by
  rw [bend, Real.smoothStep_of_le hq hu, mul_zero, add_zero]

/-- From `q` on the bending function is constant with value `q`. -/
theorem bend_of_ge (hq : 1 / 4 < q) {u : ℝ} (hu : q ≤ u) : bend q u = q := by
  rw [bend, Real.smoothStep_of_ge hq hu, mul_one, add_sub_cancel]

/-- Before `q` the bending function has positive slope. -/
theorem deriv_bend_pos (hq : 1 / 4 < q) {u : ℝ} (hu : u < q) : 0 < deriv (bend q) u := by
  have h1 : DifferentiableAt ℝ (Real.smoothStep (1 / 4) q) u :=
    (Real.contDiff_smoothStep (1 / 4) q).differentiable (by simp) u
  have h2 : HasDerivAt (bend q)
      (1 + ((0 - 1) * Real.smoothStep (1 / 4) q u + (q - u) * deriv (Real.smoothStep (1 / 4) q) u))
      u := (hasDerivAt_id u).add (((hasDerivAt_const u q).sub (hasDerivAt_id u)).mul h1.hasDerivAt)
  have h3 : Real.smoothStep (1 / 4) q u < 1 :=
    Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by linarith)).2 (by linarith))
  have h4 : 0 ≤ deriv (Real.smoothStep (1 / 4) q) u := (Real.monotone_smoothStep hq).deriv_nonneg
  rw [h2.deriv]
  nlinarith [mul_nonneg (sub_nonneg.2 hu.le) h4]

/-- The bending function increases strictly up to `q`. -/
theorem strictMonoOn_bend (hq : 1 / 4 < q) : StrictMonoOn (bend q) (Iic q) :=
  strictMonoOn_of_deriv_pos (convex_Iic q) contDiff_bend.continuous.continuousOn fun u hu =>
    deriv_bend_pos hq (by simpa using hu)

/-- The bending function is monotone. -/
theorem monotone_bend (hq : 1 / 4 < q) : Monotone (bend q) :=
  (strictMonoOn_bend hq).monotoneOn.Iic_union_Ici fun u hu v hv _ => by
    rw [bend_of_ge hq hu, bend_of_ge hq hv]

/-- After `q` the bending function has slope zero. -/
theorem deriv_bend_of_gt (hq : 1 / 4 < q) {u : ℝ} (hu : q < u) : deriv (bend q) u = 0 := by
  have h : bend q =ᶠ[𝓝 u] fun _ => q :=
    (eventually_gt_nhds hu).mono fun _ hv => bend_of_ge hq (le_of_lt hv)
  exact h.deriv_eq.trans (deriv_const _ _)

/-- The parameter `φ` and the added height `ψ` of bent annuli, whose old height is multiplied by
`c`.  The parameter stands still near the ends, and height is added only where it is within `ρ` of
an end. -/
structure IsProfile (ρ : ℝ) (φ ψ : ℝ → ℝ) (c : ℝ) : Prop where
  /-- The old height still counts. -/
  pos : 0 < c
  /-- The parameter is smooth. -/
  contDiff_param : ContDiff ℝ ∞ φ
  /-- The added height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ ψ
  /-- The parameter does not decrease. -/
  monotone_param : Monotone φ
  /-- The added height does not decrease. -/
  monotone_height : Monotone ψ
  /-- The parameter stays in the unit interval. -/
  mem_Icc : ∀ u, φ u ∈ Icc (0 : ℝ) 1
  /-- Near the lower end the parameter stands still. -/
  lower : ∀ u ≤ 1 / 4, φ u = 0 ∧ ψ u = u
  /-- Near the upper end the parameter stands still. -/
  upper : ∀ u, 3 / 4 ≤ u → φ u = 1 ∧ c + ψ u = u
  /-- At any time one of the two increases. -/
  lt_or_lt : ∀ u v, u < v → φ u < φ v ∨ ψ u < ψ v
  /-- Height is added only near the ends. -/
  le_or_le : ∀ u v, ψ u < ψ v → φ u ≤ ρ ∨ 1 - ρ ≤ φ v
  /-- At any time one of the two has positive slope. -/
  deriv_pos : ∀ u, 0 < deriv φ u ∨ 0 < deriv ψ u
  /-- Where the added height has positive slope the parameter is near an end. -/
  of_deriv_pos : ∀ u, 0 < deriv ψ u → φ u ≤ ρ ∨ 1 - ρ ≤ φ u

/-- There are such profiles for every positive `ρ`. -/
theorem exists_isProfile {ρ : ℝ} (hρ : 0 < ρ) : ∃ φ ψ c, IsProfile ρ φ ψ c := by
  set φ : ℝ → ℝ := Real.smoothStep (1 / 4) (3 / 4) with hφ
  have hφc : Continuous φ := (Real.contDiff_smoothStep _ _).continuous
  have hlt : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  have hφm : Monotone φ := Real.monotone_smoothStep hlt
  obtain ⟨q, hq, hq2, h1, h2⟩ : ∃ q : ℝ, 1 / 4 < q ∧ q < 1 / 2 ∧ φ q ≤ ρ ∧ 1 - ρ ≤ φ (1 - q) := by
    have e1 : ∀ᶠ q in 𝓝 (1 / 4 : ℝ), φ q < ρ := (hφc.tendsto _).eventually_lt_const (by
      rw [hφ, Real.smoothStep_of_le hlt le_rfl]
      exact hρ)
    have e2 : ∀ᶠ q in 𝓝 (1 / 4 : ℝ), 1 - ρ < φ (1 - q) :=
      ((hφc.comp (continuous_const.sub continuous_id)).tendsto _).eventually_const_lt (by
        rw [Function.comp_apply, hφ, Real.smoothStep_of_ge hlt (by norm_num)]
        linarith)
    have e3 : ∀ᶠ q in 𝓝 (1 / 4 : ℝ), q < 1 / 2 := eventually_lt_nhds (by norm_num)
    obtain ⟨q, hq, h⟩ := (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (1 / 4 : ℝ) ∈ 𝓝[>] (1 / 4))).exists
    exact ⟨q, h, hq.2.2, hq.1.le, hq.2.1.le⟩
  set ψ : ℝ → ℝ := fun u => bend q u + (q - bend q (1 - u)) with hψ
  have hψc : ContDiff ℝ ∞ ψ :=
    contDiff_bend.add (contDiff_const.sub (contDiff_bend.comp (contDiff_const.sub contDiff_id)))
  have hbm := monotone_bend hq
  have hψm : Monotone ψ := fun u v huv =>
    add_le_add (hbm huv) (sub_le_sub_left (hbm (sub_le_sub_left huv 1)) q)
  have hψd : ∀ u, deriv ψ u = deriv (bend q) u + deriv (bend q) (1 - u) := fun u => by
    have hb : ∀ v, HasDerivAt (bend q) (deriv (bend q) v) v := fun v =>
      (contDiff_bend.differentiable (by simp) v).hasDerivAt
    have h3 := (hb u).add (((hb (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)).const_sub q)
    rw [show deriv ψ u = _ from h3.deriv]
    ring
  refine ⟨φ, ψ, 1 - 2 * q, by linarith, Real.contDiff_smoothStep _ _, hψc, hφm, hψm,
    fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun u hu => ⟨?_, ?_⟩,
    fun u hu => ⟨?_, ?_⟩, fun u v huv => ?_, fun u v huv => ?_, fun u => ?_, fun u hu => ?_⟩
  · exact Real.smoothStep_of_le hlt hu
  · simp only [hψ]
    rw [bend_of_le hq hu, bend_of_ge hq (by linarith), sub_self, add_zero]
  · exact Real.smoothStep_of_ge hlt hu
  · simp only [hψ]
    rw [bend_of_le hq (by linarith : 1 - u ≤ 1 / 4), bend_of_ge hq (by linarith : q ≤ u)]
    ring
  · rcases lt_or_ge u q with h | h
    · refine .inr (add_lt_add_of_lt_of_le ?_
        (sub_le_sub_left (hbm (sub_le_sub_left huv.le 1)) q))
      exact (strictMonoOn_bend hq h.le (min_le_right v q) (lt_min huv h)).trans_le
        (hbm (min_le_left v q))
    rcases lt_or_ge (1 - q) v with h' | h'
    · refine .inr (add_lt_add_of_le_of_lt (hbm huv.le) (sub_lt_sub_left ?_ q))
      exact (strictMonoOn_bend hq (by simp only [mem_Iic]; linarith) (min_le_right (1 - u) q)
        (lt_min (sub_lt_sub_left huv 1) (by linarith))).trans_le (hbm (min_le_left _ _))
    · exact .inl (Real.strictMonoOn_smoothStep ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ huv)
  · rcases le_or_gt u q with h | h
    · exact .inl ((hφm h).trans h1)
    rcases le_or_gt (1 - q) v with h' | h'
    · exact .inr (h2.trans (hφm h'))
    have h3 : u < v := hψm.reflect_lt huv
    simp only [hψ] at huv
    rw [bend_of_ge hq h.le, bend_of_ge hq (by linarith : q ≤ 1 - u),
      bend_of_ge hq (h.trans h3).le, bend_of_ge hq (by linarith : q ≤ 1 - v)] at huv
    exact absurd huv (lt_irrefl _)
  · have h0 : ∀ u, 0 ≤ deriv (bend q) u := fun u => hbm.deriv_nonneg
    rcases lt_or_ge u q with h | h
    · exact .inr (by rw [hψd]; linarith [deriv_bend_pos hq h, h0 (1 - u)])
    rcases lt_or_ge (1 - q) u with h' | h'
    · exact .inr (by rw [hψd]; linarith [deriv_bend_pos hq (by linarith : 1 - u < q), h0 u])
    · exact .inl (Real.deriv_smoothStep_pos (by linarith) (by linarith))
  · rcases le_or_gt u q with h | h
    · exact .inl ((hφm h).trans h1)
    rcases le_or_gt (1 - q) u with h' | h'
    · exact .inr (h2.trans (hφm h'))
    rw [hψd, deriv_bend_of_gt hq h, deriv_bend_of_gt hq (by linarith), add_zero] at hu
    exact absurd hu (lt_irrefl _)

namespace IsProfile

variable {ρ c : ℝ} {φ ψ : ℝ → ℝ}

/-- Height that is added close to the ends is added within any larger distance of them. -/
theorem mono (h : IsProfile ρ φ ψ c) {σ : ℝ} (hσ : ρ ≤ σ) : IsProfile σ φ ψ c :=
  { h with
    le_or_le := fun u v huv => (h.le_or_le u v huv).imp (fun h' => h'.trans hσ) fun h' =>
      (sub_le_sub_left hσ 1).trans h'
    of_deriv_pos := fun u hu => (h.of_deriv_pos u hu).imp (fun h' => h'.trans hσ) fun h' =>
      (sub_le_sub_left hσ 1).trans h' }

/-- Between the ends the bent annuli lie strictly between the heights `0` and `1`. -/
theorem height_mem (h : IsProfile ρ φ ψ c) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < c * x + ψ u ∧ c * x + ψ u < 1 := by
  constructor
  · have h3 : 0 < ψ u := by
      refine lt_of_lt_of_le ?_ (h.monotone_height (min_le_left u (1 / 4)))
      rw [(h.lower _ (min_le_right _ _)).2]
      exact lt_min h0 (by norm_num)
    have := mul_nonneg h.pos.le hx.1
    linarith
  · have h3 : c + ψ u < 1 := by
      refine lt_of_le_of_lt (add_le_add_right (h.monotone_height (le_max_left u (3 / 4))) c) ?_
      rw [(h.upper _ (le_max_right _ _)).2]
      exact max_lt h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hx.2 h.pos.le
    linarith

end IsProfile

end Profiles

/-- A family of disjoint annuli in `V × [0, 1]`, each going from height `0` to height `1`, described
by maps of the strip of period `2π` in the first variable: smooth up to the ends, injective modulo
the period, and immersed up to the ends. -/
structure IsAnnuli {ι : Type*} (g : ι → ℝ × ℝ → V × ℝ) : Prop where
  /-- The maps are differentiable up to both ends. -/
  contDiffOn : ∀ i, ContDiffOn ℝ 1 (g i) strip
  /-- They close up to annuli. -/
  periodic : ∀ i t u, g i (t + 2 * Real.pi, u) = g i (t, u)
  /-- The lower ends have height `0`. -/
  snd_zero : ∀ i t, (g i (t, 0)).2 = 0
  /-- The upper ends have height `1`. -/
  snd_one : ∀ i t, (g i (t, 1)).2 = 1
  /-- The annuli lie between these heights. -/
  snd_mem : ∀ i, ∀ z ∈ strip, (g i z).2 ∈ Icc (0 : ℝ) 1
  /-- They are disjoint and have no double points. -/
  injective : ∀ i j, ∀ z ∈ strip, ∀ w ∈ strip, g i z = g j w →
    i = j ∧ z.2 = w.2 ∧ ∃ k : ℤ, z.1 - w.1 = k * (2 * Real.pi)
  /-- They are immersed, the ends included. -/
  immersion : ∀ i, ∀ z ∈ strip, Function.Injective (fderivWithin ℝ (g i) strip z)

namespace IsAnnuli

variable {ι : Type*} {g : ι → ℝ × ℝ → V × ℝ}

/-- The lower edge belongs to the strip. -/
theorem mem_zero (t : ℝ) : (t, (0 : ℝ)) ∈ strip := ⟨mem_univ _, by simp⟩

/-- An annulus takes the same values after any whole number of turns. -/
theorem add_int (h : IsAnnuli g) (i : ι) (t u : ℝ) (k : ℤ) :
    g i (t + k * (2 * Real.pi), u) = g i (t, u) :=
  Function.Periodic.int_mul (f := fun t => g i (t, u)) (c := 2 * Real.pi)
    (fun t => h.periodic i t u) k t

/-- Every angle comes into `[0, 2π]` after a whole number of turns. -/
theorem exists_shift (t : ℝ) : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  refine ⟨-⌊t / (2 * Real.pi)⌋, ?_⟩
  have h := Real.two_pi_pos
  have h1 := Int.floor_le (t / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
  rw [le_div_iff₀ h] at h1
  rw [div_lt_iff₀ h] at h2
  push_cast
  constructor <;> linarith

/-- An annulus has the same differential after any whole number of turns. -/
theorem fderivWithin_add_int (h : IsAnnuli g) (i : ι) (t u : ℝ) (k : ℤ) :
    fderivWithin ℝ (g i) strip (t + k * (2 * Real.pi), u) = fderivWithin ℝ (g i) strip (t, u) :=
  fderivWithin_strip_add_int (h.periodic i) t u k

/-- The height of an annulus is least on its lower edge. -/
theorem isLocalMinOn (h : IsAnnuli g) (i : ι) (t : ℝ) :
    IsLocalMinOn (fun z => (g i z).2) strip (t, 0) := by
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_
  show (g i (t, 0)).2 ≤ _
  rw [h.snd_zero]
  exact (h.snd_mem i z hz).1

/-- An annulus is differentiable at each point of the strip, up to the edges. -/
theorem hasFDerivWithinAt (h : IsAnnuli g) (i : ι) {z : ℝ × ℝ} (hz : z ∈ strip) :
    HasFDerivWithinAt (g i) (fderivWithin ℝ (g i) strip z) strip z :=
  ((h.contDiffOn i).differentiableOn one_ne_zero z hz).hasFDerivWithinAt

/-- On the lower edge the height is constant along the edge and does not decrease away from it. -/
theorem fderivWithin_snd (h : IsAnnuli g) (i : ι) (t : ℝ) :
    (fderivWithin ℝ (g i) strip (t, 0) (1, 0)).2 = 0 ∧
      0 ≤ (fderivWithin ℝ (g i) strip (t, 0) (0, 1)).2 := by
  have hd := (h.hasFDerivWithinAt i (mem_zero t)).snd
  constructor
  · refine (h.isLocalMinOn i t).hasFDerivWithinAt_eq_zero hd
      (mem_posTangentConeAt_of_segment_subset ?_) (mem_posTangentConeAt_of_segment_subset ?_)
    · exact convex_strip.segment_subset (mem_zero t) ⟨mem_univ _, by simp⟩
    · exact convex_strip.segment_subset (mem_zero t) ⟨mem_univ _, by simp⟩
  · exact (h.isLocalMinOn i t).hasFDerivWithinAt_nonneg hd
      (mem_posTangentConeAt_of_segment_subset
        (convex_strip.segment_subset (mem_zero t) ⟨mem_univ _, by simp⟩))

/-- Near the lower end no point of one annulus lies vertically above a point of an annulus with a
larger parameter. -/
theorem eventually_ne_add (h : IsAnnuli g) (i j : ι) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1,
      0 ≤ s → s ≤ q.2.2 → q.2.2 ≤ 1 → ∀ r : ℝ, 0 < r →
        g i (q.1, s) ≠ g j (q.2.1, q.2.2) + (0, r) := by
  refine (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    (P := fun s q => 0 ≤ s → s ≤ q.2.2 → q.2.2 ≤ 1 → ∀ r : ℝ, 0 < r →
      g i (q.1, s) ≠ g j (q.2.1, q.2.2) + (0, r)) ?_
  rintro ⟨t, t', s'⟩ ⟨-, -, hs'⟩
  by_cases he : g i (t, 0) = g j (t', s')
  · obtain ⟨rfl, h0, k, hk⟩ := h.injective i j _ (mem_zero t) (t', s') ⟨mem_univ _, hs'⟩ he
    obtain rfl : s' = 0 := h0.symm
    have key := AnnulusEnds.eventually_ne_add (h.contDiffOn i) (h.immersion i _ (mem_zero t))
      (h.fderivWithin_snd i t).1 (h.fderivWithin_snd i t).2
    have hc : Continuous fun z : ℝ × (ℝ × ℝ × ℝ) =>
        (((z.2.1, z.1) : ℝ × ℝ), ((z.2.2.1 + k * (2 * Real.pi), z.2.2.2) : ℝ × ℝ)) := by fun_prop
    have ht := hc.tendsto (0, (t, t', 0))
    rw [show t' + k * (2 * Real.pi) = t by simp only at hk; linarith] at ht
    filter_upwards [ht.eventually key] with z hz h1 h2 h3 r hr he'
    refine hz ⟨mem_univ _, h1, h2.trans h3⟩ ⟨mem_univ _, h1.trans h2, h3⟩ h2 r hr ?_
    rw [h.add_int]
    exact he'
  · set C : Set (ℝ × (ℝ × ℝ × ℝ)) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2.2.2 ∧ z.2.2.2 ≤ 1} with hC
    have ha : Tendsto (fun z : ℝ × (ℝ × ℝ × ℝ) => g i (z.2.1, z.1)) (𝓝[C] (0, (t, t', s')))
        (𝓝 (g i (t, 0))) := by
      have hc : Continuous fun z : ℝ × (ℝ × ℝ × ℝ) => ((z.2.1, z.1) : ℝ × ℝ) := by fun_prop
      exact ((h.contDiffOn i).continuousOn _ (mem_zero t)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto _).mono_left nhdsWithin_le_nhds, eventually_of_mem
          self_mem_nhdsWithin fun z hz => ⟨mem_univ _, hz.1, hz.2.1.trans hz.2.2⟩⟩)
    have hb : Tendsto (fun z : ℝ × (ℝ × ℝ × ℝ) => g j (z.2.2.1, z.2.2.2)) (𝓝[C] (0, (t, t', s')))
        (𝓝 (g j (t', s'))) := by
      have hc : Continuous fun z : ℝ × (ℝ × ℝ × ℝ) => ((z.2.2.1, z.2.2.2) : ℝ × ℝ) := by fun_prop
      exact ((h.contDiffOn j).continuousOn _ ⟨mem_univ _, hs'⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto _).mono_left nhdsWithin_le_nhds, eventually_of_mem
          self_mem_nhdsWithin fun z hz => ⟨mem_univ _, hz.1.trans hz.2.1, hz.2.2⟩⟩)
    by_cases h1 : (g i (t, 0)).1 = (g j (t', s')).1
    · have h2 : (g i (t, 0)).2 < (g j (t', s')).2 := by
        refine lt_of_le_of_ne ?_ fun h2 => he (Prod.ext h1 h2)
        rw [h.snd_zero]
        exact (h.snd_mem j _ ⟨mem_univ _, hs'⟩).1
      have h3 := eventually_nhdsWithin_iff.1 (((continuous_snd.tendsto _).comp ha).eventually_lt
        ((continuous_snd.tendsto _).comp hb) h2)
      filter_upwards [h3] with z hz h4 h5 h6 r hr he'
      have h7 := hz ⟨h4, h5, h6⟩
      simp only [Function.comp_apply, he', Prod.snd_add] at h7
      linarith
    · have h3 := eventually_nhdsWithin_iff.1 ((((continuous_fst.tendsto _).comp ha).prodMk_nhds
        ((continuous_fst.tendsto _).comp hb)).eventually_mem
          (isClosed_diagonal.isOpen_compl.mem_nhds h1))
      filter_upwards [h3] with z hz h4 h5 h6 r hr he'
      refine hz ⟨h4, h5, h6⟩ ?_
      show (g i (z.2.1, z.1)).1 = (g j (z.2.2.1, z.2.2.2)).1
      rw [he', Prod.fst_add, add_zero]

/-- Near the lower end downward directions do not go to upward vertical vectors. -/
theorem eventually_fderivWithin_ne (h : IsAnnuli g) (i : ι) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * Real.pi), (t, s) ∈ strip → ∀ d : ℝ × ℝ, d.2 ≤ 0 →
      ∀ r : ℝ, 0 < r → fderivWithin ℝ (g i) strip (t, s) d ≠ (0, r) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun s t => (t, s) ∈ strip → ∀ d : ℝ × ℝ, d.2 ≤ 0 →
      ∀ r : ℝ, 0 < r → fderivWithin ℝ (g i) strip (t, s) d ≠ (0, r)) fun t _ => ?_
  exact (continuous_swap.tendsto (0, t)).eventually
    (AnnulusEnds.eventually_fderivWithin_ne (h.contDiffOn i) (h.immersion i _ (mem_zero t))
      (h.fderivWithin_snd i t).1 (h.fderivWithin_snd i t).2)

/-- The two facts for all parameters up to one height. -/
theorem exists_lower [Finite ι] (h : IsAnnuli g) :
    ∃ ρ > 0, ρ < 1 ∧ ∀ s ∈ Icc 0 ρ, ∀ i t,
      (∀ j t', ∀ s' ∈ Icc s 1, ∀ r : ℝ, 0 < r → g i (t, s) ≠ g j (t', s') + (0, r)) ∧
      ∀ d : ℝ × ℝ, d.2 ≤ 0 → ∀ r : ℝ, 0 < r → fderivWithin ℝ (g i) strip (t, s) d ≠ (0, r) := by
  have h1 := eventually_all.2 fun i => eventually_all.2 fun j => h.eventually_ne_add i j
  have h2 := eventually_all.2 fun i => h.eventually_fderivWithin_ne i
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun s hs i t => ?_⟩
  have hs1 : s ≤ 1 := hs.2.trans ((min_le_right _ _).trans (by norm_num))
  obtain ⟨h4, h5⟩ := h3 (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε))
  obtain ⟨k, hk⟩ := exists_shift t
  constructor
  · intro j t' s' hs' r hr
    obtain ⟨k', hk'⟩ := exists_shift t'
    have := h4 i j (t + k * (2 * Real.pi), t' + k' * (2 * Real.pi), s')
      ⟨hk, hk', hs.1.trans hs'.1, hs'.2⟩ hs.1 hs'.1 hs'.2 r hr
    rwa [h.add_int, h.add_int] at this
  · intro d hd r hr
    have := h5 i _ hk ⟨mem_univ _, hs.1, hs1⟩ d hd r hr
    rwa [h.fderivWithin_add_int] at this

/-- Turned upside down, the strip is itself. -/
theorem mapsTo_flip : MapsTo (fun z : ℝ × ℝ => ((z.1, 1 - z.2) : ℝ × ℝ)) strip strip := fun _ hz =>
  ⟨mem_univ _, sub_nonneg.2 hz.2.2, by simpa using hz.2.1⟩

/-- The differential of an annulus turned upside down. -/
theorem hasFDerivWithinAt_flip (h : IsAnnuli g) (i : ι) {z : ℝ × ℝ} (hz : z ∈ strip) :
    HasFDerivWithinAt (fun z : ℝ × ℝ => ((g i (z.1, 1 - z.2)).1, 1 - (g i (z.1, 1 - z.2)).2))
      (((ContinuousLinearMap.fst ℝ V ℝ).prod (-ContinuousLinearMap.snd ℝ V ℝ)).comp
        ((fderivWithin ℝ (g i) strip (z.1, 1 - z.2)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)))) strip z := by
  have h1 : HasFDerivWithinAt (fun z : ℝ × ℝ => ((z.1, 1 - z.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) strip z :=
    hasFDerivWithinAt_fst.prodMk (hasFDerivWithinAt_snd.const_sub 1)
  have h3 := (h.hasFDerivWithinAt i (mapsTo_flip hz)).comp z h1 mapsTo_flip
  exact h3.fst.prodMk (h3.snd.const_sub 1)

/-- Turned upside down, annuli are annuli. -/
theorem flip (h : IsAnnuli g) :
    IsAnnuli fun i (z : ℝ × ℝ) => ((g i (z.1, 1 - z.2)).1, 1 - (g i (z.1, 1 - z.2)).2) := by
  refine ⟨fun i => ?_, fun i t u => by simp only [h.periodic], fun i t => by
    simp [h.snd_one], fun i t => by simp [h.snd_zero], fun i z hz => ?_, fun i j z hz w hw he => ?_,
    fun i z hz => ?_⟩
  · have h1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => g i (z.1, 1 - z.2)) strip :=
      (h.contDiffOn i).comp (by fun_prop) mapsTo_flip
    exact h1.fst.prodMk (contDiffOn_const.sub h1.snd)
  · have := h.snd_mem i _ (mapsTo_flip hz)
    exact ⟨sub_nonneg.2 this.2, by simpa using this.1⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨h3, h4, h5⟩ := h.injective i j _ (mapsTo_flip hz) _ (mapsTo_flip hw)
      (Prod.ext h1 (by linarith))
    exact ⟨h3, by simpa using h4, h5⟩
  · rw [(h.hasFDerivWithinAt_flip i hz).fderivWithin (uniqueDiffOn_strip z hz)]
    have h1 : Function.Injective
        ((ContinuousLinearMap.fst ℝ V ℝ).prod (-ContinuousLinearMap.snd ℝ V ℝ)) := fun a b hab => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      exact Prod.ext h1 (neg_injective h2)
    have h2 : Function.Injective
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun a b hab => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      exact Prod.ext h1 (neg_injective h2)
    exact h1.comp ((h.immersion i _ (mapsTo_flip hz)).comp h2)

/-- **Near the ends the annuli run upwards**: for parameters near one of the ends, no point lies
vertically above a point with a larger parameter, and no downward direction goes to an upward
vertical vector. -/
theorem exists_ends [Finite ι] (h : IsAnnuli g) :
    ∃ ρ > 0, (∀ i j t t' s s', 0 ≤ s → s ≤ s' → s' ≤ 1 → s ≤ ρ ∨ 1 - ρ ≤ s' →
        ∀ r : ℝ, 0 < r → g i (t, s) ≠ g j (t', s') + (0, r)) ∧
      ∀ i t s, 0 ≤ s → s ≤ 1 → s ≤ ρ ∨ 1 - ρ ≤ s → ∀ d : ℝ × ℝ, d.2 ≤ 0 → ∀ r : ℝ, 0 < r →
        fderivWithin ℝ (g i) strip (t, s) d ≠ (0, r) := by
  obtain ⟨ρ, hρ, hρ1, h1⟩ := h.exists_lower
  obtain ⟨σ, hσ, hσ1, h2⟩ := h.flip.exists_lower
  refine ⟨min ρ σ, lt_min hρ hσ, fun i j t t' s s' h0 hs h1' hor r hr he => ?_,
    fun i t s h0 h1' hor d hd r hr he => ?_⟩
  · rcases hor with hor | hor
    · exact (h1 s ⟨h0, hor.trans (min_le_left _ _)⟩ i t).1 j t' s' ⟨hs, h1'⟩ r hr he
    · refine (h2 (1 - s') ⟨by linarith, by linarith [min_le_right ρ σ]⟩ j t').1 i t (1 - s)
        ⟨by linarith, by linarith⟩ r hr ?_
      simp only [sub_sub_cancel, he, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
      exact Prod.ext rfl (by ring)
  · rcases hor with hor | hor
    · exact (h1 s ⟨h0, hor.trans (min_le_left _ _)⟩ i t).2 d hd r hr he
    · have hz : (t, 1 - s) ∈ strip := ⟨mem_univ _, by simpa using h1', by simpa using h0⟩
      have h3 := (h2 (1 - s) ⟨by linarith, by linarith [min_le_right ρ σ]⟩ i t).2 (-d.1, d.2) hd
        r hr
      rw [(h.hasFDerivWithinAt_flip i hz).fderivWithin (uniqueDiffOn_strip _ hz)] at h3
      refine h3 ?_
      have h4 : ((-d.1, -d.2) : ℝ × ℝ) = -d := rfl
      simp only [sub_sub_cancel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply,
        h4, map_neg, he]
      simp

/-- **Annuli can be bent to products near their ends.**  The new annuli stand still near their ends,
where the height rises, and follow the old ones in between. -/
theorem exists_bent [Finite ι] (h : IsAnnuli g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ ψ c, IsProfile δ φ ψ c ∧
      (∀ i j t t' u u', (g i (t, φ u)).1 = (g j (t', φ u')).1 →
        c * (g i (t, φ u)).2 + ψ u = c * (g j (t', φ u')).2 + ψ u' →
          i = j ∧ u = u' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) ∧
      ∀ i z, ∃ F' : ℝ × ℝ →L[ℝ] V × ℝ, Function.Injective F' ∧ HasFDerivAt
        (fun z : ℝ × ℝ => ((g i (z.1, φ z.2)).1, c * (g i (z.1, φ z.2)).2 + ψ z.2)) F' z := by
  obtain ⟨ρ, hρ, h1, h2⟩ := h.exists_ends
  obtain ⟨φ, ψ, c, hp⟩ := exists_isProfile (lt_min hρ hδ)
  obtain ⟨hc, hφ, hψ, hφm, hψm, hφI, hl, hu, hlt, hψρ, hd, hdρ⟩ := hp.mono (min_le_left ρ δ)
  have key : ∀ i j t t' u u', u < u' → (g i (t, φ u)).1 = (g j (t', φ u')).1 →
      c * (g i (t, φ u)).2 + ψ u ≠ c * (g j (t', φ u')).2 + ψ u' := by
    intro i j t t' u u' huu hx hy
    have he : g i (t, φ u) = g j (t', φ u') + (0, (ψ u' - ψ u) / c) := by
      refine Prod.ext (by simpa using hx) ?_
      rw [Prod.snd_add]
      field_simp
      linarith
    rcases (hψm huu.le).eq_or_lt with h3 | h3
    · rw [h3, sub_self, zero_div, Prod.mk_zero_zero, add_zero] at he
      have h4 := (h.injective i j _ ⟨mem_univ _, hφI u⟩ _ ⟨mem_univ _, hφI u'⟩ he).2.1
      rcases hlt u u' huu with h5 | h5
      · exact h5.ne h4
      · exact h5.ne h3
    · exact h1 i j t t' _ _ (hφI u).1 (hφm huu.le) (hφI u').2 (hψρ u u' h3) _
        (div_pos (sub_pos.2 h3) hc) he
  refine ⟨φ, ψ, c, hp.mono (min_le_right ρ δ), fun i j t t' u u' hx hy => ?_, fun i z => ?_⟩
  · rcases lt_trichotomy u u' with h3 | rfl | h3
    · exact absurd hy (key i j t t' u u' h3 hx)
    · have h4 : g i (t, φ u) = g j (t', φ u) :=
        Prod.ext hx (mul_left_cancel₀ hc.ne' (add_right_cancel hy))
      obtain ⟨h5, -, h6⟩ := h.injective i j _ ⟨mem_univ _, hφI u⟩ _ ⟨mem_univ _, hφI u⟩ h4
      exact ⟨h5, rfl, h6⟩
    · exact absurd hy.symm (key j i t' t u' u h3 hx.symm)
  · have hz : ((z.1, φ z.2) : ℝ × ℝ) ∈ strip := ⟨mem_univ _, hφI _⟩
    have hφd : HasDerivAt φ (deriv φ z.2) z.2 := (hφ.differentiable (by simp) _).hasDerivAt
    have hψd : HasDerivAt ψ (deriv ψ z.2) z.2 := (hψ.differentiable (by simp) _).hasDerivAt
    have h3 : HasFDerivAt (fun z : ℝ × ℝ => ((z.1, φ z.2) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv φ z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      hasFDerivAt_fst.prodMk (hφd.comp_hasFDerivAt z hasFDerivAt_snd)
    have h4 := (h.hasFDerivWithinAt i hz).comp_hasFDerivAt z h3
      (Eventually.of_forall fun w => (⟨mem_univ _, hφI _⟩ : ((w.1, φ w.2) : ℝ × ℝ) ∈ strip))
    refine ⟨_, ?_,
      h4.fst.prodMk ((h4.snd.const_mul c).add (hψd.comp_hasFDerivAt z hasFDerivAt_snd))⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    obtain ⟨e1, e2⟩ := Prod.mk.inj hab
    set G := fderivWithin ℝ (g i) strip (z.1, φ z.2) with hG
    have e3 : (G (a, deriv φ z.2 * b)).1 = 0 := e1
    have e4 : c * (G (a, deriv φ z.2 * b)).2 + deriv ψ z.2 * b = 0 := e2
    have hinj := (injective_iff_map_eq_zero G).1 (h.immersion i _ hz)
    have hψ0 : 0 ≤ deriv ψ z.2 := hψm.deriv_nonneg
    rcases hψ0.eq_or_lt with h5 | h5
    · rw [← h5, zero_mul, add_zero] at e4
      have h6 := hinj _ (Prod.ext e3 ((mul_eq_zero.1 e4).resolve_left hc.ne'))
      obtain ⟨h7, h8⟩ := Prod.mk.inj h6
      have h9 := (hd z.2).resolve_right h5.not_lt
      exact Prod.ext h7 ((mul_eq_zero.1 h8).resolve_left h9.ne')
    · by_cases hb : b = 0
      · rw [hb, mul_zero, mul_zero, add_zero] at e4
        rw [hb, mul_zero] at e3
        have h6 := hinj _ (Prod.ext e3 ((mul_eq_zero.1 e4).resolve_left hc.ne'))
        exact Prod.ext (Prod.mk.inj h6).1 hb
      · refine absurd ?_ (h2 i z.1 _ (hφI _).1 (hφI _).2 (hdρ _ h5)
          (-b⁻¹ • (a, deriv φ z.2 * b)) ?_ _ (div_pos h5 hc))
        · rw [map_smul]
          refine Prod.ext ?_ ?_
          · rw [Prod.smul_fst, e3, smul_zero]
          · rw [Prod.smul_snd, smul_eq_mul, eq_div_iff hc.ne', mul_assoc, mul_comm _ c,
              eq_neg_of_add_eq_zero_left e4]
            field_simp
        · have : -b⁻¹ * (deriv φ z.2 * b) = -deriv φ z.2 := by field_simp
          rw [Prod.smul_snd, smul_eq_mul, this]
          exact neg_nonpos.2 hφm.deriv_nonneg

end IsAnnuli

end Checks.AnnulusEnds
