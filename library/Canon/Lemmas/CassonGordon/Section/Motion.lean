/-
The motion which turns the direction and is the turn of the angle in the tube.
-/
import Canon.Lemmas.CassonGordon.Section.PhaseFlow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The motion of the phase

The flow which turns the direction, run for part of the time, followed by the turn of the tube for
the rest, is a motion of the points at which the function does not vanish: it covers a motion of
the directions which moves a neighbourhood of an orbit off that orbit, and in the inner part of
the tube it is the turn of the angle.

## Main results

* `Manifold.exists_turning_time`: the time of turning of each direction.
* `Manifold.exists_phase_motion`: the motion.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Topology

noncomputable section

namespace Manifold

/-- A turn by `a` moves a point of the circle by at most `|a|`. -/
theorem norm_exp_mul_sub_le {θ : ℂ} (hθ : ‖θ‖ = 1) (a : ℝ) :
    ‖Complex.exp (a * Complex.I) * θ - θ‖ ≤ |a| := by
  rw [show Complex.exp (a * Complex.I) * θ - θ = (Complex.exp (Complex.I * a) - 1) * θ by
    rw [mul_comm Complex.I]; ring, norm_mul, hθ, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **The time of turning.**  For a finite set in the circle inside an open set `O` there is a
continuous time `β` of turning such that each point with nonzero time stays in `O` while it
turns, and the points near the finite set are turned off it. -/
theorem exists_turning_time {Q O : Set ℂ} (hQ : Q.Finite) (hQne : Q.Nonempty) (hO : IsOpen O)
    (hQO : Q ⊆ O) :
    ∃ (β : ℂ → ℝ) (ε : ℝ), 0 < ε ∧ Continuous β ∧
      (∀ θ : ℂ, ‖θ‖ = 1 → θ ∉ O → ∀ᶠ θ' in 𝓝 θ, β θ' = 0) ∧
      (∀ θ : ℂ, ‖θ‖ = 1 → β θ ≠ 0 → ∀ a, |a| ≤ |β θ| → Complex.exp (a * Complex.I) * θ ∈ O) ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ q ∈ Q, ‖θ - q‖ < ε →
        ∀ q' ∈ Q, Complex.exp (β θ * Complex.I) * θ ≠ q' := by
  obtain ⟨η₀, hη₀, hthick⟩ := hQ.isCompact.exists_thickening_subset_open hO hQO
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < η₀ ∧ η < 1 ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → η ≤ ‖q - q'‖ := by
    refine ((eventually_lt_nhds hη₀).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds).and ?_)
    refine (eventually_all_finite hQ).2 fun q _ => (eventually_all_finite hQ).2 fun q' _ => ?_
    by_cases h : q = q'
    · exact Eventually.of_forall fun η hne => absurd h hne
    · filter_upwards [(eventually_le_nhds (norm_pos_iff.2 (sub_ne_zero.2 h))).filter_mono
        nhdsWithin_le_nhds] with η hη _ using hη
  obtain ⟨η, ⟨hηη₀, hη1, hsep⟩, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  let β : ℂ → ℝ := fun θ => η / 4 * max 0 (min 1 (2 - infDist θ Q / (η / 4)))
  have hnonneg : ∀ θ, 0 ≤ β θ := fun θ => mul_nonneg (by positivity) (le_max_left _ _)
  have hle : ∀ θ, β θ ≤ η / 4 := fun θ =>
    mul_le_of_le_one_right (by positivity) (max_le zero_le_one (min_le_left _ _))
  have hzero : ∀ θ, η / 2 ≤ infDist θ Q → β θ = 0 := fun θ h => by
    have h1 : 2 - infDist θ Q / (η / 4) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
    simp only [β, max_eq_left ((min_le_right _ _).trans h1), mul_zero]
  have hπ : Complex.exp ((η / 4 : ℝ) * Complex.I) ≠ 1 := fun h => by
    rw [← Circle.coe_exp] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Circle.coe_eq_one.1 h)
    rcases lt_trichotomy n 0 with hn0 | rfl | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith [Real.two_le_pi]
    · simp only [Int.cast_zero, zero_mul] at hn; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hn0
      nlinarith [Real.two_le_pi]
  refine ⟨β, min (η / 4) (‖Complex.exp ((η / 4 : ℝ) * Complex.I) - 1‖ / 2),
    lt_min (by positivity) (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hπ))),
    continuous_const.mul (continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_infDist_pt Q).div_const _)))), fun θ _ hθO => ?_,
    fun θ hθ hne a ha => ?_, fun θ hθ q hq hdist q' hq' heq => ?_⟩
  · have hd : η / 2 < infDist θ Q := by
      by_contra h
      refine hθO (hthick ?_)
      rw [mem_thickening_iff_infDist_lt hQne]
      linarith [not_lt.1 h]
    filter_upwards [(continuous_infDist_pt Q).continuousAt.eventually (lt_mem_nhds hd)] with θ' h
    exact hzero θ' h.le
  · have hd : infDist θ Q < η / 2 := not_le.1 fun h => hne (hzero θ h)
    refine hthick ?_
    rw [mem_thickening_iff_infDist_lt hQne]
    refine lt_of_le_of_lt (infDist_le_infDist_add_dist (y := θ)) ?_
    rw [Complex.dist_eq]
    linarith [norm_exp_mul_sub_le hθ a, hle θ, abs_of_nonneg (hnonneg θ)]
  · have hd : infDist θ Q ≤ η / 4 := (infDist_le_dist_of_mem hq).trans
      (by rw [Complex.dist_eq]; exact hdist.le.trans (min_le_left _ _))
    have hβ : β θ = η / 4 := by
      have h1 : 1 ≤ 2 - infDist θ Q / (η / 4) := by
        have : infDist θ Q / (η / 4) ≤ 1 := by rw [div_le_one (by positivity)]; exact hd
        linarith
      simp only [β, min_eq_left h1, max_eq_right zero_le_one, mul_one]
    rw [hβ] at heq
    have hqq : q = q' := by
      by_contra h
      have h1 := hsep q hq q' hq' h
      have h2 : ‖q - q'‖ ≤ ‖θ - q‖ + ‖Complex.exp ((η / 4 : ℝ) * Complex.I) * θ - θ‖ := by
        rw [← heq, norm_sub_rev θ q]
        exact (norm_sub_le_norm_sub_add_norm_sub q θ _).trans (by rw [norm_sub_rev θ])
      have h3 := norm_exp_mul_sub_le hθ (η / 4)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ η / 4 by positivity)] at h3
      linarith [hdist.trans_le (min_le_left _ _)]
    have h4 : ‖θ - q‖ = ‖Complex.exp ((η / 4 : ℝ) * Complex.I) - 1‖ := by
      rw [hqq, ← heq, norm_sub_rev,
        show Complex.exp ((η / 4 : ℝ) * Complex.I) * θ - θ =
          (Complex.exp ((η / 4 : ℝ) * Complex.I) - 1) * θ by ring, norm_mul, hθ, mul_one]
    have h5 : ‖θ - q‖ < ‖Complex.exp ((η / 4 : ℝ) * Complex.I) - 1‖ / 2 :=
      hdist.trans_le (min_le_right _ _)
    linarith [norm_nonneg (θ - q)]

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MulAction G N]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- **The motion of the phase.**  It covers the turn by `β` of the directions, it is defined and
continuous where the function is not zero, and in the inner part of the tube it turns the
value. -/
theorem exists_phase_motion (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {e : N → M}
    (he : IsOpenEmbedding e) (s : C(M, ℂ)) (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ (s ∘ e))
    (hseq : ∀ (g : G) y, s (e (g • y)) = χ g * s (e y))
    (hC : ∀ x ∉ range e, ∃ g : G, ‖s x‖⁻¹ • s x = (χ g : ℂ))
    (hreg : ∀ y, ‖s (e y)‖ ≤ 2 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (s ∘ e) y))
    {τ : N × ℂ → N} {pr : N → N} (hτ : Continuous τ) (hpr : Continuous pr)
    (hτs : ∀ x z, s (e x) = 0 → ‖z‖ < 1 → s (e (τ (x, z))) = z ∧ pr (τ (x, z)) = x)
    (hprs : ∀ y, ‖s (e y)‖ < 1 → s (e (pr y)) = 0 ∧ τ (pr y, s (e y)) = y) :
    ∃ (c : Circle) (β : ℂ → ℝ) (ε : ℝ) (P : ℝ × M → M), 0 < ε ∧ Continuous β ∧
      (∀ θ : ℂ, ‖θ‖ = 1 → ∀ g g' : G, ‖θ - χ g * c‖ < ε →
        Complex.exp (β θ * Complex.I) * θ ≠ (χ g' * c : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s x ≠ 0 → ContinuousAt P (t, x)) ∧
      (∀ x, s x ≠ 0 → P (0, x) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s x ≠ 0 → s (P (t, x)) ≠ 0 ∧
        ‖s (P (t, x))‖⁻¹ • s (P (t, x)) =
          Complex.exp ((t * β (‖s x‖⁻¹ • s x) : ℝ) * Complex.I) * (‖s x‖⁻¹ • s x)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : N) (z : ℂ), s (e a) = 0 → z ≠ 0 → ‖z‖ < 1 / 2 →
        P (t, e (τ (a, z))) =
          e (τ (a, Complex.exp ((t * β (‖z‖⁻¹ • z) : ℝ) * Complex.I) * z)) := by
  classical
  obtain ⟨c, O, Φ, hO, hcO, hχO, hΦc, hΦ0, hΦ⟩ :=
    exists_phase_flow χ hsm he s hs hseq hC hreg
  obtain ⟨β, ε, hε, hβc, hβ0, hβO, hβoff⟩ := exists_turning_time
    (finite_range fun g : G => (χ g * c : ℂ)) (range_nonempty _) hO (range_subset_iff.2 hcO)
  let σ : N → ℂ := s ∘ e
  have hσc : Continuous σ := hs.continuous
  let lam : ℝ → ℝ := fun r => min 1 (max 0 ((9 / 10 - r) * (5 / 2)))
  have hlam1 : ∀ r, r ≤ 1 / 2 → lam r = 1 := fun r hr =>
    min_eq_left ((show (1 : ℝ) ≤ (9 / 10 - r) * (5 / 2) by linarith).trans (le_max_right _ _))
  have hlam0 : ∀ r, 9 / 10 ≤ r → lam r = 0 := fun r hr => by
    simp only [lam]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hlam : ∀ r, lam r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclid : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ht => by
    simp only [cl, min_eq_right ht.2, max_eq_right ht.1]
  let A : ℝ × N → ℝ := fun p => cl p.1 * β (‖σ p.2‖⁻¹ • σ p.2)
  let first : ℝ × N → N := fun p => Φ ((1 - lam ‖σ p.2‖) * A p) p.2
  let turn : ℝ × N → N := fun p =>
    τ (pr (first p), Complex.exp ((lam ‖σ p.2‖ * A p : ℝ) * Complex.I) * σ (first p))
  let PN : ℝ × N → N := fun p => if ‖σ p.2‖ < 1 then turn p else first p
  have hnorm : ∀ u : ℂ, u ≠ 0 → ‖‖u‖⁻¹ • u‖ = 1 := fun u hu => norm_smul_inv_norm (𝕜 := ℝ) hu
  have hfirst : ∀ p : ℝ × N, σ p.2 ≠ 0 →
      ‖σ (first p)‖⁻¹ • σ (first p) =
          Complex.exp (((1 - lam ‖σ p.2‖) * A p : ℝ) * Complex.I) * (‖σ p.2‖⁻¹ • σ p.2) ∧
        (‖σ p.2‖ < 1 → σ (first p) =
          Complex.exp (((1 - lam ‖σ p.2‖) * A p : ℝ) * Complex.I) * σ p.2) ∧
        σ (first p) ≠ 0 := by
    intro p hne
    have hp := hcl p.1
    by_cases ha : (1 - lam ‖σ p.2‖) * A p = 0
    · have h : first p = p.2 := by simp only [first, ha, hΦ0]
      rw [h, ha]
      simp [hne]
    · have hr : 1 / 2 ≤ ‖σ p.2‖ := le_of_not_gt fun h => ha (by rw [hlam1 _ h.le]; ring)
      have hβne : β (‖σ p.2‖⁻¹ • σ p.2) ≠ 0 := fun h => ha (by simp only [A, h, mul_zero])
      obtain ⟨h1, h2, h3⟩ := hΦ p.2 ((1 - lam ‖σ p.2‖) * A p) hr fun q hq =>
        hβO _ (hnorm _ hne) hβne q <| by
          have hb : |q| ≤ |(1 - lam ‖σ p.2‖) * A p| := by
            simpa using abs_sub_left_of_mem_uIcc hq
          refine hb.trans ?_
          simp only [A]
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [(hlam ‖σ p.2‖).2]), abs_of_nonneg hp.1]
          calc (1 - lam ‖σ p.2‖) * (cl p.1 * |β (‖σ p.2‖⁻¹ • σ p.2)|) ≤ 1 * (1 * |β (‖σ p.2‖⁻¹ • σ p.2)|) :=
                mul_le_mul (by linarith [(hlam ‖σ p.2‖).1]) (mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _))
                  (mul_nonneg hp.1 (abs_nonneg _)) zero_le_one
            _ = _ := by rw [one_mul, one_mul]
      exact ⟨h1, fun h => h3 (by linarith [show ‖s (e p.2)‖ < 1 from h]), fun h => by
        rw [show s (e (Φ ((1 - lam ‖σ p.2‖) * A p) p.2)) = 0 from h, norm_zero] at h2
        linarith⟩
  have hPN : ∀ p : ℝ × N, σ p.2 ≠ 0 → σ (PN p) ≠ 0 ∧
      ‖σ (PN p)‖⁻¹ • σ (PN p) = Complex.exp ((A p : ℝ) * Complex.I) * (‖σ p.2‖⁻¹ • σ p.2) := by
    intro p hne
    obtain ⟨hdir, hband, hfne⟩ := hfirst p hne
    by_cases h : ‖σ p.2‖ < 1
    · simp only [PN, if_pos h, turn]
      have hy : ‖σ (first p)‖ < 1 := by
        rw [hband h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h
      have hz := (hτs (pr (first p))
        (Complex.exp ((lam ‖σ p.2‖ * A p : ℝ) * Complex.I) * σ (first p)) (hprs _ hy).1
        (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hy)).1
      show σ (τ _) ≠ 0 ∧ ‖σ (τ _)‖⁻¹ • σ (τ _) = _
      rw [show σ (τ (pr (first p), Complex.exp ((lam ‖σ p.2‖ * A p : ℝ) * Complex.I) *
        σ (first p))) = _ from hz, hband h, ← mul_assoc, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, ← add_mul, add_sub_cancel, one_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact ⟨mul_ne_zero (Complex.exp_ne_zero _) hne, (mul_smul_comm _ _ _).symm⟩
    · simp only [PN, if_neg h]
      refine ⟨hfne, hdir.trans ?_⟩
      rw [hlam0 _ (by linarith [not_lt.1 h]), sub_zero, one_mul]
  have hPN0 : ∀ y, σ y ≠ 0 → PN (0, y) = y := fun y hy => by
    by_cases h : ‖σ y‖ < 1
    · simp only [PN, if_pos h, turn, first, A, hclid 0 ⟨le_rfl, zero_le_one⟩, zero_mul, mul_zero, hΦ0, Complex.ofReal_zero,
        Complex.exp_zero, one_mul]
      exact (hprs y h).2
    · simp only [PN, if_neg h, first, A, hclid 0 ⟨le_rfl, zero_le_one⟩, zero_mul, mul_zero, hΦ0]
  have hAc : ∀ p : ℝ × N, σ p.2 ≠ 0 → ContinuousAt A p := fun p hne =>
    ((by fun_prop : Continuous fun q : ℝ × N => cl q.1).continuousAt).mul (hβc.continuousAt.comp
      (((hσc.comp continuous_snd).norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hne)).smul
        (hσc.comp continuous_snd).continuousAt))
  have hPNc : ∀ p : ℝ × N, σ p.2 ≠ 0 → ContinuousAt PN p := by
    intro p hne
    have hl : Continuous fun q : ℝ × N => lam ‖σ q.2‖ := by fun_prop
    have hfc : ContinuousAt first p := hΦc.continuousAt.comp
      (((continuousAt_const.sub hl.continuousAt).mul (hAc p hne)).prodMk continuousAt_snd)
    by_cases h : ‖σ p.2‖ < 1
    · have hexp : ContinuousAt
          (fun q : ℝ × N => Complex.exp ((lam ‖σ q.2‖ * A q : ℝ) * Complex.I)) p :=
        (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).continuousAt.comp
            (hl.continuousAt.mul (hAc p hne))
      refine (hτ.continuousAt.comp ((hpr.continuousAt.comp hfc).prodMk
        (hexp.mul (hσc.continuousAt.comp hfc)))).congr ?_
      filter_upwards [(hσc.comp continuous_snd).norm.continuousAt.eventually
        (gt_mem_nhds h)] with q hq
      exact (if_pos hq).symm
    · refine hfc.congr ?_
      filter_upwards [(hσc.comp continuous_snd).norm.continuousAt.eventually
        (lt_mem_nhds (show (9 : ℝ) / 10 < ‖σ p.2‖ by linarith [not_lt.1 h]))] with q hq
      simp only [PN]
      split_ifs with hq1
      · have hl0 : lam ‖σ q.2‖ = 0 := hlam0 _ hq.le
        simp only [turn, hl0, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
        refine ((hprs (first q) ?_).2).symm
        show ‖σ (first q)‖ < 1
        have hq0 : σ q.2 ≠ 0 := norm_pos_iff.1 (by linarith [show (9 : ℝ) / 10 < ‖σ q.2‖ from hq])
        rw [(hfirst q hq0).2.1 hq1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hq1
      · rfl
  let P : ℝ × M → M := fun p => extend e (fun y => e (PN (p.1, y))) id p.2
  have hPe : ∀ t y, P (t, e y) = e (PN (t, y)) := fun t y => he.injective.extend_apply _ _ _
  have hPout : ∀ t, ∀ x ∉ range e, P (t, x) = x := fun t x hx => extend_apply' _ _ _ hx
  refine ⟨c, β, ε, P, hε, hβc, fun θ hθ g g' hd => hβoff θ hθ _ ⟨g, rfl⟩ hd _ ⟨g', rfl⟩, ?_, ?_, ?_,
    ?_⟩
  · intro t _ x hx
    by_cases hxr : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxr
      have hemb : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) e) := IsOpenEmbedding.id.prodMap he
      rw [show (t, e y) = Prod.map (id : ℝ → ℝ) e (t, y) from rfl, ← hemb.continuousAt_iff]
      refine (he.continuous.continuousAt.comp (hPNc (t, y) hx)).congr ?_
      exact Eventually.of_forall fun q => (hPe q.1 q.2).symm
    · obtain ⟨g, hg⟩ := hC x hxr
      have hd : ContinuousAt (fun z => ‖s z‖⁻¹ • s z) x :=
        (s.continuous.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul s.continuous.continuousAt
      have h0 := hd.eventually (hg ▸ hβ0 _ (Circle.norm_coe (χ g)) (hχO g) :
        ∀ᶠ θ' in 𝓝 (‖s x‖⁻¹ • s x), β θ' = 0)
      refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.eventually (h0.and (s.continuous.continuousAt.eventually_ne hx))]
        with q hq
      by_cases hqr : q.2 ∈ range e
      · obtain ⟨y, hy⟩ := hqr
        show q.2 = P (q.1, q.2)
        rw [← hy] at hq ⊢
        rw [hPe]
        have hA : A (q.1, y) = 0 := by
          show cl q.1 * β (‖s (e y)‖⁻¹ • s (e y)) = 0
          rw [hq.1, mul_zero]
        refine congrArg e ?_
        have h1 : first (q.1, y) = y := by simp only [first, hA, mul_zero, hΦ0]
        by_cases h : ‖σ y‖ < 1
        · simp only [PN, if_pos h, turn, h1, hA, mul_zero, Complex.ofReal_zero, zero_mul,
            Complex.exp_zero, one_mul]
          exact (hprs y h).2.symm
        · simp only [PN, if_neg h, h1]
      · exact (hPout q.1 q.2 hqr).symm
  · intro x hx
    by_cases hxr : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxr
      rw [hPe, hPN0 y hx]
    · exact hPout 0 x hxr
  · intro t ht x hx
    by_cases hxr : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxr
      rw [hPe]
      have h := hPN (t, y) hx
      simp only [A, hclid t ht] at h
      exact h
    · obtain ⟨g, hg⟩ := hC x hxr
      rw [hPout t x hxr, hg, (hβ0 _ (Circle.norm_coe (χ g)) (hχO g)).self_of_nhds]
      simp [hx]
  · intro t ht a z ha hz hz'
    rw [hPe]
    refine congrArg e ?_
    obtain ⟨h1, h2⟩ := hτs a z ha (by linarith)
    have h1' : σ (τ (a, z)) = z := h1
    have hl : lam ‖σ (τ (a, z))‖ = 1 := hlam1 _ (by rw [h1']; exact hz'.le)
    have hf : first (t, τ (a, z)) = τ (a, z) := by simp only [first, hl, sub_self, zero_mul, hΦ0]
    simp only [PN]
    rw [if_pos (by rw [h1']; linarith)]
    simp only [turn, hf, h1', h2, A, hclid t ht, hlam1 _ hz'.le, one_mul]

end Manifold
