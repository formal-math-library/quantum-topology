/-
Perturbed positions at an event level are regular.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Levels
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Regular
import Canon.FoamCategories.Ball.Proofs.StagedLoops.SweptRegular
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Chain

/-!
# Localisation at an event level

Let all that is special at a level lie over one place `z₀` of the axis.  Then the position of this
level, lifted by `u β + w` for a bump `β` at `z₀` and small `u`, `w` of one sign, is regular.  So a
step across the level follows from the step across the bumped event alone.

## Main results

* `FloerLinks.Sweep.exists_regular_perturb`: lifted positions are regular.
* `FloerLinks.Sweep.isCarriedBetween_of_bumped`: a step across the bumped event gives the step
  across the level.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- **A double point is alone on its strand**: the parameters near one are not double. -/
theorem eventually_not_isDouble {M : Link (𝓡 3) Space n}
    (hM : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf M) (j : Fin n) (θ : ℝ) :
    ∀ᶠ v in 𝓝[≠] θ, ¬ IsDouble M (M j v) := by
  obtain ⟨P, hP⟩ := hM
  obtain ⟨D, χ, hu, ha, hd⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
  let d : SameLink.Drawing M := ⟨D, χ, hu, ha, hd⟩
  obtain ⟨comp, u, H⟩ := exists_isTracing hd
  obtain ⟨e, -⟩ := H.cover j θ
  obtain ⟨δ, hδ, hiso, -⟩ := exists_radius_place d (Empty.elim : Empty → _) (.inl e) j θ
    fun y => y.elim
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [Metric.ball_mem_nhds θ hδ] with v hv hne
  exact hiso v (by rwa [Metric.mem_ball, Real.dist_eq] at hv) hne

/-- **A lifted zero at a nondegenerate critical point is simple**, if the lift has one sign. -/
theorem eventually_simple_zero {f β : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hβ : ContDiff ℝ ∞ β) {x : ℝ}
    (h₀ : f x = 0) (h₁ : deriv f x = 0) (h₂ : deriv (deriv f) x ≠ 0) (hx : 0 < β x) :
    ∀ᶠ q in 𝓝 ((0 : ℝ × ℝ), x), 0 ≤ q.1.1 * q.1.2 → q.1 ≠ 0 →
      f q.2 - (q.1.1 * β q.2 + q.1.2) = 0 → deriv f q.2 - q.1.1 * deriv β q.2 ≠ 0 := by
  set m := deriv (deriv f) x
  have hm : 0 < |m| := abs_pos.2 h₂
  have hd : HasDerivAt (deriv f) m x :=
    ((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp) x).hasDerivAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO.1 hd).def (half_pos hm))
  set B := |deriv β x| + 1
  have hB : 0 < B := by positivity
  have hlim : ∀ᶠ v in 𝓝 x, β x / 2 < β v ∧ |deriv β v| < B ∧ |v - x| < ε ∧
      |v - x| < β x / (16 * B) := by
    have hsub : Tendsto (fun v => |v - x|) (𝓝 x) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := x))).abs.tendsto x)
    exact (hβ.continuous.tendsto x).eventually_const_lt (half_lt_self hx) |>.and
      (((hβ.continuous_deriv (by simp)).abs.tendsto x).eventually_lt_const (by simp [B]) |>.and
        (hsub.eventually_lt_const hε |>.and (hsub.eventually_lt_const (by positivity))))
  rw [nhds_prod_eq]
  filter_upwards [hlim.prod_inr _] with q ⟨hb, hb', hqε, hqs⟩ hsign hne hzero hcrit
  obtain ⟨⟨u, w⟩, v⟩ := q
  simp only at *
  have hbound : ∀ r, |r - x| ≤ |v - x| →
      |deriv f r - m * (r - x)| ≤ |m| / 2 * |r - x| := fun r hr => by
    have := hball (show dist r x < ε by rw [Real.dist_eq]; exact hr.trans_lt hqε)
    simpa [h₁, mul_comm, Real.norm_eq_abs] using this
  -- the slope is comparable with the distance, the value at most its square
  have hlow : |m| / 2 * |v - x| ≤ |u| * B := by
    have := abs_sub_abs_le_abs_sub (m * (v - x)) (deriv f v)
    rw [abs_sub_comm, abs_mul] at this
    have h' := hbound v le_rfl
    have : |deriv f v| ≤ |u| * B := by
      rw [sub_eq_zero.1 hcrit, abs_mul]
      exact mul_le_mul_of_nonneg_left hb'.le (abs_nonneg u)
    linarith
  have hval : |f v| ≤ 2 * |m| * |v - x| * |v - x| := by
    have key : ∀ r ∈ uIcc x v, ‖deriv f r‖ ≤ 2 * |m| * |v - x| := fun r hr => by
      have hr' : |r - x| ≤ |v - x| := abs_sub_left_of_mem_uIcc hr
      have h' := hbound r hr'
      have := abs_sub_abs_le_abs_sub (deriv f r) (m * (r - x))
      rw [abs_mul] at this
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (r - x)]
    have := (convex_uIcc x v).norm_image_sub_le_of_norm_deriv_le
      (fun r _ => hf.differentiable (by simp) r) key left_mem_uIcc right_mem_uIcc
    simpa [h₀, Real.norm_eq_abs] using this
  have hqabs : |u * β v + w| = |u| * β v + |w| := by
    have hbv : 0 ≤ β v := (half_pos hx).le.trans hb.le
    rcases mul_nonneg_iff.1 hsign with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [abs_of_nonneg hu, abs_of_nonneg hw, abs_of_nonneg (by positivity)]
    · rw [abs_of_nonpos hu, abs_of_nonpos hw,
        abs_of_nonpos (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hbv])]
      ring
  rw [sub_eq_zero.1 hzero, hqabs] at hval
  have hu0 : u = 0 := by
    by_contra hu
    have hu' : 0 < |u| := abs_pos.2 hu
    have h3 : |u| * (β x / 2) ≤ 4 * B * |u| * |v - x| := by
      nlinarith [abs_nonneg (v - x), abs_nonneg w]
    have h4 : |v - x| * (16 * B) < β x := (lt_div_iff₀ (by positivity)).1 hqs
    nlinarith
  subst hu0
  have hv : |v - x| = 0 := by
    simp only [abs_zero, zero_mul] at hlow
    nlinarith [abs_nonneg (v - x)]
  simp only [hv, mul_zero, abs_zero, zero_mul, zero_add] at hval
  exact hne (Prod.ext rfl (abs_eq_zero.1 (le_antisymm hval (abs_nonneg w))))

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ} {σ t₀ z₀ : ℝ}
  {β : ℝ → ℝ}

/-- The slope of a lifted position. -/
theorem hasDerivAt_lifted (hβ : ContDiff ℝ ∞ β) (u w z : ℝ) :
    HasDerivAt (fun z => sideLine c σ t₀ z + u * β z + w) (σ / (4 * c) + u * deriv β z) z := by
  have h₁ : HasDerivAt (sideLine c σ t₀) (σ / (4 * c)) z := by
    unfold sideLine
    simpa [mul_one] using
      ((((hasDerivAt_id z).sub_const t₀).const_mul σ).div_const (4 * c))
  exact ((h₁.add (((hβ.differentiable (by simp) z).hasDerivAt).const_mul u)).add_const w)

/-- The gap of a lifted position, from the level. -/
theorem restGap_lifted (hc : c ≠ 0) (hσ : σ = 1 ∨ σ = -1) (u w : ℝ) (j : Fin n) (θ : ℝ) :
    restGap M (fun z => sideLine c σ t₀ z + u * β z + w) j θ =
      -σ / c * (level M c σ j θ - t₀) - (u * (4 * β (M j θ 0)) + 4 * w) := by
  simp only [restGap, sideLine, level]
  rcases hσ with rfl | rfl <;> field_simp <;> ring

/-- **Lifted positions are regular** near an event level all of whose special points lie over the
place of the bump. -/
theorem exists_regular_perturb (h : IsSweepRest L M i a b ρ c θ₁ θ₂) (hσ : σ = 1 ∨ σ = -1)
    (hturn : ∀ θ, θ = θ₁ ∨ θ = θ₂ → M i θ 0 = t₀ → z₀ = t₀)
    (hspecial : ∀ j θ, OffArc i a b j θ →
      (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) → level M c σ j θ = t₀ → M j θ 0 = z₀)
    (hβ : ContDiff ℝ ∞ β) (hβ₀ : 0 < β z₀) :
    ∃ δ > 0, ∀ u w, |u| < δ → |w| < δ → 0 ≤ u * w → (u, w) ≠ 0 →
      IsRegularSweep M i a b θ₁ θ₂ (fun z => sideLine c σ t₀ z + u * β z + w) := by
  have hc := h.pos.ne'
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hX : ∀ j, ContDiff ℝ ∞ fun θ => M j θ 0 := fun j =>
    contDiff_euclidean.1 (M.contMDiff j).contDiff 0
  -- the lift does not vanish at the place of the bump
  have hlift : ∀ u w : ℝ, 0 ≤ u * w → (u, w) ≠ 0 → u * β z₀ + w ≠ 0 := fun u w hs hne e => by
    rcases eq_or_ne u 0 with rfl | hu
    · exact hne (Prod.ext rfl (by simpa using e))
    · obtain rfl : w = -(u * β z₀) := by linarith
      nlinarith [mul_pos (mul_self_pos.2 hu) hβ₀]
  -- the turns
  have hturns : ∀ θ, θ = θ₁ ∨ θ = θ₂ → ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), 0 ≤ q.1 * q.2 → q ≠ 0 →
      sideLine c σ t₀ (M i θ 0) + q.1 * β (M i θ 0) + q.2 ≠ 0 := fun θ hθ => by
    by_cases e : M i θ 0 = t₀
    · refine .of_forall fun q hs hne => ?_
      obtain rfl := hturn θ hθ e
      simpa [e, sideLine] using hlift q.1 q.2 hs hne
    · have h0 : sideLine c σ t₀ (M i θ 0) + (0 : ℝ × ℝ).1 * β (M i θ 0) + (0 : ℝ × ℝ).2 ≠ 0 := by
        simp [sideLine, hc, hσ0, sub_eq_zero, e]
      filter_upwards [(Continuous.tendsto (by fun_prop : Continuous fun q : ℝ × ℝ =>
        sideLine c σ t₀ (M i θ 0) + q.1 * β (M i θ 0) + q.2) 0).eventually_ne h0] with q hq _ _
      exact hq
  -- the slope
  have hslope : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ z ∈ Icc (M i θ₂ 0) (M i θ₁ 0),
      σ / (4 * c) + q.1 * deriv β z ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun z _ => ?_
    have hcont : Continuous fun q : (ℝ × ℝ) × ℝ => σ / (4 * c) + q.1.1 * deriv β q.2 := by
      have := hβ.continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      fun_prop
    exact hcont.continuousAt.eventually_ne (by simp [hc, hσ0])
  -- the rest
  let f : Fin n → ℝ → ℝ := fun j θ => -σ / c * (level M c σ j θ - t₀)
  have hf : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    contDiff_const.mul ((contDiff_level M c σ j).sub contDiff_const)
  let β' : Fin n → ℝ → ℝ := fun j θ => 4 * β (M j θ 0)
  have hβ' : ∀ j, ContDiff ℝ ∞ (β' j) := fun j => contDiff_const.mul (hβ.comp (hX j))
  let good : Fin n → (ℝ × ℝ) × ℝ → Prop := fun j q => 0 ≤ q.1.1 * q.1.2 → q.1 ≠ 0 →
    f j q.2 - (q.1.1 * β' j q.2 + 4 * q.1.2) = 0 →
      deriv (f j) q.2 - q.1.1 * deriv (β' j) q.2 ≠ 0 ∧ ¬ IsDouble M (M j q.2)
  have hpoint : ∀ j θ, OffArc i a b j θ → ∀ᶠ q in 𝓝 ((0 : ℝ × ℝ), θ), good j q := by
    intro j θ hθ
    have hc₀ : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => f j q.2 - (q.1.1 * β' j q.2 + 4 * q.1.2))
        (0, θ) := by
      have := (hf j).continuous
      have := (hβ' j).continuous
      fun_prop
    have hc₁ : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => deriv (f j) q.2 - q.1.1 * deriv (β' j) q.2)
        (0, θ) := by
      have := (hf j).continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      have := (hβ' j).continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      fun_prop
    by_cases h0 : f j θ = 0
    swap
    · filter_upwards [hc₀.eventually_ne (by simpa using h0)] with q hq _ _ e
      exact absurd e hq
    have hlev : level M c σ j θ = t₀ := by
      simpa [f, hc, hσ0, sub_eq_zero] using h0
    have hf' : deriv (f j) θ = -σ / c * deriv (level M c σ j) θ := by
      simp only [f]
      rw [deriv_const_mul_field, deriv_sub_const]
    have hdbl : ∀ᶠ q in 𝓝 ((0 : ℝ × ℝ), θ),
        q.2 = θ ∨ ¬ IsDouble M (M j q.2) := by
      have := eventually_nhdsWithin_iff.1 (eventually_not_isDouble h.projection j θ)
      rw [nhds_prod_eq]
      filter_upwards [this.prod_inr _] with q hq
      exact or_iff_not_imp_left.2 hq
    by_cases hd : IsDouble M (M j θ)
    · have hne : deriv (f j) θ ≠ 0 := by
        rw [hf']
        exact mul_ne_zero (by simp [hc, hσ0]) (h.forward σ hσ j θ hθ hd).ne'
      filter_upwards [hc₁.eventually_ne (by simpa using hne), hdbl] with q hq hq' hs hn e
      refine ⟨hq, hq'.resolve_left fun eq => hlift q.1.1 q.1.2 hs hn ?_⟩
      have hz := hspecial j θ hθ (.inr hd) hlev
      simp only [eq, h0, β', hz] at e
      linarith
    have hnd : ∀ᶠ q in 𝓝 ((0 : ℝ × ℝ), θ), ¬ IsDouble M (M j q.2) := by
      filter_upwards [hdbl] with q hq
      exact hq.elim (fun e => e ▸ hd) id
    by_cases h1 : deriv (f j) θ = 0
    swap
    · filter_upwards [hc₁.eventually_ne (by simpa using h1), hnd] with q hq hq' _ _ _
      exact ⟨hq, hq'⟩
    have hcrit : deriv (level M c σ j) θ = 0 := by simpa [hf', hc, hσ0] using h1
    have h2 : deriv (deriv (f j)) θ ≠ 0 := by
      have e : deriv (f j) = fun v => -σ / c * deriv (level M c σ j) v := by
        funext v
        simp only [f]
        rw [deriv_const_mul_field, deriv_sub_const]
      rw [e, deriv_const_mul_field]
      exact mul_ne_zero (by simp [hc, hσ0]) (h.morse σ hσ j θ hθ hcrit)
    have hz := hspecial j θ hθ (.inl hcrit) hlev
    have hsimple := eventually_simple_zero (hf j) (hβ' j) h0 h1 h2 (by simp [β', hz, hβ₀])
    have htend : Tendsto (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, 4 * q.1.2), q.2))
        (𝓝 ((0 : ℝ × ℝ), θ)) (𝓝 ((0 : ℝ × ℝ), θ)) := by
      simpa [Prod.zero_eq_mk] using (Continuous.tendsto (by fun_prop :
        Continuous fun q : (ℝ × ℝ) × ℝ => ((q.1.1, 4 * q.1.2), q.2)) ((0 : ℝ × ℝ), θ))
    filter_upwards [htend.eventually hsimple, hnd] with q hq hq' hs hn e
    exact ⟨hq (by show (0 : ℝ) ≤ q.1.1 * (4 * q.1.2); linarith)
      (fun e' => hn (Prod.ext (congrArg Prod.fst e' :) (by
        simpa using congrArg Prod.snd e'))) e, hq'⟩
  let I : Fin n → Set ℝ := fun j =>
    if j = i then Icc b (a + 2 * Real.pi) else Icc 0 (2 * Real.pi)
  have hrest : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ j, ∀ θ ∈ I j, good j (q, θ) := by
    refine eventually_all.2 fun j => ?_
    refine IsCompact.eventually_forall_of_forall_eventually (P := fun q θ => good j (q, θ))
      (by simp only [I]; split_ifs <;> exact isCompact_Icc) fun θ hθ => hpoint j θ ?_
    by_cases e : j = i
    · exact .inr (by simpa [I, e] using hθ)
    · exact .inl e
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1
    ((hturns θ₁ (.inl rfl)).and ((hturns θ₂ (.inr rfl)).and (hslope.and hrest)))
  refine ⟨δ, hδ, fun u w hu hw hs hne => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := @hall (u, w) (by
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt hu hw)
  refine ⟨?_, h₁ hs hne, h₂ hs hne, fun z hz _ => ?_, fun j θ hoff he => ?_⟩
  · unfold sideLine
    fun_prop
  · rw [(hasDerivAt_lifted hβ u w z).deriv]
    exact h₃ z hz
  -- a representative in the compact set
  obtain ⟨θ', hθ', hM, k, rfl⟩ : ∃ θ' ∈ I j, M j θ' = M j θ ∧ ∃ k : ℤ,
      θ = θ' + k * (2 * Real.pi) := by
    by_cases e : j = i
    · exact ⟨θ, by simpa [I, e] using hoff.resolve_left (not_not.2 e), rfl, 0, by simp⟩
    refine ⟨toIcoMod Real.two_pi_pos 0 θ, ?_, ?_, toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
    · simpa [I, e] using Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos 0 θ)
    · rw [toIcoMod, zsmul_eq_mul]
      exact (M.periodic j).sub_int_mul_eq _
    · rw [toIcoMod, zsmul_eq_mul]
      ring
  have hgood := h₄ j θ' hθ' hs hne
  have hgap : ∀ v, restGap M (fun z => sideLine c σ t₀ z + u * β z + w) j v =
      f j v - (u * β' j v + 4 * w) := fun v => restGap_lifted hc hσ u w j v
  have hper : Function.Periodic (restGap M (fun z => sideLine c σ t₀ z + u * β z + w) j)
      (2 * Real.pi) := fun v => by simp only [restGap, M.periodic j v]
  rw [hper.int_mul k θ', hgap] at he
  refine ⟨?_, hM ▸ (hgood he).2⟩
  have hshift := congrArg (fun g => deriv g θ') (funext (hper.int_mul k))
  simp only [deriv_comp_add_const] at hshift
  rw [hshift, funext hgap, deriv_fun_sub ((hf j).differentiable (by simp) θ')
    (((hβ' j).differentiable (by simp) θ').const_mul u |>.add_const _), deriv_add_const,
    deriv_const_mul u ((hβ' j).differentiable (by simp) θ')]
  exact (hgood he).1

variable {N : ℕ} {k : Type} [CommRing k] {α P : Type*}

/-- **A straight piece of a family with regular projections** keeps standing marks and points. -/
theorem isCarriedBetween_of_regular_segment (hN : 2 ≤ N) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : V → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q) {p q : V}
    {A : α → Fin n × ℝ} {T : P → Fin n × ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q (p + s • (q - p)))) ∧
      (∀ e, IsDouble (Q (p + s • (q - p))) (Q (p + s • (q - p)) (A e).1 (A e).2)) ∧
      ∀ e, ¬ IsDouble (Q (p + s • (q - p))) (Q (p + s • (q - p)) (T e).1 (T e).2)) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q p = Q p) (rfl : Q q = Q q))
      A A T T := by
  have hQ' : Link.IsLinkFamily fun s : ℝ => Q (p + s • (q - p)) :=
    Link.IsLinkFamily.comp hQ (contDiff_const.add (contDiff_id.smul contDiff_const))
  have key := isCarriedBetween_of_regular (k := k) hN hQ' zero_le_one (fun u hu => (h u hu).1)
    (A := fun e => (A e).1) (μ := fun e _ => (A e).2) (fun e => continuousOn_const)
    (fun u hu => (h u hu).2.1) (C := fun e => (T e).1) (τ := fun e _ => (T e).2)
    (fun e => continuousOn_const) (fun u hu => (h u hu).2.2)
  have cast : ∀ {L₀ L₁ : Link (𝓡 3) Space n} (e₀ : Q (p + (0 : ℝ) • (q - p)) = L₀)
      (e₁ : Q (p + (1 : ℝ) • (q - p)) = L₁),
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ' e₀ e₁) A A T T := by
    intro L₀ L₁ e₀ e₁
    subst e₀ e₁
    exact key
  convert cast (by simp : Q (p + (0 : ℝ) • (q - p)) = Q p)
    (by simp : Q (p + (1 : ℝ) • (q - p)) = Q q) using 1
  refine Link.Isotopy.eq_of_toFun_eq (funext fun t => ?_)
  simp [Link.Isotopy.alongTo_apply]

/-- **A step across the bumped event gives the step across the level.** -/
theorem isCarriedBetween_of_bumped (hN : 2 ≤ N) (h : IsSweepRest L M i a b ρ c θ₁ θ₂)
    (hσ : σ = 1 ∨ σ = -1) (hturn : ∀ θ, θ = θ₁ ∨ θ = θ₂ → M i θ 0 = t₀ → z₀ = t₀)
    (hspecial : ∀ j θ, OffArc i a b j θ →
      (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) → level M c σ j θ = t₀ → M j θ 0 = z₀)
    (hβ : ContDiff ℝ ∞ β) (hβ₀ : 0 < β z₀) {Q : ℝ × ℝ → Link (𝓡 3) Space n}
    (hQ : Link.IsLinkFamily Q)
    (hQeq : ∀ v j θ, Q v j θ =
      sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + v.1 * β z + v.2) j θ)
    {A : α → Fin n × ℝ} {T : P → Fin n × ℝ} [Finite P]
    (hA : ∀ x, OffArc i a b (A x).1 (A x).2 ∧ IsDouble M (M (A x).1 (A x).2))
    (hT : ∀ p, OffArc i a b (T p).1 (T p).2 ∧ ¬ IsDouble M (M (T p).1 (T p).2) ∧
      restGap M (sideLine c σ t₀) (T p).1 (T p).2 ≠ 0)
    (hevent : ∀ᶠ η in 𝓝 (0 : ℝ), η ≠ 0 → IsCarriedBetween N k
      (Link.Isotopy.alongTo hQ (rfl : Q (-η, 0) = Q (-η, 0)) (rfl : Q (η, 0) = Q (η, 0)))
      A A T T) :
    ∃ δ > 0, ∀ t t', t₀ - δ < t → t < t₀ → t₀ < t' → t' < t₀ + δ →
      ∀ {Q₁ : ℝ → Link (𝓡 3) Space n} (hQ₁ : Link.IsLinkFamily Q₁),
        (∀ u j θ, Q₁ u j θ = sweptCurve M i ρ σ (sideLine c σ u) j θ) →
        IsCarriedBetween N k (Link.Isotopy.alongTo hQ₁ (rfl : Q₁ t = Q₁ t) (rfl : Q₁ t' = Q₁ t'))
          A A T T := by
  obtain ⟨δ₀, hδ₀, hreg⟩ := exists_regular_perturb h hσ hturn hspecial hβ hβ₀
  have hgap : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ p,
      restGap M (fun z => sideLine c σ t₀ z + v.1 * β z + v.2) (T p).1 (T p).2 ≠ 0 := by
    refine eventually_all.2 fun p => ?_
    refine ContinuousAt.eventually_ne (Continuous.continuousAt ?_) (by simpa using (hT p).2.2)
    unfold restGap
    fun_prop
  obtain ⟨δ₁, hδ₁, hgap⟩ := Metric.eventually_nhds_iff.1 hgap
  obtain ⟨δ₂, hδ₂, hevent⟩ := Metric.eventually_nhds_iff.1 hevent
  set δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  -- all that lies in the small square on the axes and beside the event is good
  have hgood : ∀ u w : ℝ, |u| < δ → |w| < δ → 0 ≤ u * w → (u, w) ≠ 0 →
      (∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q (u, w))) ∧
      (∀ e, IsDouble (Q (u, w)) (Q (u, w) (A e).1 (A e).2)) ∧
      ∀ e, ¬ IsDouble (Q (u, w)) (Q (u, w) (T e).1 (T e).2) := fun u w hu hw hs hne =>
    ⟨h.exists_projection (hQeq (u, w))
        (hreg u w (hu.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) hs hne),
      fun e => h.isDouble_swept (hQeq (u, w)) (hA e).1 (hA e).2,
      fun e => h.not_isDouble_swept (hQeq (u, w)) (hT e).1 (hT e).2.1
        (hgap (show dist (u, w) 0 < δ₁ by
          rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (max_lt hu hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))) e)⟩
  -- from a lifted position to a bumped one of the same sign
  have hside : ∀ w η : ℝ, |w| < δ → |η| < δ → 0 < w * η → ∀ p q : ℝ × ℝ,
      (p = (0, w) ∧ q = (η, 0) ∨ p = (η, 0) ∧ q = (0, w)) →
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q p = Q p) (rfl : Q q = Q q))
        A A T T := by
    intro w η hw hη hwη p q hpq
    refine isCarriedBetween_of_regular_segment hN hQ fun s hs => ?_
    obtain ⟨r, hr, e⟩ : ∃ r ∈ Icc (0 : ℝ) 1, p + s • (q - p) = (r * η, (1 - r) * w) := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨s, hs, by ext <;> simp; ring⟩
      · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by ext <;> simp; ring⟩
    rw [e]
    refine hgood _ _ ?_ ?_ ?_ ?_
    · rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg η) hr.2).trans_lt hη
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact (mul_le_of_le_one_left (abs_nonneg w) (by linarith [hr.1])).trans_lt hw
    · have := mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2)) hwη.le
      linarith
    · intro e0
      simp only [Prod.mk_eq_zero, mul_eq_zero, left_ne_zero_of_mul hwη.ne',
        right_ne_zero_of_mul hwη.ne', or_false] at e0
      linarith [e0.1, e0.2]
  -- across the event
  have hcross : ∀ w w' : ℝ, |w| < δ → |w'| < δ → w * w' < 0 → IsCarriedBetween N k
      (Link.Isotopy.alongTo hQ (rfl : Q (0, w) = Q (0, w)) (rfl : Q (0, w') = Q (0, w')))
        A A T T := by
    intro w w' hw hw' hww
    have hne : w' ≠ 0 := fun e => by simp [e] at hww
    set η := w' / 2
    have hη : |η| < δ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg w']
    have hη' : |-η| < δ := by rwa [abs_neg]
    have h₁ := hside w (-η) hw hη' (by simp only [η]; linarith) (0, w) (-η, 0) (.inl ⟨rfl, rfl⟩)
    have h₂ := @hevent η (by
      rw [Real.dist_eq, sub_zero]
      exact hη.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (by simpa [η] using hne)
    have h₃ := hside w' η hw' hη (by simp only [η]; linarith [mul_self_pos.2 hne])
      (η, 0) (0, w') (.inr ⟨rfl, rfl⟩)
    have hex : ∀ v : ℝ, |v| < δ → v ≠ 0 → ∃ (d : SameLink.Drawing (Q (v, 0)))
        (m : α → Fin d.diagram.numCrossings) (π : P → d.diagram.Piece),
        IsPlacedAt d m π A T := fun v hv hv0 => by
      obtain ⟨hD, hA', hT'⟩ := hgood v 0 hv (by simpa using hδ) (by simp) (by simp [hv0])
      exact exists_drawing_isPlacedAt hD hA' hT'
    exact (h₁.alongTo_trans hQ h₂ (hex (-η) hη' (by simp [η, hne]))).alongTo_trans hQ h₃
      (hex η hη (by simp [η, hne]))
  have hc := h.pos
  refine ⟨4 * c * δ, by positivity, fun t t' ht ht₀ ht₀' ht' Q₁ hQ₁ hQ₁eq => ?_⟩
  -- the line of another level is a lifted line
  let w : ℝ → ℝ := fun u => -σ * (u - t₀) / (4 * c)
  have hQw : ∀ u, Q (0, w u) = Q₁ u := fun u => Link.ext fun j θ => by
    rw [hQeq, hQ₁eq]
    congr 1
    funext z
    simp only [w, sideLine, zero_mul, add_zero]
    field_simp
    ring
  have habs : ∀ u, |u - t₀| < 4 * c * δ → |w u| < δ := fun u hu => by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * c),
      div_lt_iff₀ (by positivity)]
    rcases hσ with rfl | rfl <;> simpa [mul_comm δ] using hu
  have key := hcross (w t) (w t') (habs t (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    (habs t' (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)) (by
      rcases hσ with rfl | rfl <;>
      · simp only [w, div_mul_div_comm]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity))
  have cast : ∀ {L₀ L₁ : Link (𝓡 3) Space n} (e₀ : Q (0, w t) = L₀) (e₁ : Q (0, w t') = L₁),
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ e₀ e₁) A A T T := by
    intro L₀ L₁ e₀ e₁
    subst e₀ e₁
    exact key
  convert cast (hQw t) (hQw t') using 1
  refine Link.Isotopy.eq_of_toFun_eq (funext fun u => ?_)
  rw [Link.Isotopy.alongTo_apply, Link.Isotopy.alongTo_apply, ← hQw]
  congr 1
  ext <;> simp [w]
  field_simp
  ring

end FloerLinks.Sweep
