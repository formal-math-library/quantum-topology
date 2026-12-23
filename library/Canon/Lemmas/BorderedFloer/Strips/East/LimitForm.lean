/-
The limit of the exact forms of the surface projection, from its values on semicircles.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.LimitLog
import Canon.Lemmas.RiemannSurface.SectorLogarithmAnnulus
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Limit forms

Uniform convergence on a semicircle is all that the exact forms need to have a limit of their
kind.  On a half disc with punctures running to the centre the constant arguments converge up to
turns and the holomorphic parts uniformly on the disc, so the limit there is
`exp (i θ + γ log z + g)`.  On the annuli of a merging double sheet, whose inner radii tend to
zero, bounded symmetric functions converging on the outer circle converge on the punctured disc to
a function holomorphic across the centre, by the maximum principle for `z (G - G')`.

## Main results

* `BorderedFloer.Strips.East.exists_limit_form`: one sheet.
* `BorderedFloer.Strips.East.exists_limit_annulus`: the regular part on two merging sheets.
-/

open Set Filter Metric Complex SectorPuncture
open scoped ComplexConjugate Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

variable {ι : Type*} {l : Filter ι} {r R : ℝ}

/-- A continuous function without zeros on a semicircle has a continuous logarithm there. -/
theorem exists_log_semicircle {U : ℂ → ℂ} (hr : 0 < r)
    (hU : ContinuousOn U (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hne : ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, U z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, exp (L z) = U z := by
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  set T : Set ℂ := {t : ℂ | t.re ∈ Icc (0 : ℝ) π} ∩ {t | t.im = 0}
  set c : ℂ → ℂ := fun t => (r : ℂ) * exp ((t.re : ℂ) * I)
  have hcS : MapsTo c T S := fun t ht => by
    refine ⟨by simp [c, abs_of_pos hr], show (0 : ℝ) ≤ _ from ?_⟩
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.1 ht.1.2)
  have hT : Convex ℝ T := ((convex_Icc (0 : ℝ) π).linear_preimage reLm).inter
    (convex_hyperplane imLm.isLinear 0)
  obtain ⟨L, hL, hLe⟩ := exists_log_of_convex hT (U ∘ c) (hU.comp (by fun_prop) hcS)
    fun t ht => hne _ (hcS ht)
  set a : ℂ → ℂ := fun z => ((upperLog z).im : ℂ)
  have ha : ∀ z ∈ S, a z ∈ T ∧ c (a z) = z := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)
    have hm := upperLog_im_mem hz.2
    refine ⟨⟨by simpa [a] using hm, by simp [a]⟩, ?_⟩
    conv_rhs => rw [← exp_upperLog hz0, ← re_add_im (upperLog z), Complex.exp_add, upperLog_re,
      mem_sphere_zero_iff_norm.1 hz.1, ← ofReal_exp, Real.exp_log hr]
    simp [c, a]
  refine ⟨L ∘ a, hL.comp (fun z hz => ?_) fun z hz => (ha z hz).1, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)
    exact (continuous_ofReal.continuousAt.comp (continuous_im.continuousAt.comp
      (differentiableAt_upperLog hz.2 hz0).continuousAt)).continuousWithinAt
  · show exp (L (a z)) = U z
    rw [hLe _ (ha z hz).1, Function.comp_apply, (ha z hz).2]

/-- Symmetric functions converging on a semicircle converge on the circle. -/
theorem uniformCauchySeqOn_sphere {g : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (hs : ∀ᶠ n in l, ∀ z ∈ sphere (0 : ℂ) r, g n (conj z) = conj (g n z))
    (h : TendstoUniformlyOn g G l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    UniformCauchySeqOn g l (sphere (0 : ℂ) r) := by
  refine TendstoUniformlyOn.uniformCauchySeqOn
    (f := fun z => if 0 ≤ z.im then G z else conj (G (conj z))) ?_
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε, hs] with n hn hsn z hz
  by_cases h0 : 0 ≤ z.im
  · rw [if_pos h0]
    exact hn z ⟨hz, h0⟩
  · rw [if_neg h0]
    have h1 := hn (conj z) ⟨by simpa using hz, show (0 : ℝ) ≤ (conj z).im by
      rw [conj_im]; linarith [not_le.1 h0]⟩
    rwa [hsn z hz, dist_eq_norm, ← norm_conj, map_sub, conj_conj, ← dist_eq_norm] at h1

/-- **Symmetric holomorphic functions converging on a semicircle** have a symmetric holomorphic
limit on the disc, uniformly. -/
theorem exists_limit_disc [l.NeBot] {g : ι → ℂ → ℂ} {G : ℂ → ℂ} (hr : 0 < r) (hrR : r < R)
    (hg : ∀ᶠ n in l, DifferentiableOn ℂ (g n) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, g n (conj z) = conj (g n z))
    (h : TendstoUniformlyOn g G l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    ∃ g₀ : ℂ → ℂ, ContinuousOn g₀ (closedBall 0 r) ∧ DifferentiableOn ℂ g₀ (ball 0 r) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, g₀ (conj z) = conj (g₀ z)) ∧
      EqOn g₀ G (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      TendstoUniformlyOn g g₀ l (closedBall 0 r) := by
  have hin : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hS := uniformCauchySeqOn_sphere
    (hg.mono fun n hn z hz => hn.2 z (hin (sphere_subset_closedBall hz))) h
  have hU : UniformCauchySeqOn g l (closedBall (0 : ℂ) r) := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    filter_upwards [hS _ (Metric.dist_mem_uniformity (half_pos hε)), hg.prod_mk hg]
      with nm hnm ⟨h1, h2⟩ z hz
    refine hεu ?_
    rw [dist_eq_norm]
    refine (norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (((h1.1.sub h2.1).mono hin).diffContOnCl_ball subset_rfl) (C := ε / 2) (fun w hw => ?_)
      (by rwa [closure_ball _ hr.ne'])).trans_lt (by linarith)
    rw [frontier_ball _ hr.ne'] at hw
    have h1 := hnm w hw
    rw [dist_eq_norm] at h1
    exact h1.le
  have hlim : ∀ z ∈ closedBall (0 : ℂ) r, ∃ L, Tendsto (fun n => g n z) l (𝓝 L) := fun z hz =>
    cauchy_map_iff_exists_tendsto.1 (hU.cauchy_map hz)
  choose! g₀ hg₀ using hlim
  have hunif := hU.tendstoUniformlyOn_of_tendsto hg₀
  refine ⟨g₀, hunif.continuousOn (hg.mono fun n hn => hn.1.continuousOn.mono hin).frequently,
    ((hunif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).differentiableOn
      (hg.mono fun n hn => hn.1.mono (ball_subset_ball hrR.le)) isOpen_ball, fun z hz => ?_,
    fun z hz => tendsto_nhds_unique (hg₀ z (sphere_subset_closedBall hz.1)) (h.tendsto_at hz),
    hunif⟩
  refine tendsto_nhds_unique (hg₀ _ (by simpa using hz))
    (((continuous_conj.tendsto _).comp (hg₀ z hz)).congr' ?_)
  filter_upwards [hg] with n hn
  exact (hn.2 z (hin hz)).symm

/-- **The limit form of one sheet.** -/
theorem exists_limit_form [l.NeBot] {m : ℕ} {κ : Fin m → ℝ} {q : ι → Fin m → ℝ} {θ : ι → ℝ}
    {g : ι → ℂ → ℂ} {U : ℂ → ℂ} (hr : 0 < r) (hrR : r < R)
    (hq : ∀ j, Tendsto (fun n => q n j) l (𝓝 0))
    (hg : ∀ᶠ n in l, DifferentiableOn ℂ (g n) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, g n (conj z) = conj (g n z))
    (hU : ContinuousOn U (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hne : ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, U z ≠ 0)
    (hconv : TendstoUniformlyOn
      (fun n z => exp ((θ n : ℂ) * I + (∑ j, κ j * upperLog (z - q n j)) + g n z)) U l
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    ∃ (θ₀ : ℝ) (g₀ : ℂ → ℂ) (k : ι → ℤ), Tendsto (fun n => θ n - k n * (2 * π)) l (𝓝 θ₀) ∧
      ContinuousOn g₀ (closedBall 0 r) ∧ DifferentiableOn ℂ g₀ (ball 0 r) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, g₀ (conj z) = conj (g₀ z)) ∧
      TendstoUniformlyOn g g₀ l (closedBall 0 r) ∧
      ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im},
        U z = exp ((θ₀ : ℂ) * I + ((∑ j, κ j : ℝ) : ℂ) * upperLog z + g₀ z) := by
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  obtain ⟨hSc, hSp⟩ := isCompact_isPreconnected_semicircle hr.le
  obtain ⟨L, hL, hLe⟩ := exists_log_semicircle hr hU hne
  obtain ⟨k, hk⟩ := exists_tendsto_log hSc hSp
    (eventually_continuousOn_form hr hrR hq (hg.mono fun n hn => hn.1)) hL
    (hconv.congr_right fun z hz => (hLe z hz).symm)
  set P : ℂ → ℂ := fun z => L z - ((∑ j, κ j : ℝ) : ℂ) * upperLog z
  have hA : TendstoUniformlyOn (fun n z => ((θ n - k n * (2 * π) : ℝ) : ℂ) * I + g n z) P l S := by
    have h1 := hk.sub (tendstoUniformlyOn_sum_upperLog (κ := κ) hr hq)
    refine h1.congr (Eventually.of_forall fun n z _ => ?_)
    simp only [Pi.sub_apply]
    push_cast
    ring
  -- the constant arguments, at the point `r` of the axis
  have hrS : (r : ℂ) ∈ S := ⟨by simp [abs_of_pos hr], show (0 : ℝ) ≤ (r : ℂ).im by simp⟩
  have hθ : Tendsto (fun n => θ n - k n * (2 * π)) l (𝓝 (P r).im) := by
    refine ((continuous_im.tendsto _).comp (hA.tendsto_at hrS)).congr' ?_
    filter_upwards [hg] with n hn
    simp [im_eq_zero_of_conj hn.2 (show |r| < R by rwa [abs_of_pos hr])]
  set θ₀ := (P r).im
  have hgt : TendstoUniformlyOn g (fun z => P z - (θ₀ : ℂ) * I) l S := by
    have h1 := hA.sub ((((continuous_ofReal.tendsto θ₀).comp hθ).mul_const I)
      |>.tendstoUniformlyOn_const S)
    refine h1.congr (Eventually.of_forall fun n z _ => ?_)
    simp
  obtain ⟨g₀, hc, hd, hs, heq, hunif⟩ := exists_limit_disc hr hrR hg hgt
  refine ⟨θ₀, g₀, k, hθ, hc, hd, hs, hunif, fun z hz => ?_⟩
  rw [← hLe z hz, heq hz]
  simp only [P]
  ring_nf

/-- **The limit of the regular parts of two merging sheets.** -/
theorem exists_limit_annulus [l.NeBot] {G : ι → ℂ → ℂ} {L : ℂ → ℂ} {ρ ρ' : ι → ℝ} {C : ℝ}
    (hr : 0 < r) (hrR : r < R) (hρ : ∀ᶠ n in l, ρ n < ρ' n) (hρ' : Tendsto ρ' l (𝓝 0))
    (hρ0 : ∀ᶠ n in l, 0 ≤ ρ n)
    (hG : ∀ᶠ n in l, DifferentiableOn ℂ (G n) (annulus (ρ n) R) ∧
      ∀ z ∈ annulus (ρ n) R, G n (conj z) = conj (G n z))
    (hC : ∀ᶠ n in l, ∀ z ∈ sphere (0 : ℂ) (ρ' n), ‖G n z‖ ≤ C)
    (h : TendstoUniformlyOn G L l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    ∃ g₀ : ℂ → ℂ, ContinuousOn g₀ (closedBall 0 r) ∧ DifferentiableOn ℂ g₀ (ball 0 r) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, g₀ (conj z) = conj (g₀ z)) ∧
      EqOn g₀ L (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      ∀ δ > 0, TendstoUniformlyOn G g₀ l {z | δ ≤ ‖z‖ ∧ ‖z‖ ≤ r} := by
  set A : ℝ → Set ℂ := fun δ => {z | δ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
  set C' := max C 0
  have hev : ∀ δ > 0, ∀ᶠ n in l, 0 ≤ ρ n ∧ ρ n < ρ' n ∧ ρ' n < δ ∧ ρ' n < r ∧
      (DifferentiableOn ℂ (G n) (annulus (ρ n) R) ∧
        ∀ z ∈ annulus (ρ n) R, G n (conj z) = conj (G n z)) ∧
      ∀ z ∈ sphere (0 : ℂ) (ρ' n), ‖G n z‖ ≤ C' := fun δ hδ => by
    filter_upwards [hρ0, hρ, hρ'.eventually (gt_mem_nhds hδ), hρ'.eventually (gt_mem_nhds hr), hG,
      hC] with n h0 h1 h2 h3 h4 h5
    exact ⟨h0, h1, h2, h3, h4, fun z hz => (h5 z hz).trans (le_max_left _ _)⟩
  have hS := uniformCauchySeqOn_sphere (hG.and (hρ.and (hρ'.eventually (gt_mem_nhds hr))) |>.mono
    fun n ⟨hn, hn1, hn2⟩ z hz => hn.2 z (by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨by rw [hz]; linarith, by rwa [hz]⟩)) h
  -- the maximum principle for `F` on an annulus
  have hmax : ∀ (F : ℂ → ℂ) (a : ℝ), 0 < a → a < r → ContinuousOn F (A a) →
      DifferentiableOn ℂ F (annulus a r) → ∀ M, (∀ z, ‖z‖ = a ∨ ‖z‖ = r → ‖F z‖ ≤ M) →
      ∀ z ∈ A a, ‖F z‖ ≤ M := by
    intro F a ha har hFc hFd M hM z hz
    have hcl : closure (annulus a r) ⊆ A a := closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    rcases hz.1.eq_or_lt with h1 | h1
    · exact hM z (Or.inl h1.symm)
    rcases hz.2.eq_or_lt with h2 | h2
    · exact hM z (Or.inr h2)
    refine norm_le_of_forall_mem_frontier_norm_le ((isBounded_ball (x := (0 : ℂ)) (r := r)).subset
      fun w hw => mem_ball_zero_iff.2 hw.2) ⟨hFd, hFc.mono hcl⟩ (fun w hw => ?_)
      (subset_closure ⟨h1, h2⟩)
    rw [frontier, (isOpen_annulus a r).interior_eq] at hw
    obtain ⟨hw1, hw2⟩ := hcl hw.1
    rcases hw1.eq_or_lt with h | h
    · exact hM w (Or.inl h.symm)
    rcases hw2.eq_or_lt with h' | h'
    · exact hM w (Or.inr h')
    exact absurd ⟨h, h'⟩ hw.2
  have hsub : ∀ n a, ρ n < a → A a ⊆ annulus (ρ n) R := fun n a ha z hz =>
    ⟨ha.trans_le hz.1, hz.2.trans_lt hrR⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ n in l, ∀ z ∈ sphere (0 : ℂ) r, ‖G n z‖ ≤ M := by
    obtain ⟨n₀, hn₀⟩ := (hS _ (Metric.dist_mem_uniformity one_pos)).curry.and
      (hev r hr) |>.exists
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
      (hn₀.2.2.2.2.2.1.1.continuousOn.mono fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        exact ⟨by rw [hz]; linarith [hn₀.2.2.1, hn₀.2.2.2.1], by rwa [hz]⟩)
    refine ⟨B + 1, hn₀.1.mono fun n hn z hz => ?_⟩
    have h1 := hn z hz
    simp only [mem_ofPred_eq, dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (G n z) (G n₀ z), hB z hz, norm_sub_rev (G n₀ z) (G n z)]
  set D := max C' M
  have hbd : ∀ᶠ n in l, ∀ z, ρ' n ≤ ‖z‖ → ‖z‖ ≤ r → ‖G n z‖ ≤ D := by
    filter_upwards [hev r hr, hM] with n ⟨h0, h1, h2, _, ⟨hd, _⟩, hb⟩ hn z hz1 hz2
    have hpos : 0 < ρ' n := h0.trans_lt h1
    refine hmax (G n) _ hpos h2 (hd.continuousOn.mono (hsub n _ h1))
      (hd.mono fun w hw => ⟨h1.trans hw.1, hw.2.trans hrR⟩) D (fun w hw => ?_) z ⟨hz1, hz2⟩
    rcases hw with hw | hw
    · exact (hb w (mem_sphere_zero_iff_norm.2 hw)).trans (le_max_left _ _)
    · exact (hn w (mem_sphere_zero_iff_norm.2 hw)).trans (le_max_right _ _)
  have hU : ∀ δ > 0, UniformCauchySeqOn G l (A δ) := by
    intro δ hδ u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    set η := min (ε * δ / (4 * (|D| + 1))) δ
    have hη : 0 < η := by positivity
    have hη' : ε * δ / (2 * r) > 0 := by positivity
    filter_upwards [hS _ (Metric.dist_mem_uniformity hη'),
      ((hev η hη).and hbd).prod_mk ((hev η hη).and hbd)]
      with nm hnm ⟨⟨⟨a0, a1, a2, a3, a4, _⟩, ab⟩, ⟨b0, b1, b2, b3, b4, _⟩, bb⟩ z hz
    refine hεu ?_
    set a := max (ρ' nm.1) (ρ' nm.2)
    have ha : 0 < a := (a0.trans_lt a1).trans_le (le_max_left _ _)
    have haη : a < η := max_lt a2 b2
    have haz : a ≤ ‖z‖ := (haη.le.trans (min_le_right _ _)).trans hz.1
    have s1 := hsub nm.1 a (a1.trans_le (le_max_left _ _))
    have s2 := hsub nm.2 a (b1.trans_le (le_max_right _ _))
    have key := hmax (fun w => w * (G nm.1 w - G nm.2 w)) a ha (max_lt a3 b3)
      (continuousOn_id.mul ((a4.1.continuousOn.mono s1).sub (b4.1.continuousOn.mono s2)))
      (differentiableOn_id.mul ((a4.1.mono fun w hw => s1 ⟨hw.1.le, hw.2.le⟩).sub
        (b4.1.mono fun w hw => s2 ⟨hw.1.le, hw.2.le⟩))) (ε * δ / 2) (fun w hw => ?_) z
      ⟨haz, hz.2⟩
    · rw [norm_mul] at key
      rw [dist_eq_norm]
      by_contra hlt
      have := mul_le_mul hz.1 (not_lt.1 hlt) hε.le (norm_nonneg z)
      nlinarith [mul_pos hε hδ]
    · rw [norm_mul]
      rcases hw with hw | hw
      · have h1 := ab w (by rw [hw]; exact le_max_left _ _) (by rw [hw]; linarith [max_lt a3 b3])
        have h2 := bb w (by rw [hw]; exact le_max_right _ _) (by rw [hw]; linarith [max_lt a3 b3])
        rw [hw]
        calc a * ‖G nm.1 w - G nm.2 w‖ ≤ η * (2 * (|D| + 1)) :=
              mul_le_mul haη.le ((norm_sub_le _ _).trans (by linarith [le_abs_self D]))
                (norm_nonneg _) hη.le
          _ ≤ ε * δ / (4 * (|D| + 1)) * (2 * (|D| + 1)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = ε * δ / 2 := by field_simp; ring
      · have h1 := hnm w (mem_sphere_zero_iff_norm.2 hw)
        rw [dist_eq_norm] at h1
        rw [hw]
        calc r * ‖G nm.1 w - G nm.2 w‖ ≤ r * (ε * δ / (2 * r)) :=
              mul_le_mul_of_nonneg_left h1.le hr.le
          _ = ε * δ / 2 := by field_simp
  have hlim : ∀ z ∈ closedBall (0 : ℂ) r \ {0}, ∃ L, Tendsto (fun n => G n z) l (𝓝 L) :=
    fun z hz => cauchy_map_iff_exists_tendsto.1 ((hU ‖z‖ (norm_pos_iff.2 hz.2)).cauchy_map
      ⟨le_rfl, mem_closedBall_zero_iff.1 hz.1⟩)
  choose! f hf using hlim
  have hne : ∀ δ > 0, ∀ z ∈ A δ, z ∈ closedBall (0 : ℂ) r \ {0} := fun δ hδ z hz =>
    ⟨mem_closedBall_zero_iff.2 hz.2, norm_pos_iff.1 (hδ.trans_le hz.1)⟩
  have hunif : ∀ δ > 0, TendstoUniformlyOn G f l (A δ) := fun δ hδ =>
    (hU δ hδ).tendstoUniformlyOn_of_tendsto fun z hz => hf z (hne δ hδ z hz)
  have hfc : ContinuousOn f (closedBall 0 r \ {0}) := by
    intro z hz
    have hpos : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.2 hz.2)
    have h1 := (hunif _ hpos).continuousOn ((hev _ hpos).mono fun n hn =>
      hn.2.2.2.2.1.1.continuousOn.mono (hsub n _ (hn.2.1.trans hn.2.2.1))).frequently
    refine (h1 z ⟨by linarith, mem_closedBall_zero_iff.1 hz.1⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (show ‖z‖ / 2 < ‖z‖ by linarith))] with w hw hw'
    exact ⟨(show ‖z‖ / 2 < ‖w‖ from hw').le, mem_closedBall_zero_iff.1 hw.1⟩
  have hfd : DifferentiableOn ℂ f (ball 0 r \ {0}) := by
    intro z hz
    have hpos : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.2 hz.2)
    have ho : IsOpen (annulus (‖z‖ / 2) r) := isOpen_annulus _ _
    refine ((((hunif _ hpos).mono fun w hw => ⟨hw.1.le, hw.2.le⟩).tendstoLocallyUniformlyOn
      ).differentiableOn ((hev _ hpos).mono fun n hn => hn.2.2.2.2.1.1.mono fun w hw =>
        ⟨(hn.2.1.trans hn.2.2.1).trans hw.1, hw.2.trans hrR⟩) ho).differentiableAt
      (ho.mem_nhds ⟨by linarith, mem_ball_zero_iff.1 hz.1⟩) |>.differentiableWithinAt
  have hbdd : BddAbove (norm ∘ f '' (ball (0 : ℂ) r \ {0})) := by
    refine ⟨D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine le_of_tendsto ((continuous_norm.tendsto _).comp
      (hf z ⟨ball_subset_closedBall hz.1, hz.2⟩)) ?_
    filter_upwards [hbd, hev ‖z‖ (norm_pos_iff.2 hz.2)] with n hn hn'
    exact hn z hn'.2.2.1.le (mem_ball_zero_iff.1 hz.1).le
  set g₀ : ℂ → ℂ := Function.update f 0 (limUnder (𝓝[≠] 0) f)
  have hd : DifferentiableOn ℂ g₀ (ball 0 r) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr) hfd hbdd
  have heq : ∀ {z}, z ≠ 0 → g₀ z = f z := fun hz => Function.update_of_ne hz _ _
  refine ⟨g₀, fun z hz => ?_, hd, fun z hz => ?_, fun z hz => ?_, fun δ hδ =>
    (hunif δ hδ).congr_right fun z hz => (heq (hne δ hδ z hz).2).symm⟩
  · rcases eq_or_ne z 0 with rfl | h0
    · exact (hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt.continuousWithinAt
    refine ((hfc z ⟨hz, h0⟩).congr (fun w hw => heq hw.2) (heq h0)).mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0))
  · rcases eq_or_ne z 0 with rfl | h0
    · rw [map_zero]
      have hcont := (hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt
      have h1 : Tendsto (fun w => g₀ (conj w)) (𝓝[≠] (0 : ℂ)) (𝓝 (g₀ 0)) :=
        (hcont.tendsto.comp (by simpa using continuous_conj.tendsto (0 : ℂ))).mono_left
          nhdsWithin_le_nhds
      refine tendsto_nhds_unique h1
        (((continuous_conj.tendsto _).comp (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
        with w hw hwr
      show conj (g₀ w) = g₀ (conj w)
      rw [heq (show conj w ≠ 0 by simpa using hw), heq (show w ≠ 0 from hw)]
      have hwc : w ∈ closedBall (0 : ℂ) r \ {0} := ⟨ball_subset_closedBall hwr, hw⟩
      refine tendsto_nhds_unique ((continuous_conj.tendsto _).comp (hf w hwc))
        ((hf (conj w) ⟨by simpa using hwc.1, by simpa using hwc.2⟩).congr' ?_)
      filter_upwards [hev ‖w‖ (norm_pos_iff.2 hw)] with n hn
      exact hn.2.2.2.2.1.2 w (hsub n _ (hn.2.1.trans hn.2.2.1)
        ⟨le_rfl, mem_closedBall_zero_iff.1 hwc.1⟩)
    · rw [heq h0, heq (by simpa using h0)]
      refine tendsto_nhds_unique (hf (conj z) ⟨by simpa using hz, by simpa using h0⟩)
        (((continuous_conj.tendsto _).comp (hf z ⟨hz, h0⟩)).congr' ?_)
      filter_upwards [hev ‖z‖ (norm_pos_iff.2 h0)] with n hn
      exact (hn.2.2.2.2.1.2 z (hsub n _ (hn.2.1.trans hn.2.2.1)
        ⟨le_rfl, mem_closedBall_zero_iff.1 hz⟩)).symm
  · have h0 : z ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)
    rw [heq h0]
    exact tendsto_nhds_unique (hf z ⟨sphere_subset_closedBall hz.1, h0⟩) (h.tendsto_at hz)

end BorderedFloer.Strips.East
