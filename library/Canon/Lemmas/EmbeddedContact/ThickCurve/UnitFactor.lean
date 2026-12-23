/-
Holomorphic functions of two variables with the same zeros along the second variable.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Functions with the same zeros

Two holomorphic functions of two variables that have the same zeros along the second variable, with
multiplicities, differ by a factor without zeros.

## Main result

* `EmbeddedContact.exists_eventuallyEq_mul_of_analyticOrderAt_eq`
-/

open Complex Filter Metric Set Topology

noncomputable section

namespace EmbeddedContact

/-- Two holomorphic functions of one variable with the same zeros differ by a factor without
zeros. -/
theorem exists_eq_mul_of_analyticOrderAt_eq {f g : ℂ → ℂ} {K : Set ℂ} (hf : AnalyticOnNhd ℂ f K)
    (hg : AnalyticOnNhd ℂ g K)
    (h : ∀ z ∈ K, analyticOrderAt f z = analyticOrderAt g z ∧ analyticOrderAt g z ≠ ⊤) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u K ∧ ∀ z ∈ K, u z ≠ 0 ∧ f z = u z * g z := by
  have hm : MeromorphicOn (f / g) K := fun z hz =>
    (hf z hz).meromorphicAt.div (hg z hz).meromorphicAt
  have h0 (z : ℂ) (hz : z ∈ K) : meromorphicOrderAt (toMeromorphicNFOn (f / g) K) z = 0 := by
    obtain ⟨h1, h2⟩ := h z hz
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
    rw [meromorphicOrderAt_toMeromorphicNFOn hm hz, meromorphicOrderAt_div (hf z hz).meromorphicAt
      (hg z hz).meromorphicAt, (hf z hz).meromorphicOrderAt_eq, (hg z hz).meromorphicOrderAt_eq, h1,
      ← hn]
    simp
  have hN (z : ℂ) (hz : z ∈ K) := meromorphicNFOn_toMeromorphicNFOn (f / g) K hz
  have ha : AnalyticOnNhd ℂ (toMeromorphicNFOn (f / g) K) K := fun z hz =>
    (hN z hz).meromorphicOrderAt_nonneg_iff_analyticAt.1 (h0 z hz).ge
  refine ⟨_, ha, fun z hz => ⟨(hN z hz).meromorphicOrderAt_eq_zero_iff.1 (h0 z hz), ?_⟩⟩
  refine (((hf z hz).frequently_eq_iff_eventually_eq ((ha z hz).mul (hg z hz))).1
    (Eventually.frequently ?_)).self_of_nhds
  have hg0 : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 :=
    (hg z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h1 => (h z hz).2 (analyticOrderAt_eq_top.2 h1)
  filter_upwards [hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hg0] with w h1 h2
  simp [h1, h2]

/-- Two holomorphic functions of two variables with the same zeros along the second variable differ
by a factor without zeros. -/
theorem exists_eventuallyEq_mul_of_analyticOrderAt_eq {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (h0 : ∃ᶠ w in 𝓝 p.2, g (p.1, w) ≠ 0)
    (h : ∀ᶠ x in 𝓝 p, analyticOrderAt (fun w => f (x.1, w)) x.2 =
      analyticOrderAt (fun w => g (x.1, w)) x.2) :
    ∃ u : ℂ × ℂ → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧ f =ᶠ[𝓝 p] u * g := by
  obtain ⟨ρ, hρ, hB⟩ := eventually_nhds_iff_ball.1
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and h))
  have hline {x w : ℂ} {k : ℂ × ℂ → ℂ} (hk : AnalyticAt ℂ k (x, w)) :
      AnalyticAt ℂ (fun w => k (x, w)) w := hk.comp₂ analyticAt_const analyticAt_id
  have hmem (x w : ℂ) : (x, w) ∈ ball p ρ ↔ dist x p.1 < ρ ∧ dist w p.2 < ρ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
  -- a circle on which the second function does not vanish
  obtain ⟨r, hr, hrg⟩ : ∃ r > 0, ∀ w ∈ closedBall p.2 r, dist w p.2 < ρ ∧
      (w ≠ p.2 → g (p.1, w) ≠ 0) := by
    have h1 := (hline (x := p.1) (w := p.2)
      hg).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        fun h2 => h0 (h2.mono fun w hw => not_not.2 hw)
    exact nhds_basis_closedBall.eventually_iff.1
      ((isOpen_ball.eventually_mem (mem_ball_self hρ)).and (eventually_nhdsWithin_iff.1 h1))
  set W : Set ((ℂ × ℂ) × ℂ) :=
    {z | ((z.1.1, z.2) ∈ ball p ρ ∧ g (z.1.1, z.2) ≠ 0) ∧ z.2 - z.1.2 ≠ 0}
  have hW : IsOpen W := by
    have h1 : IsOpen (ball p ρ ∩ g ⁻¹' {0}ᶜ) := ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hB x hx).2.1.continuousAt.continuousWithinAt) isOpen_ball isOpen_compl_singleton
    exact (h1.preimage (by fun_prop : Continuous fun z : (ℂ × ℂ) × ℂ => (z.1.1, z.2))).inter
      (isOpen_ne_fun (by fun_prop) (by fun_prop))
  set Φ : (ℂ × ℂ) × ℂ → ℂ := fun z => (z.2 - z.1.2)⁻¹ * (f (z.1.1, z.2) * (g (z.1.1, z.2))⁻¹)
  have hΦ : DifferentiableOn ℂ Φ W := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z : (ℂ × ℂ) × ℂ => f (z.1.1, z.2)) z :=
      (hB _ hz.1.1).1.differentiableAt.comp z (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun z : (ℂ × ℂ) × ℂ => g (z.1.1, z.2)) z :=
      (hB _ hz.1.1).2.1.differentiableAt.comp z (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun z : (ℂ × ℂ) × ℂ => (z.2 - z.1.2)⁻¹) z :=
      DifferentiableAt.fun_inv (by fun_prop) hz.2
    exact (h3.fun_mul (h1.fun_mul (h2.fun_inv hz.1.2))).differentiableWithinAt
  have hV : ∀ᶠ x : ℂ × ℂ in 𝓝 p, dist x.1 p.1 < ρ ∧ x.2 ∈ ball p.2 r ∧
      ∀ t ∈ sphere p.2 r, (x, t) ∈ W := by
    refine (continuous_fst.continuousAt.eventually_mem (ball_mem_nhds p.1 hρ)).and
      ((continuous_snd.continuousAt.eventually_mem (ball_mem_nhds p.2 hr)).and
        (StableMappingClass.Moduli.eventually_forall_sphere hW fun t ht => ?_))
    have h1 : t ≠ p.2 := ne_of_mem_sphere ht hr.ne'
    have h2 := hrg t (sphere_subset_closedBall ht)
    exact ⟨⟨(hmem _ _).2 ⟨by simpa using hρ, h2.1⟩, h2.2 h1⟩, sub_ne_zero.2 h1⟩
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 hV
  set u : ℂ × ℂ → ℂ := fun x => (2 * Real.pi * I)⁻¹ * ∮ t in C(p.2, r), Φ (x, t) with hu
  have hua : AnalyticOnNhd ℂ u V := by
    refine StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hVo fun x hx => ?_
    obtain ⟨L, hL, -⟩ := StableMappingClass.Moduli.hasFDerivAt_circleIntegral_param hW hΦ hr.le
      (hV x hx).2.2
    exact (hL.differentiableAt.const_mul _).differentiableWithinAt
  have key (x : ℂ × ℂ) (hx : x ∈ V) : u x ≠ 0 ∧ f x = u x * g x := by
    obtain ⟨h1, h2, h3⟩ := hV x hx
    have hxt (t : ℂ) (ht : t ∈ closedBall p.2 r) := hB (x.1, t) ((hmem _ _).2 ⟨h1, (hrg t ht).1⟩)
    have hf' : AnalyticOnNhd ℂ (fun t => f (x.1, t)) (closedBall p.2 r) :=
      fun t ht => hline (hxt t ht).1
    have hg' : AnalyticOnNhd ℂ (fun t => g (x.1, t)) (closedBall p.2 r) :=
      fun t ht => hline (hxt t ht).2.1
    have h4 (t : ℂ) (ht : t ∈ closedBall p.2 r) : analyticOrderAt (fun t => g (x.1, t)) t ≠ ⊤ := by
      have h5 : p.2 + r ∈ sphere p.2 r := by simp [abs_of_pos hr]
      exact fun h4 => (h3 _ h5).1.2 (hg'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall p.2 r).isPreconnected ht (analyticOrderAt_eq_top.1 h4)
          (sphere_subset_closedBall h5))
    obtain ⟨φ, hφ, hφf⟩ := exists_eq_mul_of_analyticOrderAt_eq hf' hg' fun t ht =>
      ⟨(hxt t ht).2.2, h4 t ht⟩
    suffices h5 : u x = φ x.2 from h5 ▸ hφf x.2 (ball_subset_closedBall h2)
    refine Eq.trans (congrArg ((2 * Real.pi * I)⁻¹ * ·)
      (circleIntegral.integral_congr hr.le fun t ht => ?_))
      ((hφ.differentiableOn.diffContOnCl_ball
        subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul h2)
    have h5 : f (x.1, t) * (g (x.1, t))⁻¹ = φ t := by
      rw [(hφf t (sphere_subset_closedBall ht)).2, mul_inv_cancel_right₀ (h3 t ht).1.2]
    exact congrArg ((t - x.2)⁻¹ * ·) h5
  exact ⟨u, hua p hpV, (key p hpV).1, eventually_of_mem (hVo.mem_nhds hpV) fun x hx => (key x hx).2⟩

end EmbeddedContact
