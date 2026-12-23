/-
Limits of thick curves in a symplectisation near a point.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.FibredBox
import Canon.Lemmas.EmbeddedContact.ManyValued.FibredCoordinates
import Canon.Lemmas.EmbeddedContact.ManyValued.GraphLimit
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitSet

/-!
# Thick curves tend to graphs

Near each point of a symplectisation there are coordinates in which the planes `{x} × ℂ` are complex
lines and the limit set of thick curves does not meet the boundary of a bidisc. There a subsequence
of the curves tends to the graph of a holomorphic function with several values.

## Main results

* `EmbeddedContact.IsThickAt.exists_isGraphBox`: these coordinates and this function.
-/

open scoped Manifold ContDiff Topology
open Complex MeasureTheory Set Filter Metric FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- A vertical disc in new coordinates, and integrals over it. -/
theorem exists_contDiff_vertical {Ψ : ℂ × ℂ → ℂ × ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΨ : ContDiffOn ℝ ∞ Ψ V) {x w : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → (x, w + s * z) ∈ V) : ∃ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D ∧
      (∀ z, ∃ p ∈ V, Ψ p = D z) ∧ (∀ z, ‖z‖ ≤ 1 → D z = Ψ (x, w + s * z)) ∧
        ∀ τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ,
          ∫ z in ball w s, (τ (Ψ (x, z))).compContinuousLinearMap (fderiv ℝ Ψ (x, z))
              ![(0, 1), (0, I)] =
            ∫ z in ball 0 1, τ (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] := by
  set L : ℂ →L[ℝ] ℂ × ℂ := s • ContinuousLinearMap.inr ℝ ℂ ℂ with hL
  have hp (z : ℂ) : (x, w) + L z = (x, w + s * z) := by
    rw [show L z = s • ((0 : ℂ), z) from rfl]
    simp
  have hc : Continuous fun z => (x, w) + L z := by fun_prop
  have h' (z : ℂ) (hz : ‖z‖ ≤ 1) : (x, w) + L z ∈ V := hp z ▸ h z hz
  obtain ⟨g, hg, hgV, hg1⟩ := exists_contDiff_eventuallyEq_id (hV.preimage hc) fun z hz =>
    h' z (mem_closedBall_zero_iff.1 hz)
  have h2 (z : ℂ) (hz : ‖z‖ ≤ 1) : (fun z => Ψ ((x, w) + L (g z))) =ᶠ[𝓝 z]
      fun z => Ψ ((x, w) + L z) := (hg1 z hz).mono fun v hv => by simp only [hv, id]
  refine ⟨fun z => Ψ ((x, w) + L (g z)), contDiffOn_univ.1 (hΨ.comp
    (contDiff_const.add (L.contDiff.comp hg)).contDiffOn fun z _ => hgV z), fun z =>
      ⟨_, hgV z, rfl⟩, fun z hz => (h2 z hz).eq_of_nhds.trans (congrArg Ψ (hp z)), fun τ => ?_⟩
  refine (setIntegral_vertical (fun p => (τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)) x w
    hs).trans (setIntegral_congr_fun measurableSet_ball fun z hz => ?_)
  have hz1 := (mem_ball_zero_iff.1 hz).le
  have h3 : fderiv ℝ (fun z => Ψ ((x, w) + L (g z))) z = fderiv ℝ Ψ ((x, w) + L z) ∘L L :=
    (h2 z hz1).fderiv_eq.trans (((hΨ.contDiffAt (hV.mem_nhds (h' z hz1))).differentiableAt
      (by simp)).hasFDerivAt.comp z (L.hasFDerivAt.const_add _)).fderiv
  simp only [h3, (h2 z hz1).eq_of_nhds]
  refine congrArg (τ _) (funext fun i => ?_)
  fin_cases i <;> rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}

/-- **Thick curves tend to graphs** near each point, for a subsequence. -/
theorem IsThickAt.exists_isGraphBox {x : ℝ × M} (h : IsThickAt X Z c 0 x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (R : ℝ) (Φ : ℂ × ℂ → ℝ × M)
      (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (N : ℕ) (y : ℂ → Fin N → ℂ), Φ 0 = x ∧
        IsGraphBox X (Z ∘ ψ) (c ∘ ψ) R Φ J y := by
  obtain ⟨K, ε, Φ₀, J₀, J', Z', τ, hB, hx, hJ0, hε, hε0, hJ, hn⟩ := h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hn
  have hn₁ (n : ℕ) := hn₀ (n + n₀) (Nat.le_add_left _ _)
  have hra (p : ℝ × M) : raise 0 p = p := Prod.ext (add_zero _) rfl
  simp only [Pi.zero_apply, hra] at hn₁
  have hadd : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  -- the limit set
  obtain ⟨ψ₁, C, hψ₁, hC⟩ := exists_limitSet_subset_biUnion (fun n => hε (n + n₀)) (hε0.comp hadd)
    (fun n => (hn₁ n).1) (fun n => (hn₁ n).2.2.1) fun n => (hn₁ n).2.2.2.1
  have hsq (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 1) (u : ℂ × ℂ) : J₀ p (J₀ p u) = -u := by
    have h1 : Tendsto (fun n => J' n p) atTop (𝓝 (J₀ p)) := hJ.tendsto_at hp
    have h2 {v : ℕ → ℂ × ℂ} {w : ℂ × ℂ} (hv : Tendsto v atTop (𝓝 w)) :
        Tendsto (fun n => J' n p (v n)) atTop (𝓝 (J₀ p w)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (J₀ p, w)).comp (h1.prodMk_nhds hv)
    refine tendsto_nhds_unique (h2 (h2 tendsto_const_nhds)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact ((hn₀ n hn).1.apply_apply p hp u).symm
  obtain ⟨R, Ψ, J₁, hR, hΨ0, hΨ, hi, hJ₁, hJ₁', hbox⟩ := exists_fibredBox hB.contDiffOn hsq hJ0
    ((isClosed_limitSet _).inter isClosed_closedBall) one_half_pos
    fun s hs hs1 => (hC s hs hs1).imp fun S hS => ⟨hS.1, inter_subset_left.trans hS.2⟩
  -- the integrals over discs are integers
  have hint (n : ℕ) (D : ℂ → ℂ × ℂ) (hD : ContDiff ℝ ∞ D)
      (hm : MapsTo D (closedBall 0 1) (ball 0 1)) (hZ : ∀ z, ‖z‖ = 1 → D z ∉ Z' (n + n₀)) :
      ∃ m : ℤ, ∫ z in ball 0 1, τ (n + n₀) (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m := by
    obtain ⟨g, hg, hgW, hg1⟩ := exists_contDiff_eventuallyEq_id
      (isOpen_ball.preimage hD.continuous) hm
    refine ⟨_, ((hn₁ n).2.2.2.2 D hD hm (fun z => Φ₀ (D (g z))) ?_ (fun z hz => ?_) hZ).symm⟩
    · exact contMDiffOn_univ.1 (hB.contMDiffOn.comp (hD.comp hg).contMDiff.contMDiffOn
        fun z _ => hgW z)
    · exact congrArg (fun w => Φ₀ (D w)) (hg1 z (mem_closedBall_zero_iff.1 hz)).eq_of_nhds
  -- points off the limit set
  have hfar (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R) (h1 : 1 ≤ ‖p.2‖) :
      ∃ U ∈ 𝓝 (Ψ p), ∀ᶠ n in atTop, ¬(U ∩ Z' (ψ₁ n + n₀)).Nonempty := by
    have h2 : Ψ p ∉ limitSet ((fun n => Z' (n + n₀)) ∘ ψ₁) := fun h2 => (hbox p hp).2.2.2.2.2 h1
      ⟨h2, mem_closedBall_zero_iff.2 (hbox p hp).1.le⟩
    simpa [limitSet] using h2
  have hψ₀ := hadd.comp hψ₁.tendsto_atTop
  obtain ⟨φ₁, K₁, R₁, N, hφ₁, hR₁, hR₁', hseq⟩ := exists_isThickSequence_comp (K := K) hR hΨ hi hJ₁
    hJ₁' (fun p hp => ⟨(hbox p hp).1.trans (by norm_num), (hbox p hp).2.1, (hbox p hp).2.2.1,
      (hbox p hp).2.2.2.1, (hbox p hp).2.2.2.2.1, hfar p hp⟩) (fun n => hε (ψ₁ n + n₀))
    (hε0.comp hψ₀) (fun u hu => hψ₀.eventually (hJ u hu)) fun n => ⟨(hn₁ (ψ₁ n)).1,
      (hn₁ (ψ₁ n)).2.2.1, (hn₁ (ψ₁ n)).2.2.2.1, hint (ψ₁ n)⟩
  obtain ⟨φ₂, K₂, g, a, b, y, y', hφ₂, hmv, hab, hT⟩ := hseq.exists_isManyValued
  have hsub : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R₁ ⊆ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R :=
    prod_mono (ball_subset_ball (by norm_num)) (ball_subset_ball hR₁'.le)
  refine ⟨fun n => ψ₁ (φ₁ (φ₂ n)) + n₀, fun i j hij => Nat.add_lt_add_right
    (hψ₁ (hφ₁ (hφ₂ hij))) _, R₁, Φ₀ ∘ Ψ, J₁, N, y, by rw [Function.comp_apply, hΨ0, hx], ?_⟩
  have hθ : Tendsto (fun n => φ₁ (φ₂ n)) atTop atTop := hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop
  have hlt (x : ℂ) (hx : ‖x‖ < 1) (i : Fin N) : ‖y x i‖ < 1 := by
    by_contra h1
    have hp : (x, y x i) ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R := ⟨mem_ball_zero_iff.2 (by linarith),
      mem_ball_zero_iff.2 ((hT.norm_le_one x i).trans_lt hR)⟩
    obtain ⟨U, hU, hUn⟩ := hfar _ hp (not_lt.1 h1)
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 ((hΨ.contDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).continuousAt hU)
    obtain ⟨n, h2, h3⟩ := ((hθ.eventually hUn).and (hT.exists_mem δ hδ)).exists
    obtain ⟨q, hq, hqδ⟩ := h3 x i hx
    exact h2 ⟨Ψ q, hδU (mem_ball_iff_norm.2 hqδ), hq⟩
  exact {
    one_lt := hR₁
    isBox := hB.comp isOpen_ball (isOpen_ball.prod isOpen_ball) (hΨ.mono hsub) (hi.mono hsub)
      (fun p hp => mem_ball_zero_iff.2 ((hbox p (hsub hp)).1.trans (by norm_num)))
      (fun p hp => (hbox p (hsub hp)).2.1.injective) (hJ₁.mono hsub)
      fun p hp => (hbox p (hsub hp)).2.2.2.2.1
    apply_vertical := fun p hp => (hbox p (hsub hp)).2.2.1
    exists_isNearlyStandard := ⟨1, hJ₁'.mono hsub⟩
    exists_isManyValued := ⟨K₂, g, a, b, y', hmv, fun x z v hx hz => hab x z v hx hz.le⟩
    norm_lt_one := hlt
    exists_norm_sub_lt := fun δ hδ => (hT.exists_norm_sub_lt δ hδ).mono fun n hn p hp hpZ =>
      hn p ((hn₁ _).2.1 (Ψ p) (mem_ball_zero_iff.2 ((hbox p (hsub hp)).1.trans (by norm_num))) hpZ)
        (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2)
    eventually_eq := fun x w s hx hs hs' hy D hD hDz => by
      have hV : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R₁) := isOpen_ball.prod isOpen_ball
      have h1 (z : ℂ) (hz : ‖z‖ ≤ 1) : (x, w + s * z) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R₁ := by
        refine ⟨mem_ball_zero_iff.2 hx, mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
        rw [norm_mul, Complex.norm_of_nonneg hs.le]
        nlinarith
      obtain ⟨D₀, hD₀, hD₀V, hD₀z, hD₀τ⟩ := exists_contDiff_vertical hV (hΨ.mono hsub) hs h1
      -- the boundary is off the curves
      obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, ∀ i, δ < |‖y x i - w‖ - s| := by
        have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < |‖y x i - w‖ - s| :=
          nhdsWithin_le_nhds (eventually_all.2 fun i =>
            eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hy i))))
        exact (eventually_mem_nhdsWithin.and h4).exists
      filter_upwards [hT.exists_norm_sub_lt δ hδ, hT.integral_eq x w s hx hs hs' hy] with n h4 h5
      have h6 := (hn₁ (ψ₁ (φ₁ (φ₂ n)))).2.2.2.2 D₀ hD₀ (fun z _ => by
        obtain ⟨p, hp, hpz⟩ := hD₀V z
        exact mem_ball_zero_iff.2 (hpz ▸ (hbox p (hsub hp)).1.trans (by norm_num))) D hD
          (fun z hz => (hDz z hz).trans (congrArg Φ₀ (hD₀z z (mem_closedBall_zero_iff.1 hz)).symm))
          fun z hz hzZ => by
        rw [hD₀z z hz.le] at hzZ
        obtain ⟨i, hi⟩ := h4 (x, w + s * z) hzZ hx (mem_ball_zero_iff.1 (h1 z hz.le).2)
        have h7 := abs_norm_sub_norm_le (y x i - w) (s * z)
        rw [norm_mul, Complex.norm_of_nonneg hs.le, hz, mul_one] at h7
        refine (hδy i).not_gt (h7.trans_lt (lt_of_eq_of_lt ?_ hi))
        rw [← norm_neg]
        exact congrArg norm (by ring)
      rw [← hD₀τ, h5] at h6
      exact_mod_cast h6 }

end EmbeddedContact
