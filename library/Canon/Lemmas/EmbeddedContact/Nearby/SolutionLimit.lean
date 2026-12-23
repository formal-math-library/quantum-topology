/-
Sequences of small solutions of equations on a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FullTerm
import Canon.Lemmas.EmbeddedContact.Nearby.PlaneLimit
import Canon.Lemmas.EmbeddedContact.Nearby.UniformDiscs
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.Topology.EquicontinuousSubsequence

/-!
# Limits of small solutions

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  If the functions `R' n` tend to `R`, a
subsequence of small solutions of the equations for `R' n` converges to a solution for `R`, locally
uniformly with the derivatives.

## Main results

* `EmbeddedContact.exists_forall_equicontinuous`: small solutions are equicontinuous.
* `EmbeddedContact.exists_subseq_tendstoUniformlyOn`: limits of solutions.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis Filter Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  (hY : IsSurfaceField v σ l Y)

include hY

/-- Small solutions are equicontinuous with their derivatives. -/
theorem exists_forall_equicontinuous : ∃ ε > 0, ∀ {K r r₁ : ℝ}, r < r₁ →
    ∀ {ι : Type*} {R : ι → v.Domain → ℂ × ℂ × ℂ → ℂ} {f : ι → v.Domain → ℂ},
      (∀ i, IsTameTerm v Y K ε r₁ (R i)) → (∀ i, IsTermSolution v Y (R i) (f i)) →
      (∀ i, ∀ z ∈ v.interior, ‖fieldJet Y (f i) z‖ ≤ r) →
      Equicontinuous fun i (z : surface v) => fieldJet Y (f i) z := by
  obtain ⟨ρ, K₁, hρ, hd⟩ := exists_forall_isCoordinate_ball hY
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_discJet_comp_sub_le Y
  refine ⟨ε, hε, fun {K r r₁} hr₁ {ι R f} hR hf hfr z₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := h K K₁ r r₁ ρ hr₁ hρ
  obtain ⟨Ψ, b, hΨ, h0, -, hb⟩ := hd z₀ z₀.2
  have hm : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hm' : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 4) := mem_ball_self (by positivity)
  obtain ⟨Θ, hΘ0, hΘ, hΨΘ⟩ := hΨ.exists_inverse hm
  rw [h0] at hΘ0 hΘ hΨΘ
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hb 0 hm).1
  set w : ℂ → ℂ := fun ζ => (conj (b ζ))⁻¹ with hw
  have hw0 : ContinuousAt w 0 := (continuous_conj.continuousAt.comp
    (hΨ.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hm))).inv₀
      ((map_ne_zero conj).2 (hΨ.ne_zero hm))
  have hdf (i : ι) (z : v.Domain) (hz : z ∈ v.interior) :
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f i) z :=
    ((hf i).contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  have hfd (i : ι) (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) :
      fieldJet Y (f i) (Ψ ζ) = turnJet (w ζ) (discJet (f i ∘ Ψ) ζ) :=
    fieldJet_comp hΨ hζ (hdf i _ (hΨ.mem_interior hζ))
  set m : ℂ → ℝ := fun ζ => (1 + 2 * K₁) * (C * ‖ζ‖ ^ (1 / 3 : ℝ)) +
    2 * ‖w ζ - w 0‖ * ((1 + 2 * K₁) * r) with hm₁
  have hmc : Tendsto m (𝓝 0) (𝓝 0) := by
    have k1 : ContinuousAt m 0 := (continuousAt_const.mul (continuousAt_const.mul
      (continuous_norm.continuousAt.rpow_const (.inr (by norm_num))))).add
        ((continuousAt_const.mul (hw0.sub continuousAt_const).norm).mul continuousAt_const)
    have k2 : m 0 = 0 := by simp [hm₁]
    rw [← k2]
    exact k1
  have hΘc : Tendsto (fun z : surface v => Θ z) (𝓝 z₀) (𝓝 0) := by
    have := hΘ.continuousAt.tendsto.comp continuous_subtype_val.continuousAt
    rwa [hΘ0] at this
  refine equicontinuousAt_of_continuity_modulus (fun z : surface v => m (Θ z)) (hmc.comp hΘc) _ ?_
  filter_upwards [hΘc.eventually_mem (isOpen_ball.mem_nhds hm'),
    continuous_subtype_val.continuousAt.eventually hΨΘ] with z h1 h2 i
  have h3 : Θ z ∈ ball (0 : ℂ) ρ := ball_subset_ball (by linarith) h1
  have h4 := hfd i 0 hm
  have h5 := hfd i (Θ z) h3
  rw [h0] at h4
  rw [h2] at h5
  rw [dist_comm, dist_eq_norm, h4, h5]
  refine (norm_turnJet_sub_le _ _ _ _).trans (add_le_add ?_ ?_)
  · have h6 := h hΨ hb (hR i) (hf i) (hfr i) _ h1 0 hm'
    rw [sub_zero] at h6
    have h7 : ‖w (Θ z)‖ ≤ K₁ := by
      rw [hw, norm_inv, RCLike.norm_conj, ← norm_inv]
      exact (hb _ h3).2.1
    gcongr
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [discJet_comp hΨ hm (hdf i _ (hΨ.mem_interior hm)), h0]
    refine (norm_turnJet_le _ _).trans ?_
    rw [RCLike.norm_conj]
    exact mul_le_mul (by linarith [(hb 0 hm).1]) (hfr i _ z₀.2) (norm_nonneg _) (by positivity)

/-- **Limits of solutions.** -/
theorem exists_subseq_tendstoUniformlyOn : ∃ ε > 0, ∀ {K r r₁ : ℝ}, r < r₁ →
    ∀ {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ} {δ : ℕ → ℝ},
      IsTameTerm v Y K ε r₁ R → (∀ n, IsTameTerm v Y K ε r₁ (R' n)) → Tendsto δ atTop (𝓝 0) →
      (∀ n, ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r₁ → ‖R' n z q - R z q‖ ≤ δ n) →
      ∀ {f : ℕ → v.Domain → ℂ}, (∀ n, IsTermSolution v Y (R' n) (f n)) →
        (∀ n, ∀ z ∈ v.interior, ‖fieldJet Y (f n) z‖ ≤ r) →
        ∃ (φ : ℕ → ℕ) (g : v.Domain → ℂ), StrictMono φ ∧ IsTermSolution v Y R g ∧
          (∀ z ∈ v.interior, ‖fieldJet Y g z‖ ≤ r) ∧ ∀ Q ⊆ v.interior, IsCompact Q →
            TendstoUniformlyOn (fun n => fieldJet Y (f (φ n))) (fieldJet Y g) atTop Q := by
  obtain ⟨ρ, K₁, hρ, hd⟩ := exists_forall_isCoordinate_ball hY
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_equicontinuous hY
  obtain ⟨ε₂, hε₂, h2⟩ := exists_forall_contDiffOn_of_dbar_eq
  obtain ⟨C₀, hC₀, h3⟩ := exists_forall_isFullTerm Y
  refine ⟨min ε₁ (ε₂ / (2 * C₀)), by positivity,
    fun {K r r₁} hr₁ {R R' δ} hR hR' hδ hRR' {f} hf hfr => ?_⟩
  have := ChartedSpace.locallyCompactSpace ℂ (surface v)
  obtain ⟨φ, hφ, G₀, -, hG⟩ := (h1 hr₁ (fun n => (hR' n).mono (min_le_left _ _)) hf
    hfr).exists_subseq_tendstoLocallyUniformly fun z => ⟨closedBall 0 r, isCompact_closedBall 0 r,
      fun n => mem_closedBall_zero_iff.2 (hfr n z z.2)⟩
  obtain ⟨G, rfl⟩ : ∃ G : v.Domain → ℂ × ℂ × ℂ, G₀ = fun z : surface v => G z :=
    ⟨Function.extend Subtype.val G₀ 0, funext fun z =>
      (Subtype.val_injective.extend_apply G₀ 0 z).symm⟩
  replace hG : TendstoLocallyUniformlyOn (fun n => fieldJet Y (f (φ n))) G atTop v.interior :=
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.2 hG
  have hGr (z : v.Domain) (hz : z ∈ v.interior) : ‖G z‖ ≤ r :=
    le_of_tendsto (hG.tendsto_at hz).norm (.of_forall fun n => hfr (φ n) z hz)
  -- the equation
  have he (z : v.Domain) (hz : z ∈ v.interior) : (G z).2.1 + I * (G z).2.2 = R z (G z) := by
    have k1 := hG.tendsto_at hz
    have k2 := k1.snd_nhds
    refine tendsto_nhds_unique (k2.fst_nhds.add (k2.snd_nhds.const_mul I)) ?_
    have k3 : Tendsto (fun n => R z (fieldJet Y (f (φ n)) z)) atTop (𝓝 (R z (G z))) :=
      ((hR.contDiffOn hz).continuousOn.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 ((hGr z hz).trans_lt hr₁)))).tendsto.comp k1
    have k4 : Tendsto (fun n => R' (φ n) z (fieldJet Y (f (φ n)) z) -
        R z (fieldJet Y (f (φ n)) z)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hRR' (φ n) z hz _ ((hfr (φ n) z hz).trans_lt hr₁))
        (hδ.comp hφ.tendsto_atTop)
    have k5 := k4.add k3
    rw [zero_add] at k5
    refine k5.congr fun n => ?_
    rw [sub_add_cancel, ← (hf (φ n)).operator_eq z hz, surfaceOperator_zero_eq Y _ hz]
  -- the limit is smooth
  have key (z : v.Domain) (hz : z ∈ v.interior) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (G z).1) z ∧
        fieldJet Y (fun z => (G z).1) z = G z := by
    have hr : 0 ≤ r := (norm_nonneg _).trans (hfr 0 z hz)
    obtain ⟨χ, hχ, -, hχR⟩ := h3 hr hr₁
    obtain ⟨Ψ, b, hΨ, rfl, -, hb⟩ := hd z hz
    have hm : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := mem_ball_self (by positivity)
    have hU : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
    obtain ⟨K', hS⟩ := (hχR hR).exists_isSmallTerm hρ hΨ hb
    set J : ℂ → ℂ × ℂ × ℂ := fun ζ => turnJet (conj (b ζ)) (G (Ψ ζ)) with hJ
    have hc (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (ρ / 2)) : conj (b ζ) ≠ 0 :=
      (map_ne_zero conj).2 (hΨ.ne_zero (hU hζ))
    have k1 : TendstoLocallyUniformlyOn (fun n => discJet (f (φ n) ∘ Ψ)) J atTop
        (ball (0 : ℂ) (ρ / 2)) := by
      have l1 := Metric.tendstoLocallyUniformlyOn_iff.1 (hG.comp Ψ
        (fun ζ hζ => hΨ.mem_interior (hU hζ)) (hΨ.contMDiffOn.continuousOn.mono hU))
      have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hb 0 (hU hm)).1
      refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε ζ hζ => ?_
      obtain ⟨t, ht, l2⟩ := l1 (ε / (1 + 2 * K₁)) (by positivity) ζ hζ
      refine ⟨t ∩ ball 0 (ρ / 2), inter_mem ht self_mem_nhdsWithin, l2.mono fun n hn w hw => ?_⟩
      have l3 := hn w hw.1
      rw [dist_eq_norm, lt_div_iff₀' (by positivity)] at l3
      rw [dist_eq_norm, discJet_comp hΨ (hU hw.2) (((hf (φ n)).contMDiffOn.contMDiffAt
        (isOpen_punctured.mem_nhds (hΨ.mem_interior (hU hw.2)))).mdifferentiableAt (by simp)), hJ,
        ← turnJet_sub]
      refine (norm_turnJet_le _ _).trans_lt (lt_of_le_of_lt ?_ l3)
      rw [RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (by linarith [(hb w (hU hw.2)).1]) (norm_nonneg _)
    obtain ⟨k2, k3⟩ := contDiffOn_of_tendstoLocallyUniformlyOn_discJet isOpen_ball
      (fun n => ((hΨ.contDiffOn_comp (hf (φ n)).contMDiffOn).mono hU).of_le (by simp)) k1
    change EqOn (discJet ((fun z => (G z).1) ∘ Ψ)) J _ at k3
    have k4 : ContDiffOn ℝ ∞ ((fun z => (G z).1) ∘ Ψ) (ball 0 (ρ / 2)) := by
      refine h2 isOpen_ball hS ?_ k2 fun ζ hζ => ?_
      · calc _ ≤ 2 * (C₀ * (ε₂ / (2 * C₀))) := by gcongr; exact min_le_right _ _
          _ = ε₂ := by field_simp
      · have k5 : fderiv ℝ ((fun z => (G z).1) ∘ Ψ) ζ 1 +
            I * fderiv ℝ ((fun z => (G z).1) ∘ Ψ) ζ I = (J ζ).2.1 + I * (J ζ).2.2 := by
          rw [← k3 hζ, discJet]
        rw [k5, k3 hζ, hJ, turnJet_add_I_mul, he _ (hΨ.mem_interior (hU hζ)), conj_conj,
          coordinateTerm]
        simp only [ContinuousLinearEquiv.symm_apply_apply, turnJet_turnJet,
          inv_mul_cancel₀ (hc ζ hζ), turnJet_one]
        rw [hχ _ (hGr _ (hΨ.mem_interior (hU hζ)))]
    have k5 := hΨ.contMDiffAt (hU hm) (k4.contDiffAt (isOpen_ball.mem_nhds hm))
    refine ⟨k5, ?_⟩
    have k6 := discJet_comp hΨ (hU hm) (k5.mdifferentiableAt (by simp))
    have k7 := congrArg (turnJet (conj (b 0))⁻¹) (k6.symm.trans (k3 hm))
    rwa [hJ, turnJet_turnJet, turnJet_turnJet, inv_mul_cancel₀ (hc 0 hm), turnJet_one,
      turnJet_one] at k7
  refine ⟨φ, fun z => (G z).1, hφ, ⟨fun z hz => (key z hz).1.contMDiffWithinAt, fun z hz => ?_⟩,
    fun z hz => (congrArg norm (key z hz).2).trans_le (hGr z hz), fun Q hQ hQc => ?_⟩
  · rw [surfaceOperator_zero_eq Y _ hz, (key z hz).2, he z hz]
  · exact ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQc).1
      (hG.mono hQ)).congr_right fun z hz => (key z (hQ hz)).2.symm

end EmbeddedContact
