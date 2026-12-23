/-
Tangencies with a family of graphs: transversality is open, and the critical levels are finite.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Generic
import Canon.Lemmas.FloerApplications.Signs.Tangency.Sublevels

/-!
# Critical levels

Transversality of a curve to the graphs of a continuous family of functions in a band is an open
condition.  So the levels at which the graphs of the multiples of a generic rescaled sine touch
the curves are finitely many, and at each of them there is one point of tangency.

## Main results

* `FarFloer.Signs.eventually_transverse_graph`: openness.
* `FarFloer.Signs.finite_criticalLevels`: finitely many critical levels.
* `FarFloer.Signs.subsingleton_tangencyPoints`: one tangency at a level.
-/

noncomputable section

open Set Function Filter FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n m : Type*}

/-- **Transversality to the graphs of a family is open** in the parameter and the two points. -/
theorem eventually_transverse_graph {G : ℝ × ℝ → S} (hG : IsBand G) {α : ℝ → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) {Z : Type*} [TopologicalSpace Z] {g g' : Z × ℝ → ℝ}
    {z₀ : Z} {σ₀ θ₀ : ℝ}
    (hd : ∀ᶠ w in 𝓝 (z₀, θ₀), HasDerivAt (fun u => g (w.1, u)) (g' w) w.2)
    (hg : ContinuousAt g (z₀, θ₀)) (hg' : ContinuousAt g' (z₀, θ₀)) (hb : |g (z₀, θ₀)| < 1)
    (h : α σ₀ = G (θ₀, g (z₀, θ₀)) → signedArea (curveVelocity α σ₀)
      (curveVelocity (fun u => G (u, g (z₀, u))) θ₀) ≠ 0) :
    ∀ᶠ p : Z × ℝ × ℝ in 𝓝 (z₀, σ₀, θ₀), α p.2.1 = G (p.2.2, g (p.1, p.2.2)) →
      signedArea (curveVelocity α p.2.1)
        (curveVelocity (fun u => G (u, g (p.1, u))) p.2.2) ≠ 0 := by
  have hw : ContinuousAt (fun p : Z × ℝ × ℝ => (p.1, p.2.2)) (z₀, σ₀, θ₀) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hgp : ContinuousAt (fun p : Z × ℝ × ℝ => g (p.1, p.2.2)) (z₀, σ₀, θ₀) :=
    ContinuousAt.comp' hg hw
  have hσ : ContinuousAt (fun p : Z × ℝ × ℝ => p.2.1) (z₀, σ₀, θ₀) :=
    (continuous_fst.comp continuous_snd).continuousAt
  by_cases he : α σ₀ = G (θ₀, g (z₀, θ₀))
  · obtain ⟨Q, hQ, hQσ, hev, -⟩ := hG.exists_lift (g := fun _ => 0) (fun _ => rfl) hα
      (q := (θ₀, g (z₀, θ₀))) hb he.symm
    have hQ1 : ContDiffAt ℝ 1 Q σ₀ := hQ.of_le (by simp)
    have hQd : ∀ᶠ s in 𝓝 σ₀, HasDerivAt Q (deriv Q s) s :=
      (hQ1.eventually (by simp)).mono fun s hs => (hs.differentiableAt one_ne_zero).hasDerivAt
    have hQc : ContinuousAt (deriv Q) σ₀ :=
      (hQ1.derivWithin (m := 0) (by norm_num)).continuousAt
    have h₀ : (deriv Q σ₀).2 ≠ g' (z₀, θ₀) * (deriv Q σ₀).1 := fun hv => h he
      ((signedArea_graph_eq_zero_iff hG hev hQd.self_of_nhds hQσ hd.self_of_nhds hb).2 hv)
    filter_upwards [hσ.eventually hev.eventually_nhds, hσ.eventually hQd, hw.eventually hd,
      (continuous_abs.continuousAt.comp hgp).eventually_lt continuousAt_const hb,
      (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp
        (hQ1.continuousAt.comp' hσ))).eventually_lt continuousAt_const
        (show |(Q σ₀).2| < 1 by rw [hQσ]; exact hb),
      (continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp
        (hQ1.continuousAt.comp' hσ)).sub
          (continuous_snd.comp continuous_snd).continuousAt)).eventually_lt continuousAt_const
        (show |(Q σ₀).1 - θ₀| < 2 * π by rw [hQσ, sub_self, abs_zero]; exact Real.two_pi_pos),
      ((continuous_snd.continuousAt.comp (hQc.comp' hσ)).sub ((hg'.comp_of_eq hw rfl).mul
        (continuous_fst.continuousAt.comp (hQc.comp' hσ)))).eventually_ne (y := 0)
        (show (deriv Q σ₀).2 - g' (z₀, θ₀) * (deriv Q σ₀).1 ≠ 0 from sub_ne_zero.2 h₀)]
      with p hev' hQd' hd' hb' hQb hQθ hne hmeet harea
    refine hne (sub_eq_zero.2 ((signedArea_graph_eq_zero_iff hG hev' hQd' ?_ hd' hb').1 harea))
    exact hG.eq_of_abs_lt hQb hb' (hev'.self_of_nhds.symm.trans hmeet) hQθ
  · have hne : ∀ᶠ p : Z × ℝ × ℝ in 𝓝 (z₀, σ₀, θ₀), α p.2.1 ≠ G (p.2.2, g (p.1, p.2.2)) :=
      (hα.continuous.continuousAt.comp' hσ).ne_iff_eventually_ne
        (hG.contMDiff.continuous.continuousAt.comp'
          ((continuous_snd.comp continuous_snd).continuousAt.prodMk hgp)) |>.1 he
    exact hne.mono fun p hp hp' => absurd hp' hp

omit [RiemannSurface S] in
/-- A tangency of two periodic curves has a copy in one period of each. -/
theorem exists_tangency_mem_Icc [IsManifold 𝓘(ℝ, ℂ) ∞ S] {α γ : ℝ → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) (hαp : Periodic α (2 * π))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) (hγp : Periodic γ (2 * π)) {σ θ : ℝ} (hmeet : α σ = γ θ)
    (harea : signedArea (curveVelocity α σ) (curveVelocity γ θ) = 0) :
    ∃ σ' ∈ Icc 0 (2 * π), ∃ θ' ∈ Icc 0 (2 * π), α σ' = γ θ' ∧
      signedArea (curveVelocity α σ') (curveVelocity γ θ') = 0 := by
  have hmem : ∀ u : ℝ, toIcoMod Real.two_pi_pos 0 u ∈ Icc 0 (2 * π) := fun u =>
    Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 u)
  have he : ∀ u : ℝ, toIcoMod Real.two_pi_pos 0 u + toIcoDiv Real.two_pi_pos 0 u * (2 * π) = u :=
    fun u => by rw [← zsmul_eq_mul]; exact toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 u
  refine ⟨_, hmem σ, _, hmem θ, ?_, ?_⟩
  · rwa [← he σ, ← he θ, hαp.int_mul, hγp.int_mul] at hmeet
  · rwa [← he σ, ← he θ, (periodic_curveVelocity hα hαp).int_mul,
      (periodic_curveVelocity hγ hγp).int_mul] at harea

variable {K : Set S} {G : n → ℝ × ℝ → S} {r : ℝ} {c : n → Fin 6 → ℝ} {α : m → ℝ → S}
  (hG : IsBandFamily K G) (hr : 0 < r) (hr1 : r < 1) (hc : ∀ i u, 0 ≤ waveFactor (c i) u)
  (hα : IsCircleSystem ∅ α) (hgen : IsGenericWave G r α c)
  (hcore : IsTransverse α fun i θ => G i (θ, 0))
  (hzero : ∀ i j σ θ, Real.sin θ = 0 → α j σ ≠ G i (θ, 0))

include hG hr hr1 hc hα hgen hcore hzero

omit [RiemannSurface S] in
/-- **The critical points are non-degenerate.** -/
theorem deriv_deriv_waveLevel_ne_zero {i : n} {j : m} {σ θ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hmeet : α j σ = levelGraph G r c t i θ)
    (harea : signedArea (curveVelocity (α j) σ) (curveVelocity (levelGraph G r c t i) θ) = 0) :
    deriv (deriv fun s => waveLevel (G i) r (c i) (α j s)) σ ≠ 0 := by
  obtain ⟨Q, hQ, -, -, hd⟩ := exists_isWaveLift (hG.isBand i) hr hr1 (hc i) (hα.contMDiff j)
    (hα.velocity_ne_zero j) (fun s u h => hcore j i s u h) (fun s u h => hzero i j s u h) ht hmeet
    harea
  exact hgen.nondegenerate i j σ Q hQ hd

omit [RiemannSurface S] in
/-- **One tangency at a level.** -/
theorem subsingleton_tangencyPoints {I : Set ℝ} (hI : I ⊆ Icc 0 1)
    (hone : {t ∈ I | (tangencyPoints G r c α {t}).Nonempty}.Subsingleton) :
    (tangencyPoints G r c α I).Subsingleton := by
  rintro x ⟨i₁, j₁, σ₁, θ₁, t, ht, rfl, hx, hA⟩ y ⟨i₂, j₂, σ₂, θ₂, t', ht', rfl, hy, hA'⟩
  obtain rfl : t = t' := hone ⟨ht, _, i₁, j₁, σ₁, θ₁, t, rfl, rfl, hx, hA⟩
    ⟨ht', _, i₂, j₂, σ₂, θ₂, t', rfl, rfl, hy, hA'⟩
  obtain ⟨Q₁, hQ₁, e₁, hl₁, hd₁⟩ := exists_isWaveLift (hG.isBand i₁) hr hr1 (hc i₁)
    (hα.contMDiff j₁) (hα.velocity_ne_zero j₁) (fun s u h => hcore j₁ i₁ s u h)
    (fun s u h => hzero i₁ j₁ s u h) (hI ht) hx hA
  obtain ⟨Q₂, hQ₂, e₂, hl₂, hd₂⟩ := exists_isWaveLift (hG.isBand i₂) hr hr1 (hc i₂)
    (hα.contMDiff j₂) (hα.velocity_ne_zero j₂) (fun s u h => hcore j₂ i₂ s u h)
    (fun s u h => hzero i₂ j₂ s u h) (hI ht') hy hA'
  obtain ⟨rfl, hcos⟩ := hgen.separated i₁ j₁ σ₁ Q₁ i₂ j₂ σ₂ Q₂ hQ₁ hQ₂ hd₁ hd₂ (hl₁.trans hl₂.symm)
  rw [e₁, e₂] at hcos
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hcos
  rw [hx, hy, show θ₁ = θ₂ + k * (2 * π) by linarith]
  exact Periodic.int_mul (f := levelGraph G r c t i₁) (fun u => by
    simp only [levelGraph, scaledWave_periodic r (c i₁) u, (hG.isBand i₁).periodic]) k θ₂

/-- **Finitely many critical levels.** -/
theorem finite_criticalLevels [Finite n] [Finite m] :
    {t ∈ Icc (0 : ℝ) 1 | (tangencyPoints G r c α {t}).Nonempty}.Finite := by
  have hc' : ∀ i u, 0 < 1 + waveFactor (c i) u := fun i u => by linarith [hc i u]
  set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) with hK₀
  set C : n → m → Set (ℝ × ℝ × ℝ) := fun i j => {p ∈ K₀ |
    α j p.2.1 = levelGraph G r c p.1 i p.2.2 ∧ signedArea (curveVelocity (α j) p.2.1)
      (curveVelocity (levelGraph G r c p.1 i) p.2.2) = 0}
  -- the levels reduce to one period
  have hsub : {t ∈ Icc (0 : ℝ) 1 | (tangencyPoints G r c α {t}).Nonempty} ⊆
      ⋃ i, ⋃ j, Prod.fst '' C i j := by
    rintro t ⟨ht, x, i, j, σ, θ, s, rfl, hx, hy, hA⟩
    have hper : Periodic (levelGraph G r c s i) (2 * π) := fun u => by
      simp only [levelGraph, scaledWave_periodic r (c i) u, (hG.isBand i).periodic]
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (levelGraph G r c s i) :=
      (hG.isBand i).contMDiff.comp
        (contDiff_id.prodMk (contDiff_const.mul (contDiff_scaledWave r (hc' i)))).contMDiff
    obtain ⟨σ', hσ', θ', hθ', h₁, h₂⟩ := exists_tangency_mem_Icc (hα.contMDiff j) (hα.periodic j)
      hsm hper (hx.trans hy) hA
    exact mem_iUnion₂.2 ⟨i, j, (s, σ', θ'), ⟨⟨ht, hσ', hθ'⟩, h₁, h₂⟩, rfl⟩
  refine (finite_iUnion fun i => finite_iUnion fun j => (Finite.image _ ?_)).subset hsub
  -- each set is compact and discrete
  have hK₀c : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, |t * scaledWave r (c i) θ| < 1 := fun t ht θ => by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt
      ((abs_scaledWave_le hr.le (hc i) θ).trans_lt hr1)
  have hclosed : IsClosed (C i j) := by
    refine isClosed_iff_frequently.2 fun p hp => ?_
    have hpK : p ∈ K₀ :=
      hK₀c.isClosed.mem_of_frequently_of_tendsto (hp.mono fun _ h => h.1) tendsto_id
    refine ⟨hpK, ?_⟩
    by_contra hnot
    obtain ⟨t, σ, θ⟩ := p
    have hev := eventually_transverse_graph (hG.isBand i) (hα.contMDiff j)
      (g := fun w : ℝ × ℝ => w.1 * scaledWave r (c i) w.2)
      (g' := fun w : ℝ × ℝ => w.1 * deriv (scaledWave r (c i)) w.2) (z₀ := t) (σ₀ := σ) (θ₀ := θ)
      (Eventually.of_forall fun w =>
        ((contDiff_scaledWave (n := 1) r (hc' i)).differentiable one_ne_zero
          w.2).hasDerivAt.const_mul w.1)
      (continuous_fst.mul
        ((contDiff_scaledWave (n := 0) r (hc' i)).continuous.comp continuous_snd)).continuousAt
      (continuous_fst.mul
        (((contDiff_scaledWave (n := 1) r (hc' i)).continuous_deriv le_rfl).comp
          continuous_snd)).continuousAt
      (hbd t hpK.1 θ) fun h hA => hnot ⟨h, hA⟩
    obtain ⟨q, ⟨-, h₁, h₂⟩, h₃⟩ := (hp.and_eventually hev).exists
    exact h₃ h₁ h₂
  have hiso : ∀ p ∈ C i j, ∀ᶠ q in 𝓝 p, q ∈ C i j → q = p := by
    rintro ⟨t, σ, θ⟩ ⟨hpK, hmeet, harea⟩
    obtain ⟨Q, hQ, hQσ, hlev, hd⟩ := exists_isWaveLift (hG.isBand i) hr hr1 (hc i)
      (hα.contMDiff j) (hα.velocity_ne_zero j) (fun s u h => hcore j i s u h)
      (fun s u h => hzero i j s u h) hpK.1 hmeet harea
    set ψ : ℝ → ℝ := fun s => waveLevel (G i) r (c i) (α j s)
    have hψ : ContDiffAt ℝ 2 ψ σ := by
      refine ((contDiffAt_snd.comp σ (hQ.contDiffAt.of_le (by norm_num))).div
        ((contDiff_scaledWave (n := 2) r (hc' i)).contDiffAt.comp σ
          (contDiffAt_fst.comp σ (hQ.contDiffAt.of_le (by norm_num)))) ?_).congr_of_eventuallyEq
        (hQ.waveLevel_eventuallyEq (hG.isBand i) r (c i))
      exact div_ne_zero (mul_ne_zero hr.ne' hQ.sin_ne_zero) (hc' i _).ne'
    have hd2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) σ) σ :=
      ((hψ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hpunct : ∀ᶠ s in 𝓝 σ, deriv ψ s = 0 → s = σ := by
      have h := hd2.eventually_ne (c := 0) (hgen.nondegenerate i j σ Q hQ hd)
      rw [eventually_nhdsWithin_iff] at h
      filter_upwards [h] with s hs h0
      by_contra hne
      exact hs hne h0
    have hsc : ContinuousAt (fun q : ℝ × ℝ × ℝ => Q q.2.1) (t, σ, θ) :=
      hQ.contDiffAt.continuousAt.comp_of_eq (continuous_fst.comp continuous_snd).continuousAt rfl
    have hσq : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) (t, σ, θ) :=
      (continuous_fst.comp continuous_snd).continuousAt
    filter_upwards [hσq.eventually hQ.eventually, hσq.eventually hpunct,
      (continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp hsc).sub
        (continuous_snd.comp continuous_snd).continuousAt)).eventually_lt continuousAt_const
        (show |(Q σ).1 - θ| < 2 * π by rw [hQσ, sub_self, abs_zero]; exact Real.two_pi_pos)]
      with q hQ' hpunct' hθ' hq
    obtain ⟨hqK, hm', ha'⟩ := hq
    have hQq : Q q.2.1 = (q.2.2, q.1 * scaledWave r (c i) q.2.2) :=
      (hG.isBand i).eq_of_abs_lt hQ'.abs_lt (hbd q.1 hqK.1 q.2.2)
        (hQ'.eventuallyEq.self_of_nhds.symm.trans hm') hθ'
    have hv := (signedArea_graph_eq_zero_iff (hG.isBand i) hQ'.eventuallyEq
      (hQ'.contDiffAt.differentiableAt (by norm_num)).hasDerivAt hQq
      (((contDiff_scaledWave (n := 1) r (hc' i)).differentiable one_ne_zero
        q.2.2).hasDerivAt.const_mul q.1) (hbd q.1 hqK.1 q.2.2)).1 ha'
    have hs : q.2.1 = σ := hpunct' (by
      rw [(hQ'.hasDerivAt_waveLevel (hG.isBand i) hr.ne' (hc' i) (t := q.1) (by rw [hQq])).deriv,
        hQq, hv]
      simp)
    rw [hs, hQσ, Prod.mk.injEq] at hQq
    refine Prod.ext ?_ (Prod.ext hs hQq.1.symm)
    have hD : scaledWave r (c i) θ ≠ 0 := by
      have := hQ.sin_ne_zero
      rw [hQσ] at this
      exact div_ne_zero (mul_ne_zero hr.ne' this) (hc' i θ).ne'
    rw [← hQq.1] at hQq
    exact (mul_right_cancel₀ hD hQq.2).symm
  obtain ⟨T, -, hT⟩ := (hK₀c.of_isClosed_subset hclosed fun p hp => hp.1).elim_nhds_subcover
    (fun p => {q | q ∈ C i j → q = p}) hiso
  refine T.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hT hq)
  exact (hqp hq) ▸ hp

end FarFloer.Signs

end
