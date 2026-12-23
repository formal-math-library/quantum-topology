/-
Lemmas only: chart families along a triangle that are the coordinates near its puncture.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartExists

/-!
# Chart families at the middle vertex of a triangle

Static coordinates along a triangle give chart families in which the triangle has small values and
whose inverse is the coordinates on a whole ball round the puncture, off the strip also.  At the
two ends this is `IsTriangleCoordinates.exists_chart`; here it is the end at the puncture.

## Main results

* `FarFloer.Signs.exists_cornerChart`: the chart families.
-/

open Set Metric Filter FloerAnalysis
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {T : Fin 3 → Set X} {vert : Fin 3 → X}
  {g : ℝ × ℝ → X} {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)}
  {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)} {Ω : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ}
  {Γ : Fin 3 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {F : (ℝ × ℝ) × X → Fin d → ℂ}
  {O : Set ((ℝ × ℝ) × X)} {R δ ε : ℝ}

/-- **Chart families at the middle vertex.**  For every small radius and every large time there is
a chart family in which `g` has values of norm at most a quarter of the radius and whose inverse is
the coordinates over a ball round the puncture that holds the end beyond that time. -/
theorem exists_cornerChart (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    (hd : IsTriangleData T vert g e S) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ R₀ ≥ R, ∀ R' > R₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (W : Set ((ℝ × ℝ) × X)) (P : Set (ℝ × ℝ)) (a : ℝ), 0 < a ∧
        IsTriangleChart (T 0) (T 1) (T 2) (vert 0) (vert 1) (vert 2) Φ Ψ (P ×ˢ ball 0 ρ) W ρ R' ∧
          IsOpen P ∧ (∀ q ∈ W, ‖q.1‖ < a → q ∈ O ∧ Ψ q = F q) ∧
          (∀ p ∈ FloerAnalysis.triangleStrip, (cornerCoord p).2 ≤ -R' → ‖p‖ < a) ∧
          ∀ p ∈ FloerAnalysis.triangleStrip, (p, g p) ∈ W ∧ ‖Ψ (p, g p)‖ ≤ ρ / 4 := by
  obtain ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW, hend, ρ₁, hρ₁, htube, hballs⟩ :=
    h.exists_tube hd
  refine ⟨ρ₁ / 2, half_pos hρ₁, fun ρ hρ => ?_⟩
  obtain ⟨M, hM, a, ha, hsmall⟩ := h.exists_small hd (show 0 < ρ / 4 by linarith [hρ.1])
  obtain ⟨H, hH, hH0, hHe⟩ := h.exists_extension hd (show 0 < a / 2 by linarith [ha.1])
  obtain ⟨Rc, hRc, hcorner⟩ := exists_corner_small (show 0 < a / 4 by linarith [ha.1])
  have hR := h.one_le_time
  refine ⟨max M Rc, hM.le.trans (le_max_left _ _), fun R' hR' => ?_⟩
  have hR'M : M < R' ∧ Rc < R' := max_lt_iff.1 hR'
  have hR'R : R < R' := hM.trans hR'M.1
  let β : ContDiffBump (0 : ℝ) := ⟨max M Rc, R', by linarith [le_max_left M Rc], hR'⟩
  -- the field by which the family is moved
  set θ : ℝ × ℝ → ℝ := fun p => profile ((a / 2) ^ 2) (4 * (a / 2) ^ 2) (p.1 ^ 2 + p.2 ^ 2)
  set η : ℝ × ℝ → Fin d → ℂ := fun p => (β p.2 * (1 - θ p)) • H p
  have hθs : ContDiff ℝ ∞ θ :=
    (contDiff_profile _ _).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  have hηs : ContDiff ℝ ∞ η :=
    ((β.contDiff.comp contDiff_snd).mul (contDiff_const.sub hθs)).smul hH
  have hηfar : ∀ p : ℝ × ℝ, R' ≤ |p.2| → η p = 0 := fun p hp => by
    simp [η, β.zero_of_le_dist (show R' ≤ dist p.2 0 by simpa [Real.dist_eq] using hp)]
  have hab : (a / 2) ^ 2 < 4 * (a / 2) ^ 2 := by nlinarith [ha.1]
  have hηe : ∀ p ∈ FloerAnalysis.triangleStrip,
      η p = (β p.2 * (1 - θ p) * (1 - θ p)) • F (p, g p) := fun p hp => by
    simp only [η, hHe p hp, smul_smul, θ]
  have hηnear : ∀ p : ℝ × ℝ, ‖p‖ < a / 4 → η p = 0 := fun p hp => by
    have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ (a / 2) ^ 2 := by
      have h1 : |p.1| ≤ a / 4 := (norm_fst_le p).trans hp.le
      have h2 : |p.2| ≤ a / 4 := (norm_snd_le p).trans hp.le
      nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
    simp [η, show θ p = 1 from profile_of_le hab hsq]
  have hclose : ∀ p ∈ FloerAnalysis.triangleStrip, ‖η p - F (p, g p)‖ ≤ ρ / 4 := fun p hp => by
    rw [hηe p hp]
    by_cases hfar : ‖p‖ ≤ a ∨ M ≤ |p.2|
    · obtain ⟨h0, h1⟩ := profile_mem_Icc ((a / 2) ^ 2) (4 * (a / 2) ^ 2) (p.1 ^ 2 + p.2 ^ 2)
      have h2 : β p.2 * (1 - θ p) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg β.nonneg (sub_nonneg.2 h1),
          mul_le_one₀ β.le_one (sub_nonneg.2 h1) (sub_le_self _ h0)⟩
      have hc : |β p.2 * (1 - θ p) * (1 - θ p) - 1| ≤ 1 := abs_le.2
        ⟨by nlinarith [h2.1, mul_nonneg h2.1 (sub_nonneg.2 h1)],
          by nlinarith [mul_le_one₀ h2.2 (sub_nonneg.2 h1) (sub_le_self _ h0)]⟩
      rw [show (β p.2 * (1 - θ p) * (1 - θ p)) • F (p, g p) - F (p, g p) =
        (β p.2 * (1 - θ p) * (1 - θ p) - 1) • F (p, g p) by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hsmall p hp hfar).2.le
    · simp only [not_or, not_le] at hfar
      have hsq : 4 * (a / 2) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        have h1 := hfar.1
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
        rcases lt_max_iff.1 h1 with h1 | h1 <;>
          nlinarith [ha.1, sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]
      rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2
        (le_trans hfar.2.le (le_max_left _ _))), show θ p = 0 from profile_of_ge hab hsq]
      simp only [sub_zero, mul_one, one_smul, sub_self, norm_zero]
      linarith [hρ.1]
  have hreal : ∀ j, ∀ p ∈ openEdge j, η p ∈ realVectors d := fun j p hp => by
    have hps := (openEdge_subset j hp).2
    rw [hηe p hps]
    exact (CR.realSubspace d).smul_mem _
      (h.edge_mem j p hp _ (h.graph p hps).1 (hd.mem_edge j p hp))
  have hdeep : ∀ p ∈ FloerAnalysis.triangleStrip, (cornerCoord p).2 < -R' →
      p ∈ triangleEnd Ω R (δ / 2) ε 1 ∧ η p = 0 := fun p hp hlt => by
    have hn := hcorner p hp (hlt.trans (neg_lt_neg hR'M.2))
    exact ⟨⟨h.subset_domain hp, mem_ball_zero_iff.2 (by linarith [ha.1, ha.2])⟩, hηnear p hn⟩
  -- the base of the domain
  set Q : Set (ℝ × ℝ) := {p | ∀ v ∈ closedBall (0 : Fin d → ℂ) ρ, (p, v + η p) ∈ V}
  have hQ : IsOpen Q := isOpen_iff_mem_nhds.2 fun p hp =>
    (isCompact_closedBall (0 : Fin d → ℂ) ρ).eventually_forall_of_forall_eventually fun v hv =>
      (continuous_fst.prodMk (continuous_snd.add (hηs.continuous.comp continuous_fst))
        ).continuousAt.preimage_mem_nhds (hVo.mem_nhds (hp v hv))
  set δ' := δ / 2
  have hδ' : δ' ∈ Ioc 0 (δ / 2) := ⟨half_pos h.delta_pos, le_rfl⟩
  set P : Set (ℝ × ℝ) := (Ioo (-δ') (1 + δ') ×ˢ univ) ∩ Q
  have hP : IsOpen P := (isOpen_Ioo.prod isOpen_univ).inter hQ
  have hPs : FloerAnalysis.triangleStrip ⊆ P := fun p hp => by
    refine ⟨⟨⟨by linarith [hp.1.1.1, hδ'.1], by linarith [hp.1.1.2, hδ'.1]⟩, mem_univ _⟩,
      fun v hv => (htube p hp _ ?_).1⟩
    rw [mem_closedBall, dist_eq_norm, show v + η p - F (p, g p) = v + (η p - F (p, g p)) by abel]
    linarith [norm_add_le v (η p - F (p, g p)), hclose p hp, mem_closedBall_zero_iff.1 hv, hρ.2,
      hρ.1]
  have hband : ∀ (p : ℝ × ℝ), R' < |p.2| → (p ∈ P ↔ p.1 ∈ Ioo (-δ') (1 + δ')) := fun p hp => by
    refine ⟨fun hm => hm.1.1, fun hs => ⟨⟨hs, mem_univ _⟩, fun v hv => ?_⟩⟩
    rw [hηfar p hp.le, add_zero]
    have hs' : p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) :=
      ⟨by linarith [hs.1, hδ'.2], by linarith [hs.2, hδ'.2]⟩
    have hvb : v ∈ closedBall (0 : Fin d → ℂ) ρ₁ :=
      closedBall_subset_closedBall (by linarith [hρ.2, hρ.1]) hv
    rcases lt_abs.1 hp with ht | ht
    · exact hballs 2 p ⟨hs', show R < p.2 by linarith⟩ (fun h' => absurd h' (by decide)) v hvb
    · exact hballs 0 p ⟨hs', show p.2 < -R by linarith⟩ (fun h' => absurd h' (by decide)) v hvb
  have hedge' : ∀ j, ∀ p ∈ openEdge j, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
      Φ (p, v + η p) ∈ T j ↔ v ∈ realVectors d := fun j p hp v hv => by
    have hps := (openEdge_subset j hp).2
    have hin : v + η p ∈ closedBall (F (p, g p)) ρ₁ := by
      rw [mem_closedBall, dist_eq_norm, show v + η p - F (p, g p) = v + (η p - F (p, g p)) by abel]
      linarith [norm_add_le v (η p - F (p, g p)), hclose p hps, mem_ball_zero_iff.1 hv, hρ.2, hρ.1]
    rw [(htube p hps _ hin).2 j hp]
    exact forall_congr' fun k => by simp [hreal j p hp k]
  -- the family
  set V' : Set ((ℝ × ℝ) × (Fin d → ℂ)) := P ×ˢ ball 0 ρ
  have hV'o : IsOpen V' := hP.prod isOpen_ball
  have hTV : ∀ r ∈ V', (r.1, r.2 + η r.1) ∈ V := fun r hr =>
    hr.1.2 r.2 (ball_subset_closedBall hr.2)
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => F q - η q.1) O :=
    h.contMDiffOn.sub (hηs.contMDiff.comp contMDiff_fst).contMDiffOn
  set W' : Set ((ℝ × ℝ) × X) := W ∩ (fun q => (q.1, F q - η q.1)) ⁻¹' V'
  have hW'o : IsOpen W' := (continuous_fst.continuousOn.prodMk
    (hΨ.continuousOn.mono hWO)).isOpen_inter_preimage hWo hV'o
  have hl : ∀ r ∈ V', (r.1, Φ (r.1, r.2 + η r.1)) ∈ W' ∧
      F (r.1, Φ (r.1, r.2 + η r.1)) - η r.1 = r.2 := fun r hr => by
    obtain ⟨h1, h2⟩ := hright _ (hTV r hr)
    have h3 : F (r.1, Φ (r.1, r.2 + η r.1)) - η r.1 = r.2 := by
      rw [show F (r.1, Φ (r.1, r.2 + η r.1)) = r.2 + η r.1 from h2, add_sub_cancel_right]
    refine ⟨⟨h1, ?_⟩, h3⟩
    show (r.1, F (r.1, Φ (r.1, r.2 + η r.1)) - η r.1) ∈ V'
    rw [h3]
    exact hr
  have hΦ's : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun r => Φ (r.1, r.2 + η r.1)) V' :=
    hΦs.comp (contDiff_fst.prodMk (contDiff_snd.add (hηs.comp contDiff_fst))).contMDiff.contMDiffOn
      hTV
  -- the zero section at a vertex
  have hzero : ∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, η p = 0 → Φ (p, 0 + η p) = vert k := by
    intro k p hp h0
    have hw := (hleft _ (hend k p hp _ (hd.mem_source k))).2
    rw [h.value_end k p hp _ (hd.mem_source k), hd.chart_zero, map_zero] at hw
    rw [h0, add_zero]
    exact hw
  have hstatic : ∀ k, ∀ (r : (ℝ × ℝ) × (Fin d → ℂ)) (p : ℝ × ℝ), r ∈ V' →
      r.1 ∈ triangleEnd Ω R δ ε k → p ∈ triangleEnd Ω R δ ε k → p ∈ P → η r.1 = 0 → η p = 0 →
      endAbscissa κ k r.1 = endAbscissa κ k p →
      (p, r.2) ∈ V' ∧ Φ (r.1, r.2 + η r.1) = Φ (p, r.2 + η p) := by
    intro k r p hr hrk hpk hpP h1 h2 hab
    refine ⟨⟨hpP, hr.2⟩, ?_⟩
    have hV := hTV r hr
    rw [h1, add_zero] at hV ⊢
    rw [h2, add_zero]
    exact (h.inverse_static hWO hright hleft hend hrk hpk (h.static_end k _ hrk _ hpk hab) hV).2
  have hwide : ∀ p ∈ P, p.1 ∈ Ioo (-δ) (1 + δ) := fun p hp =>
    ⟨by linarith [hp.1.1.1, hδ'.2, h.delta_pos], by linarith [hp.1.1.2, hδ'.2, h.delta_pos]⟩
  refine ⟨fun r => Φ (r.1, r.2 + η r.1), fun q => F q - η q.1, W', P, a / 4,
    by linarith [ha.1],
    { radius_pos := hρ.1
      time_nonneg := by linarith
      isOpen_source := hV'o
      isOpen_target := hW'o
      subset_source := prod_mono hPs Subset.rfl
      contMDiffOn := hΦ's
      isInvertible := fun r hr => ?_
      contMDiffOn_inverse := hΨ.mono fun q hq => hWO hq.1
      left_inv := hl
      right_inv := fun q hq => ⟨hq.2, by simpa using (hleft q hq.1).2⟩
      static_pos := fun r t hr h1 h2 => ?_
      static_neg := fun r t hr h1 h2 => ?_
      static_corner := fun r p hr hrs hps h1 h2 hab => ?_
      zero_pos := fun p hp h1 => ?_
      zero_neg := fun p hp h1 => ?_
      zero_corner := fun p hp h1 => ?_
      edge_one := fun t v hv => hedge' 0 (1, t) (by simp [openEdge]) v hv
      edge_lower := fun t ht v hv => hedge' 1 (0, t) (by simp [openEdge, ht]) v hv
      edge_upper := fun t ht v hv => hedge' 2 (0, t) (by simp [openEdge, ht]) v hv },
    hP, fun q hq hn => ⟨hWO hq.1, by simp [hηnear q.1 hn]⟩,
    fun p hp hle => hcorner p hp (hle.trans_lt (neg_lt_neg hR'M.2)), fun p hp => ?_⟩
  · refine GLUA.isInvertible_fibreDeriv h.isOpen hΨ
      ((hΦ's.contMDiffAt (hV'o.mem_nhds hr)).mdifferentiableAt (by simp)) (hWO (hl r hr).1.1) ?_
    filter_upwards [(Continuous.prodMk_right r.1).continuousAt.preimage_mem_nhds
      (hV'o.mem_nhds hr)] with v hv
    exact (hl _ hv).2
  · exact hstatic 2 r (r.1.1, t) hr ⟨hwide _ hr.1, show R < r.1.2 by linarith⟩
      ⟨hwide r.1 hr.1, show R < t by linarith⟩
      ((hband _ (lt_abs.2 (Or.inl h2))).2 hr.1.1.1) (hηfar _ (h1.le.trans (le_abs_self _)))
      (hηfar _ (h2.le.trans (le_abs_self _))) rfl
  · exact hstatic 0 r (r.1.1, t) hr ⟨hwide _ hr.1, show r.1.2 < -R by linarith⟩
      ⟨hwide r.1 hr.1, show t < -R by linarith⟩
      ((hband _ (lt_abs.2 (Or.inr (show R' < -t by linarith)))).2 hr.1.1.1)
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -r.1.2 by linarith))))
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -t by linarith)))) rfl
  · obtain ⟨hre, hr0⟩ := hdeep _ hrs h1
    obtain ⟨hpe, hp0⟩ := hdeep _ hps h2
    exact hstatic 1 r p hr hre hpe (hPs hps) hr0 hp0
      (show κ r.1 = κ p by rw [h.abscissa _ hrs, h.abscissa _ hps, hab])
  · exact hzero 2 p ⟨hwide _ hp.1, show R < p.2 by linarith⟩
      (hηfar _ (h1.le.trans (le_abs_self _)))
  · exact hzero 0 p ⟨hwide _ hp.1, show p.2 < -R by linarith⟩
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -p.2 by linarith))))
  · obtain ⟨hpe, hp0⟩ := hdeep _ hp h1
    exact hzero 1 p hpe hp0
  · have hn : ‖F (p, g p) - η p‖ ≤ ρ / 4 := norm_sub_rev (η p) _ ▸ hclose p hp
    exact ⟨⟨hgW p hp, ⟨hPs hp, mem_ball_zero_iff.2 (hn.trans_lt (by linarith [hρ.1]))⟩⟩, hn⟩

end FarFloer.Signs

end
