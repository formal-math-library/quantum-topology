/-
The change of coordinates between two charts about a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartShift
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurnedChart

/-!
# The change of coordinates near a closed orbit

Two fibred charts about one closed orbit differ near the cylinder over it by a change of coordinates
that is invariant under translation. Along the cylinder its differential takes the planes across it
to each other and is multiplication by complex numbers there.

## Main definitions

* `EmbeddedContact.Ends.IsTransition K K' δ c G τ`: the map `τ` is such a change of coordinates.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_isTransition`
-/

open Complex Filter Function Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ Φ' : ℝ × ℝ × ℂ → ℝ × M}

/-- The differential of the change of coordinates takes one structure to the other. -/
theorem IsFibredChart.exists_transitionDeriv (hΦ : IsFibredChart α X σ C K Φ)
    (hΦ' : IsFibredChart α X σ C K' Φ') {τ : ℝ × ℂ → ℝ × ℝ × ℂ} {q : ℝ × ℂ}
    (hτ : DifferentiableAt ℝ τ q) (hq : ‖q.2‖ < 1) (hτq : ‖(τ q).2.2‖ < 1)
    (h : ∀ᶠ q in 𝓝 q, ∀ s, Φ' (s, q) = Φ (τ q + (s, 0, 0))) :
    ∃ L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ, Injective L ∧ L.comp (K' q) = (K (τ q).2).comp L ∧
      ∀ v, L v = fderiv ℝ τ q v.2 + (v.1, 0, 0) := by
  let L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ := (fderiv ℝ τ q).comp (.snd ℝ ℝ (ℝ × ℂ)) +
    (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℂ)).comp (.fst ℝ ℝ (ℝ × ℂ))
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℂ => τ p.2 + (p.1, 0, 0)) L (0, q) :=
    (hτ.hasFDerivAt.comp ((0 : ℝ), q) hasFDerivAt_snd).add
      ((ContinuousLinearMap.inl ℝ ℝ (ℝ × ℂ)).hasFDerivAt.comp ((0 : ℝ), q) hasFDerivAt_fst)
  have h2 : Φ' =ᶠ[𝓝 (0, q)] fun p => Φ (τ p.2 + (p.1, 0, 0)) :=
    (continuous_snd.continuousAt.eventually h).mono fun p hp => hp p.1
  have h3 : chartDeriv Φ' (0, q) = (chartDeriv Φ (τ q)).comp L := by
    have h4 := chartDeriv_comp_map hΦ.contMDiff h1
    simp only [Prod.mk_zero_zero, add_zero] at h4
    rw [← h4]
    exact congrArg₂ ContinuousLinearMap.prod (h2.fun_comp Prod.fst).fderiv_eq
      (h2.fun_comp Prod.snd).mfderiv_eq
  refine ⟨L, ?_, ?_, fun v => rfl⟩
  · have h4 := hΦ'.injective_chartDeriv (0, q) hq
    rw [h3] at h4
    exact Injective.of_comp (f := chartDeriv Φ (τ q)) h4
  · refine ContinuousLinearMap.ext fun v => hΦ.injective_chartDeriv _ hτq ?_
    have h4 := DFunLike.congr_fun (hΦ'.chartDeriv_comp (0, q) hq) v
    have h5 := DFunLike.congr_fun (hΦ.chartDeriv_comp (τ q) hτq) (L v)
    have h6 : Φ' (0, q) = Φ (τ q) := by simpa [Prod.mk_zero_zero] using h.self_of_nhds 0
    rw [h3, h6] at h4
    exact h4.trans h5.symm

/-- The map `τ` changes coordinates near a closed orbit with the structure `K'` into coordinates
with the structure `K`. It shifts the angle on the orbit by `c`, and there it multiplies the
directions across the orbit by `G`. -/
structure IsTransition (K K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (δ c : ℝ) (G : ℝ → ℂ)
    (τ : ℝ × ℂ → ℝ × ℝ × ℂ) : Prop where
  contDiffAt (q : ℝ × ℂ) : ‖q.2‖ < δ → ContDiffAt ℝ ∞ τ q
  map_add_one (q : ℝ × ℂ) : ‖q.2‖ < δ → τ (q + (1, 0)) = τ q + (0, 1, 0)
  map_zero (t : ℝ) : τ (t, 0) = (0, t + c, 0)
  fderiv_field (q : ℝ × ℂ) : ‖q.2‖ < δ →
    (fderiv ℝ τ q (K' q (1, 0, 0)).2).2.2 = (K (τ q).2 (1, 0, 0)).2.2
  fderiv_zero (t : ℝ) (v : ℝ × ℂ) : (fderiv ℝ τ (t, 0) v).2.2 = G t * v.2
  ne_zero (t : ℝ) : G t ≠ 0

/-- Points with small coordinates in one chart have coordinates in the other. -/
theorem IsFibredChart.exists_coordinates (hΦ : IsFibredChart α X σ C K Φ)
    (hΦ' : IsFibredChart α X σ C K' Φ') : ∃ (δ c : ℝ) (τ : ℝ × ℂ → ℝ × ℝ × ℂ), 0 < δ ∧
      (∀ t, τ (t, 0) = (0, t + c, 0)) ∧ ∀ q : ℝ × ℂ, ‖q.2‖ < δ → ContDiffAt ℝ ∞ τ q ∧
        τ (q + (1, 0)) = τ q + (0, 1, 0) ∧ ‖(τ q).2.2‖ < 1 / 2 ∧
          ∀ s, Φ' (s, q) = Φ (τ q + (s, 0, 0)) := by
  obtain ⟨c, hc⟩ := hΦ.exists_shift hΦ'
  have h1 (θ : ℝ) (a : ℝ × ℝ × ℂ) : Φ ((0, θ + 1, 0) + a) = Φ ((0, θ, 0) + a) := by
    rw [← hΦ.map_add_one ((0, θ, 0) + a), add_right_comm]
    simp
  have h2 (θ : ℝ) (w : ℂ) : Φ' (0, θ + 1, w) = Φ' (0, θ, w) := by
    rw [← hΦ'.map_add_one (0, θ, w)]
    simp
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ, ∃ a, ‖a - (0, c, 0)‖ < 1 / 2 ∧
      Φ ((0, θ, 0) + a) = Φ' (0, θ, w) := by
    refine eventually_forall_of_periodic (fun θ => ?_) fun w θ => by simp only [h1, h2]
    have h4 : Continuous fun x : ℂ × ℝ => Φ' (0, x.2, x.1) :=
      hΦ'.contMDiff.continuous.comp (by fun_prop)
    have h5 : Φ '' Metric.ball (0, θ + c, 0) (1 / 4) ∈ 𝓝 (Φ' (0, θ, 0)) := by
      rw [hc, ← hΦ.map_nhds_eq (by simp)]
      exact image_mem_map (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [h4.continuousAt.eventually_mem h5, continuous_snd.continuousAt.eventually_mem
      (Metric.ball_mem_nhds θ (by norm_num : (0 : ℝ) < 1 / 4))] with x ⟨p, hp, hpx⟩ hx
    refine ⟨p - (0, x.2, 0), ?_, by rw [add_sub_cancel, hpx]⟩
    have h6 : p - (0, x.2, 0) - (0, c, 0) = (p - (0, θ + c, 0)) - (0, x.2 - θ, 0) := by
      ext <;> simp
      ring
    have h7 : ‖((0, x.2 - θ, 0) : ℝ × ℝ × ℂ)‖ < 1 / 4 := by
      simpa [Prod.norm_def, Real.dist_eq] using hx
    rw [h6]
    linarith [norm_sub_le (p - (0, θ + c, 0)) (0, x.2 - θ, 0), mem_ball_iff_norm.1 hp]
  have h5 {a : ℝ × ℝ × ℂ} (ha : ‖a - (0, c, 0)‖ < 1 / 2) :
      |a.2.1 - c| < 1 / 2 ∧ ‖a.2.2‖ < 1 / 2 := by
    simpa [Prod.norm_def] using (max_lt_iff.1 ha).2
  have h4 {θ : ℝ} {a b : ℝ × ℝ × ℂ} (ha : ‖a - (0, c, 0)‖ < 1 / 2) (hb : ‖b - (0, c, 0)‖ < 1 / 2)
      (h : Φ ((0, θ, 0) + a) = Φ ((0, θ, 0) + b)) : a = b := by
    obtain ⟨k, hk⟩ := hΦ.exists_eq_add _ _ (by simpa using (h5 ha).2.trans one_half_lt_one)
      (by simpa using (h5 hb).2.trans one_half_lt_one) h
    rw [add_assoc, add_right_inj] at hk
    have h6 : (k : ℝ) = b.2.1 - a.2.1 := by simp [hk]
    have h7 : |(k : ℝ)| < 1 := by
      rw [h6, abs_lt]
      constructor <;> linarith [abs_lt.1 (h5 ha).1, abs_lt.1 (h5 hb).1]
    rw [hk, (Int.abs_lt_one_iff.1 (by exact_mod_cast h7) : k = 0)]
    simp
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h3
  choose! a ha using h3
  refine ⟨δ, c, fun q => (0, q.1, 0) + a q.2 q.1, hδ, fun t => ?_,
    fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h6 := h4 (θ := t) (a := (0, c, 0)) (by simp) (ha 0 (Metric.mem_ball_self hδ) t).1
      (by rw [(ha 0 (Metric.mem_ball_self hδ) t).2, hc]; simp)
    simp [← h6]
  · have h6 : Φ ((0, q.1, 0) + a q.2 q.1) = Φ' (0, q) := (ha q.2 (mem_ball_zero_iff.2 hq) q.1).2
    have hl := hΦ.isLocalDiffeomorphAt (p := (0, q.1, 0) + a q.2 q.1)
      (by simpa using (h5 (ha q.2 (mem_ball_zero_iff.2 hq) q.1).1).2.trans one_half_lt_one)
    have h7 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun q => Φ' (0, q)) q :=
      (hΦ'.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff).contMDiffAt
    have h8 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞ (fun q => hl.localInverse (Φ' (0, q))) q :=
      ContMDiffAt.comp q (h6 ▸ hl.localInverse_contMDiffAt) h7
    have h9 : hl.localInverse (Φ' (0, q)) = (0, q.1, 0) + a q.2 q.1 :=
      h6 ▸ hl.localInverse_left_inv hl.localInverse_mem_target
    have h10 : ∀ᶠ q' in 𝓝 q, ‖hl.localInverse (Φ' (0, q')) - (0, q'.1, 0) - (0, c, 0)‖ < 1 / 2 := by
      refine ((h8.continuousAt.sub (by fun_prop)).sub_const _).norm.eventually_lt
        continuousAt_const ?_
      change ‖hl.localInverse (Φ' (0, q)) - (0, q.1, 0) - (0, c, 0)‖ < 1 / 2
      rw [h9, add_sub_cancel_left]
      exact (ha q.2 (mem_ball_zero_iff.2 hq) q.1).1
    have h11 : ∀ᶠ x in 𝓝 (Φ' (0, q)), Φ (hl.localInverse x) = x :=
      h6 ▸ hl.localInverse_eventuallyEq_right
    refine h8.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h10, h7.continuousAt.eventually h11,
      continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq] with q' h10 h11 hq'
    have h12 := ha q'.2 (mem_ball_zero_iff.2 hq') q'.1
    exact eq_sub_iff_add_eq'.1 (h4 (θ := q'.1) h12.1 h10
      (h12.2.trans (by rw [add_sub_cancel, h11])))
  · have h6 := ha q.2 (mem_ball_zero_iff.2 hq)
    have h7 : a q.2 (q.1 + 1) = a q.2 q.1 := h4 (θ := q.1) (h6 _).1 (h6 _).1
      (by rw [← h1, (h6 _).2, (h6 _).2, h2])
    ext <;> simp [h7, add_right_comm]
  · simpa using (h5 (ha q.2 (mem_ball_zero_iff.2 hq) q.1).1).2
  · intro s
    obtain ⟨γ, T, hγ, -, h0, hr⟩ := hΦ.exists_isReebOrbit
    obtain ⟨γ', T', hγ', -, h0', hr'⟩ := hΦ'.exists_isReebOrbit
    have h6 : T' = T := by simpa [h0, h0'] using congrArg Prod.fst (hc 1 0)
    have h7 : Φ' (s, q) = Φ' ((0, q) + (s, 0, 0)) := by simp [Prod.mk_zero_zero]
    rw [h7, hr', hr, (ha q.2 (mem_ball_zero_iff.2 hq) q.1).2, h6]

/-- **The change of coordinates** between two charts about one orbit. -/
theorem IsFibredChart.exists_isTransition (hΦ : IsFibredChart α X σ C K Φ)
    (hΦ' : IsFibredChart α X σ C K' Φ') : ∃ (δ c : ℝ) (G : ℝ → ℂ) (τ : ℝ × ℂ → ℝ × ℝ × ℂ),
      0 < δ ∧ IsTransition K K' δ c G τ ∧
        ∀ q : ℝ × ℂ, ‖q.2‖ < δ → ‖(τ q).2.2‖ < 1 / 2 ∧ ∀ s, Φ' (s, q) = Φ (τ q + (s, 0, 0)) := by
  obtain ⟨δ, c, τ, hδ, h0, h⟩ := hΦ.exists_coordinates hΦ'
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  have h1 (q : ℝ × ℂ) (hq : ‖q.2‖ < min δ 1) : ∃ L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ, Injective L ∧
      L.comp (K' q) = (K (τ q).2).comp L ∧ ∀ v, L v = fderiv ℝ τ q v.2 + (v.1, 0, 0) := by
    have hq' := hq.trans_le (min_le_left _ _)
    refine hΦ.exists_transitionDeriv hΦ' ((h q hq').1.differentiableAt (by simp))
      (hq.trans_le (min_le_right _ _)) ((h q hq').2.2.1.trans one_half_lt_one) ?_
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq'] with q hq
    exact (h q hq).2.2.2
  have h2 (t : ℝ) : fderiv ℝ τ (t, 0) (1, 0) = (0, 1, 0) := by
    have h2 := ((h (t, 0) (by simpa using hδ)).1.differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    refine h2.unique (HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall h0))
    exact (hasDerivAt_const t 0).prodMk (((hasDerivAt_id t).add_const c).prodMk
      (hasDerivAt_const t 0))
  have h3 (θ : ℝ) (v : ℝ × ℝ × ℂ) : (K (θ, 0) v).2.2 = I * v.2.2 := by
    have h3 : v = v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0) + (0, 0, v.2.2) := by ext <;> simp
    rw [h3, map_add, map_add, map_smul, map_smul, hΦ.apply_height, hΦ.apply_angle, hΦ.apply_normal]
    simp
  have h4 (t : ℝ) (z : ℂ) : (fderiv ℝ τ (t, 0) (0, I * z)).2.2 =
      I * (fderiv ℝ τ (t, 0) (0, z)).2.2 := by
    obtain ⟨L, -, h4, h5⟩ := h1 (t, 0) (by simpa using hδ')
    have h6 := congrArg (fun x => x.2.2) (DFunLike.congr_fun h4 (0, 0, z))
    simp only [ContinuousLinearMap.comp_apply, hΦ'.apply_fibre, h0, h3, h5] at h6
    simpa using h6
  refine ⟨min δ 1, c, fun t => (fderiv ℝ τ (t, 0) (0, 1)).2.2, τ, hδ', ⟨fun q hq => ?_,
    fun q hq => ?_, h0, fun q hq => ?_, fun t v => ?_, fun t ht => ?_⟩, fun q hq => ?_⟩
  · exact (h q (hq.trans_le (min_le_left _ _))).1
  · exact (h q (hq.trans_le (min_le_left _ _))).2.1
  · obtain ⟨L, -, h5, h6⟩ := h1 q hq
    have h7 := congrArg (fun x => x.2.2) (DFunLike.congr_fun h5 (1, 0, 0))
    simp only [ContinuousLinearMap.comp_apply, h6] at h7
    simpa [Prod.mk_zero_zero] using h7
  · have h5 : v = v.1 • (1, 0) + v.2.re • (0, 1) + v.2.im • (0, I * 1) := by ext <;> simp
    nth_rw 1 [h5]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h2]
    simp only [Prod.snd_add, Prod.smul_snd, h4, real_smul]
    linear_combination (fderiv ℝ τ (t, 0) (0, 1)).2.2 * re_add_im v.2
  · obtain ⟨L, h5, -, h6⟩ := h1 (t, 0) (by simpa using hδ')
    obtain ⟨⟨a, b, β⟩, h7⟩ : ∃ u, fderiv ℝ τ (t, 0) (0, 1) = u := ⟨_, rfl⟩
    obtain rfl : β = 0 := by simpa [h7] using ht
    have h8 : L (0, 0, 1) = L (a, b, 0) := by
      have h8 : ((b, 0) : ℝ × ℂ) = b • (1, 0) := by simp
      rw [h6, h6, h7, h8, map_smul, h2]
      simp
    simpa using congrArg (fun x => x.2.2) (h5 h8)
  · exact (h q (hq.trans_le (min_le_left _ _))).2.2

end EmbeddedContact.Ends
