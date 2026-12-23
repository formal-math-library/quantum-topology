/-
The two phases of the half-line at a broken pair.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedEndSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairHalfLine

/-!
# The phases of the half-line at a broken pair

The velocity along a half-line at a broken pair is near those of the two pieces on windows about
the times `0` and `2 T`.  The phases of the points for this velocity on such windows, one with
positive weighted squares for both pieces, move as those of the pieces: the one at `2 T` grows at
a positive rate with the length, the one at `0` arbitrarily slowly, as the translations and the
corrections are slow.

## Main results

* `FarTopology.InstantonClosed.eventually_norm_vectorField_timeTranslate_sub_le`: the velocities.
* `FarTopology.InstantonClosed.exists_late_phase_growth`: the phase at the second piece.
* `FarTopology.InstantonClosed.eventually_abs_early_phase_sub_le`: the phase at the first piece.
* `FarTopology.InstantonClosed.exists_pairPhases`: the window and the clauses on the phases.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {Z P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {τ : ℝ → ℝ}
  {α β γ : Form M} {A L : ℝ → Form M} {ρ : ℝ → ℝ} {R T₁ : ℝ}

omit [CompactSpace M] in
/-- The velocity of a trajectory is the vector field along it. -/
theorem velocity_snd_of_isFlowLine (hA : InstantonFloer.Closed.IsFlowLine P π α β A) (t : ℝ) :
    (velocity A t).2 = vectorField P π (A t) :=
  formVelocity_of_isFlowLine hA t

/-- **The velocities of moved trajectories.**  Velocities near that of a trajectory on windows
about `a T` stay so when the times are moved by amounts tending to zero. -/
theorem eventually_norm_vectorField_timeTranslate_sub_le
    (hL : InstantonFloer.Closed.IsFlowLine P π β γ L) {a : ℝ → ℝ}
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) (a T + t)) i y - vectorField P π (L t) i y‖ ≤ ε)
    (hτ : Tendsto τ atTop (𝓝 0)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i y,
      ‖vectorField P π (pathForm (timeTranslate (τ T) (Z T)) (a T + s)) i y -
        vectorField P π (L s) i y‖ ≤ ε := by
  have hv := fun i => continuous_vectorField_path P π hL.2.1 hL.1 i
  obtain ⟨u, hu, huv⟩ : ∃ u : ℝ → C(M, Fin 3 → ℍ[ℝ]), Continuous u ∧
      ∀ s x i, u s x i = vectorField P π (L s) i x :=
    ⟨_, (ContinuousMap.curry ⟨fun p : ℝ × M => fun i => vectorField P π (L p.1) i p.2,
      continuous_pi hv⟩).continuous, fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).uniformContinuousOn_of_continuous
      hu.continuousOn) (ε / 2) (half_pos hε)
  filter_upwards [hvel (R + 1) (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hτ (min δ 1) (lt_min hδ one_pos)] with T hT hd s hs i y
  rw [Real.dist_eq, sub_zero] at hd
  have h1 := abs_lt.1 (hd.trans_le (min_le_right δ 1))
  have hs' : s + τ T ∈ Icc (-(R + 1)) (R + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hu' := hunif (s + τ T) hs' s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact hd.trans_le (min_le_left _ _))
  rw [dist_eq_norm] at hu'
  have h2 := ((norm_le_pi_norm _ i).trans ((u (s + τ T) - u s).norm_coe_le_norm y)).trans hu'.le
  simp only [ContinuousMap.sub_apply, Pi.sub_apply, huv] at h2
  rw [pathForm_timeTranslate, add_assoc]
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (vectorField P π (pathForm (Z T) (a T + (s + τ T))) i y) (vectorField P π (L (s + τ T)) i y)
    (vectorField P π (L s) i y), hT _ hs' i y]

/-- **Phases on a window are bounded by the paths there**, at any centre, where the field is
bounded. -/
theorem exists_abs_neckPhase_one_le (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0) (K : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (t δ : ℝ) (W : ℝ → Form M) (F : C(ℝ × M, Fin 3 → ℍ[ℝ])), 0 ≤ δ →
      (∀ s, |s| ≤ R → ∀ i x, ‖W (t + s) i x‖ ≤ K) →
      (∀ s, |s| ≤ R → ∀ x, ‖F (t + s, x)‖ ≤ δ) →
        |neckPhase e ρ 1 (fun _ => W) t F| ≤ C * δ := by
  refine ⟨(∫ s, |ρ s|) * (3 * |K| * (Manifold.frameVolume e.toFun).real univ),
    mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity),
    fun t δ W F hδ hW hF => ?_⟩
  have hint : Integrable fun s => |ρ s| :=
    (hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h)))).abs
  simp only [neckPhase, one_mul, neg_mul, abs_neg]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (hint.mul_const (3 * δ * |K| * (Manifold.frameVolume e.toFun).real univ))
    (ae_of_all _ fun s => ?_)).trans_eq ?_
  · have h := abs_mul_l2Inner_le (f := e) hρs (κ := 0) (V := fun _ r => W (t + r)) (K := |K|)
      (fun _ r hr i x => by simpa using (hW r hr i x).trans (le_abs_self K)) 0 s hδ
      (u := pathForm F (t + s)) fun hs i x => (norm_le_pi_norm _ i).trans (hF s hs x)
    simpa using h
  rw [integral_mul_const]
  ring

/-- **The phase at the second piece grows.**  Where the field is near the velocity of that piece
on the windows about `2 T`, slow corrections leave it a positive rate in the length. -/
theorem exists_late_phase_growth (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hL : InstantonFloer.Closed.IsFlowLine P π β γ L)
    (hpos : 0 < ∫ s, ρ s * l2Inner e (vectorField P π (L s)) (vectorField P π (L s)))
    {V : ℝ → ℝ → Form M} (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V T (2 * T + s) i x - vectorField P π (L s) i x‖ ≤ ε)
    {E : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue β A L T (t - T) i x)
    (hcorr : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ x,
      ‖(E (T + Δ) (2 * T + s, x) - P₀ (T + Δ) (2 * T + s, x)) -
        (E T (2 * T + s, x) - P₀ T (2 * T + s, x))‖ ≤ ε * Δ) :
    ∃ k > 0, ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, k * (T' - T) ≤
      neckPhase e ρ 1 (fun _ => V T) (2 * T) (E T') -
        neckPhase e ρ 1 (fun _ => V T) (2 * T) (E T) := by
  have hv := fun i => continuous_vectorField_path P π hL.2.1 hL.1 i
  choose Kv hKv using fun i => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv i).continuousOn
  obtain ⟨η₀, k, hη₀, hk, hmove⟩ := exists_neckPhase_growth (f := e) hρ hρs hV
    (two_ne_zero : (2 : ℝ) ≠ 0) (A := L) (v := fun s => vectorField P π (L s))
    (fun s i x => by
      simpa only [← formVelocity_of_isFlowLine hL] using
        hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine hL) s i x) hv hpos hVv one_pos
    (eventually_spliced_window_right 1 R hP)
  obtain ⟨C, hC, hbd⟩ := exists_abs_neckPhase_one_le (e := e) hρ hρs ((∑ i, |Kv i|) + 1)
  refine ⟨k / 4, by positivity, ?_⟩
  filter_upwards [hmove, hVv 1 one_pos, hcorr (k / (4 * (C + 1))) (by positivity)]
    with T hm hVK hc
  filter_upwards [Ioc_mem_nhdsGT (show T < T + min η₀ 1 by linarith [lt_min hη₀ one_pos])]
    with T' hT'
  obtain ⟨Δ, rfl⟩ : ∃ Δ, T' = T + Δ := ⟨T' - T, by ring⟩
  have hΔ : 0 < Δ := by linarith [hT'.1]
  have hΔ0 : Δ ≤ η₀ := by linarith [hT'.2, min_le_left η₀ 1]
  have hΔ1 : Δ ≤ 1 := by linarith [hT'.2, min_le_right η₀ 1]
  have hhalf : ∀ F, neckPhase e ρ 1 (fun _ => V T) (2 * T) F = neckPhase e ρ 2 V T F / 2 :=
    fun F => by simp only [neckPhase, one_mul]; ring
  set D := (E (T + Δ) - P₀ (T + Δ)) - (E T - P₀ T)
  have hD := hbd (2 * T) (k / (4 * (C + 1)) * Δ) (V T) D (by positivity) (fun s hs i x => by
      linarith [norm_le_norm_add_norm_sub' (V T (2 * T + s) i x) (vectorField P π (L s) i x),
        hVK s (abs_le.1 hs) i x, hKv i (s, x) ⟨abs_le.1 hs, mem_univ x⟩, le_abs_self (Kv i),
        Finset.single_le_sum (f := fun i => |Kv i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)])
    fun s hs x => by
      simpa only [D, ContinuousMap.sub_apply] using hc Δ ⟨hΔ.le, hΔ1⟩ s (abs_le.1 hs) x
  have hgrow : k * Δ ≤ neckPhase e ρ 2 V T (P₀ (T + Δ)) - neckPhase e ρ 2 V T (P₀ T) :=
    le_of_mul_le_mul_left (by linarith [hm Δ ⟨by linarith, hΔ0⟩, sq Δ]) hΔ
  simp only [D, hhalf, neckPhase_sub hρ hρs hV] at hD
  have hCk : C * (k / (4 * (C + 1)) * Δ) ≤ k / 4 * Δ := by
    rw [← mul_assoc, mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hk hΔ]
  rw [hhalf, hhalf, add_sub_cancel_left]
  linarith [(abs_le.1 hD).1]

/-- **The phase at the first piece stays.**  Translated by slowly changing times, trajectories
slowly moving away from the spliced paths move slowly on windows about the time `0`. -/
theorem eventually_abs_early_phase_sub_le (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hA : InstantonFloer.Closed.IsFlowLine P π α β A)
    (hflow : ∀ T, T₁ ≤ T → ∃ a b, InstantonFloer.Closed.IsFlowLine P π a b (pathForm (Z T)))
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue β A L T (t - T) i x)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ)
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y - vectorField P π (A t) i y‖ ≤ ε)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hτs : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ) - τ T| ≤ ε * Δ)
    {E : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} (hE : ∀ T, T₁ ≤ T → E T = timeTranslate (τ T) (Z T))
    {V : ℝ → ℝ → Form M} (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V T s i x - vectorField P π (A s) i x‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, |neckPhase e ρ 1 (fun _ => V T) 0 (E T') -
      neckPhase e ρ 1 (fun _ => V T) 0 (E T)| ≤ ε * (T' - T) := by
  have hv := fun i => continuous_vectorField_path P π hA.2.1 hA.1 i
  choose Kv hKv using fun i => ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv i).continuousOn
  have hK : ∀ s ∈ Icc (-(R + 1)) (R + 1), ∀ i x,
      ‖vectorField P π (A s) i x‖ ≤ ∑ i, |Kv i| := fun s hs i x =>
    ((hKv i (s, x) ⟨hs, mem_univ x⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |Kv i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  set K := (∑ i, |Kv i|) + 1
  have hK0 : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => abs_nonneg _) one_pos
  obtain ⟨C, hC, hbd⟩ := exists_abs_neckPhase_one_le (e := e) hρ hρs K
  set ε' := ε / ((C + 1) * (K + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hτ 1 one_pos)
  filter_upwards [hslow ε' hε', hτs ε' hε', hvel (R + 1) 1 one_pos, hVv 1 one_pos,
    eventually_ge_atTop (max T₁ T₂), eventually_ge_atTop (R + 3)] with T hs hds hv1 hV1 hT hTR
  filter_upwards [Ioc_mem_nhdsGT (lt_add_one T)] with T' hT'
  obtain ⟨Δ, rfl⟩ : ∃ Δ, T' = T + Δ := ⟨T' - T, by ring⟩
  have hΔ : Δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hT'.1], by linarith [hT'.2]⟩
  have hT₁T : T₁ ≤ T := (le_max_left _ _).trans hT
  have hnear : ∀ r, T₂ ≤ r → |τ r| < 1 := fun r hr => by simpa [Real.dist_eq] using hT₂ r hr
  have hτ1 := abs_lt.1 (hnear T ((le_max_right _ _).trans hT))
  have hτ2 := abs_lt.1 (hnear (T + Δ) (by linarith [le_max_right T₁ T₂, hΔ.1]))
  have hD := hbd 0 ((K + 1) * ε' * Δ) (V T) (E (T + Δ) - E T)
    (mul_nonneg (by positivity) hΔ.1) (fun s hs i x => by
      rw [zero_add]
      linarith [norm_le_norm_add_norm_sub' (V T s i x) (vectorField P π (A s) i x),
        hV1 s (abs_le.1 hs) i x, hK s ⟨by linarith [(abs_le.1 hs).1],
          by linarith [(abs_le.1 hs).2]⟩ i x]) fun s hsR x => ?_
  · rw [neckPhase_sub hρ hρs (fun _ => hV T)] at hD
    refine hD.trans ?_
    rw [add_sub_cancel_left, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.1
    rw [mul_assoc, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε (add_pos hK0 one_pos)]
  obtain ⟨hs1, hs2⟩ := abs_le.1 hsR
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hΔ.1)).2 fun i => ?_
  set r := s + τ (T + Δ)
  -- the spliced paths do not move there
  have e0 : P₀ (T + Δ) (r, x) i = P₀ T (r, x) i := by
    rw [hP, hP, preglue_of_le _ _ _ _ (by linarith [hΔ.1]), preglue_of_le _ _ _ _ (by linarith)]
    simp only [sub_add_cancel]
  have e1 := (norm_le_pi_norm _ i).trans (hs Δ hΔ (r, x))
  rw [show ((Z (T + Δ) (r, x) - P₀ (T + Δ) (r, x)) - (Z T (r, x) - P₀ T (r, x))) i =
    Z (T + Δ) (r, x) i - Z T (r, x) i by simp only [Pi.sub_apply, e0]; abel] at e1
  have e2 : ‖Z T (r, x) i - Z T (s + τ T, x) i‖ ≤ K * |τ (T + Δ) - τ T| := by
    obtain ⟨a, b, hline⟩ := hflow T hT₁T
    have h := (convex_Icc (s - 1) (s + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K)
      (f := fun q => Z T (q, x) i) (f' := fun q => vectorField P π (pathForm (Z T) q) i x)
      (fun q _ => ?_) (fun q hq => ?_) (x := s + τ T) (y := r)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · simpa [r, Real.norm_eq_abs] using h
    · have hd := hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine hline) q i x
      rw [formVelocity_of_isFlowLine hline] at hd
      exact hd.hasDerivWithinAt
    · have hq' : q ∈ Icc (-(R + 1)) (R + 1) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
      linarith [norm_le_norm_add_norm_sub' (vectorField P π (pathForm (Z T) q) i x)
        (vectorField P π (A q) i x), hK q hq' i x, hv1 q hq' i x]
  simp only [ContinuousMap.sub_apply, Pi.sub_apply, zero_add, hE T hT₁T,
    hE (T + Δ) (hT₁T.trans (le_add_of_nonneg_right hΔ.1)), timeTranslate_apply]
  linarith [norm_sub_le_norm_sub_add_norm_sub (Z (T + Δ) (r, x) i) (Z T (r, x) i)
    (Z T (s + τ T, x) i), mul_le_mul_of_nonneg_left (hds Δ hΔ) hK0.le]

/-- **The weighted squares of nearby velocities are near.** -/
theorem eventually_abs_window_sq_sub_le (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    {v : ℝ → Form M} (hv : ∀ i, Continuous fun q : ℝ × M => v q.1 i q.2) {W : ℝ → ℝ → Form M}
    (hW : ∀ T i, Continuous fun q : ℝ × M => W T q.1 i q.2) {a : ℝ → ℝ}
    (hnear : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖W T (a T + s) i x - v s i x‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, |(∫ s, ρ s * l2Inner e (W T (a T + s)) (W T (a T + s))) -
      ∫ s, ρ s * l2Inner e (v s) (v s)| ≤ ε := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  choose Kv hKv using fun i => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv i).continuousOn
  set K := ∑ i, |Kv i|
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hint : Integrable fun s => |ρ s| :=
    (hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h)))).abs
  set c := (∫ s, |ρ s|) * (3 * (2 * (K + 1)) * vol)
  have hc : 0 ≤ c := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  set δ := min 1 (ε / (c + 1))
  filter_upwards [hnear δ (lt_min one_pos (by positivity))] with T hT
  have hi : ∀ {u : ℝ → Form M}, (∀ i, Continuous fun q : ℝ × M => u q.1 i q.2) →
      Integrable fun s => ρ s * l2Inner e (u s) (u s) := fun hu =>
    (hρ.mul (continuous_l2Inner_family hu hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R) fun s hs => by
        simp [hρs s (lt_of_not_ge fun h => hs (abs_le.1 h))])
  rw [← integral_sub (hi fun i => (hW T i).comp (f := fun q : ℝ × M => (a T + q.1, q.2))
    ((continuous_const.add continuous_fst).prodMk continuous_snd)) (hi hv), ← Real.norm_eq_abs]
  refine ((norm_integral_le_of_norm_le (hint.mul_const (3 * (2 * (K + 1) * δ) * vol))
    (ae_of_all _ fun s => ?_)).trans_eq (integral_mul_const _ _)).trans ?_
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    rcases lt_or_ge R |s| with hs | hs
    · simp [hρs s hs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← one_mul (l2Inner e (v s) (v s))]
    refine abs_l2Inner_sub_mul_le (fun i => continuous_form_slice (hW T) _ i)
      (continuous_form_slice hv s) (fun i => continuous_form_slice (hW T) _ i) fun i x => ?_
    have hK' : ‖v s i x‖ ≤ K := ((hKv i (s, x) ⟨abs_le.1 hs, mem_univ x⟩).trans
      (le_abs_self _)).trans (Finset.single_le_sum (f := fun i => |Kv i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    exact (abs_inner_sub_smul_le (c := 1) (ε := δ) (by simpa using hT s (abs_le.1 hs) i x)
      hK' (hT s (abs_le.1 hs) i x) (min_le_left _ _)).trans_eq (by rw [abs_one, mul_one])
  have h : c * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine le_of_eq_of_le ?_ h
  simp only [c]
  ring

/-- **The phases of the half-line at a broken pair.**  For moved trajectories at a pair with
velocities near those of the pieces there is a window, the same about `0` and `2 T`, with positive
weighted squares for both pieces on which the velocities along the half-line are near theirs,
their products with themselves are positive about `0` and bounded about `2 T`, the phase at `2 T`
grows at a positive rate and that at `0` arbitrarily slowly. -/
theorem exists_pairPhases [T2Space M] (hA : InstantonFloer.Closed.IsFlowLine P π α β A)
    (hAne : α ≠ β) (hL : InstantonFloer.Closed.IsFlowLine P π β γ L) (hLne : β ≠ γ)
    (hflow : ∀ T, T₁ ≤ T → ∃ γ', InstantonFloer.Closed.IsFlowLine P π α γ' (pathForm (Z T)))
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue β A L T (t - T) i x)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ)
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y - vectorField P π (A t) i y‖ ≤ ε)
    (hvel' : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) (2 * T + t)) i y - vectorField P π (L t) i y‖ ≤ ε)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hτs : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ) - τ T| ≤ ε * Δ)
    {E : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} (hE : ∀ T, T₁ ≤ T → E T = timeTranslate (τ T) (Z T))
    (hEflow : ∀ T, ∃ a b, InstantonFloer.Closed.IsFlowLine P π a b (pathForm (E T))) :
    ∃ (ρ : ℝ → ℝ) (R : ℝ), Continuous ρ ∧ (∀ s, R < |s| → ρ s = 0) ∧
      0 < (∫ s, ρ s * l2Inner e (velocity A s).2 (velocity A s).2) ∧
      0 < (∫ s, ρ s * l2Inner e (velocity L s).2 (velocity L s).2) ∧
      (∀ T i, Continuous fun q : ℝ × M => (velocity (pathForm (E T)) q.1).2 i q.2) ∧
      (∀ T t, IsConnection (velocity (pathForm (E T)) t).2 ∧
        ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (covDeriv e (pathForm (E T) t) ψ) (velocity (pathForm (E T)) t).2 = 0) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
        ‖(velocity (pathForm (E T)) (0 + s)).2 i x - (velocity A s).2 i x‖ ≤ ε ∧
          ‖(velocity (pathForm (E T)) (2 * T + s)).2 i x - (velocity L s).2 i x‖ ≤ ε) ∧
      (∃ c > 0, ∃ C, ∀ᶠ T in atTop,
        c ≤ ∫ s, ρ s * l2Inner e (velocity (pathForm (E T)) (0 + s)).2
            (velocity (pathForm (E T)) (0 + s)).2 ∧
          |∫ s, ρ s * l2Inner e (velocity (pathForm (E T)) (2 * T + s)).2
            (velocity (pathForm (E T)) (2 * T + s)).2| ≤ C) ∧
      (∃ k > 0, ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, k * (T' - T) ≤
        neckPhase e ρ 1 (fun _ t => (velocity (pathForm (E T)) t).2) (2 * T) (E T') -
          neckPhase e ρ 1 (fun _ t => (velocity (pathForm (E T)) t).2) (2 * T) (E T)) ∧
      ∀ ε > 0, ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        |neckPhase e ρ 1 (fun _ t => (velocity (pathForm (E T)) t).2) 0 (E T') -
          neckPhase e ρ 1 (fun _ t => (velocity (pathForm (E T)) t).2) 0 (E T)| ≤
            ε * (T' - T) := by
  obtain ⟨ρ, R, hρd, -, hρs, hposA', hposL'⟩ :=
    exists_window_pos_pair (f := e) P π hA hAne hL hLne
  have hρ : Continuous ρ := hρd.continuous
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ → Form M, ∀ T t, V T t = vectorField P π (pathForm (E T) t) :=
    ⟨_, fun _ _ => rfl⟩
  have hvV : ∀ T t, (velocity (pathForm (E T)) t).2 = V T t := fun T t => by
    obtain ⟨a, b, h⟩ := hEflow T
    rw [hV, velocity_snd_of_isFlowLine h]
  have hcont : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2 := fun T i => by
    obtain ⟨a, b, h⟩ := hEflow T
    simpa only [hV] using continuous_vectorField_path P π h.2.1 h.1 i
  have hnearA : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V T (0 + s) i x - vectorField P π (A s) i x‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_norm_vectorField_timeTranslate_sub_le hA (a := fun _ => 0)
      (by simpa using hvel) hτ R hε, eventually_ge_atTop T₁] with T hT hT1
    rw [funext (hV T), hE T hT1]
    exact hT
  have hnearL : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V T (2 * T + s) i x - vectorField P π (L s) i x‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_norm_vectorField_timeTranslate_sub_le hL hvel' hτ R hε,
      eventually_ge_atTop T₁] with T hT hT1
    rw [funext (hV T), hE T hT1]
    exact hT
  simp only [hvV, velocity_snd_of_isFlowLine hA, velocity_snd_of_isFlowLine hL]
  refine ⟨ρ, R, hρ, hρs, hposA', hposL', hcont, fun T t => ?_,
    fun ε hε => (hnearA ε hε).and (hnearL ε hε) |>.mono fun T h s hs i x =>
      ⟨h.1 s hs i x, h.2 s hs i x⟩,
    ⟨_, half_pos hposA', |∫ s, ρ s * l2Inner e (vectorField P π (L s)) (vectorField P π (L s))| + 1,
      ?_⟩, ?_, fun ε hε => ?_⟩
  · obtain ⟨a, b, h⟩ := hEflow T
    rw [hV]
    exact ⟨isConnection_vectorField P π (h.1 t), fun ψ hψ =>
      l2Inner_covDeriv_vectorField π (h.1 t) hψ⟩
  · filter_upwards [eventually_abs_window_sq_sub_le (e := e) hρ hρs
      (fun i => continuous_vectorField_path P π hA.2.1 hA.1 i) hcont (a := fun _ => 0) hnearA
      (half_pos hposA'), eventually_abs_window_sq_sub_le (e := e) hρ hρs
      (fun i => continuous_vectorField_path P π hL.2.1 hL.1 i) hcont hnearL one_pos] with T h h'
    refine ⟨by linarith [(abs_le.1 h).1], ?_⟩
    linarith [abs_sub_abs_le_abs_sub (∫ s, ρ s * l2Inner e (V T (2 * T + s)) (V T (2 * T + s)))
      (∫ s, ρ s * l2Inner e (vectorField P π (L s)) (vectorField P π (L s)))]
  · refine exists_late_phase_growth hρ hρs hL hposL' hcont hnearL hP fun ε hε => ?_
    filter_upwards [eventually_norm_moved_correction_le_of_flow hL hflow hP hslow hvel' hτ hτs R
      hε, eventually_ge_atTop T₁] with T hT hT1 Δ hΔ
    rw [hE T hT1, hE (T + Δ) (le_add_of_le_of_nonneg hT1 hΔ.1)]
    exact hT Δ hΔ
  · exact eventually_abs_early_phase_sub_le hρ hρs hA
      (fun T hT => ⟨α, hflow T hT⟩) hP hslow hvel hτ hτs hE hcont
      (fun ε hε => (hnearA ε hε).mono fun T h s hs => by simpa using h s hs) hε

end FarTopology.InstantonClosed

end
