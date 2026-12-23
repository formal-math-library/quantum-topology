/-
The half-line at a broken pair of trajectories of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLineData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel

/-!
# The half-line at a broken pair

Trajectories of index two near the paths spliced from the pieces of a broken pair, moved so that
they have lost the fixed amount at the time zero, move in time by less and less and more and more
slowly.  So far out they have at each time the classes of the first piece and in the moving times
those of the second, and the phase at the second piece makes them injective at short distances.
If they also contain, up to translation, what comes near the pair, they make a half-line as asked
for in `differential_comp_differential_of_phases`, apart from its phases.

## Main results

* `FarTopology.InstantonClosed.eventually_norm_moved_correction_le`,
  `FarTopology.InstantonClosed.eventually_norm_moved_correction_le_of_flow`: the moved
  corrections are slow.
* `FarTopology.InstantonClosed.eventually_norm_timeTranslate_spliced_sub_le`: the moved paths have
  far out the values of the pieces.
* `FarTopology.InstantonClosed.tendsto_and_slow_pairTime`: the times are small and slow.
* `FarTopology.InstantonClosed.exists_ne_pairHalfLine`: short distances.
* `FarTopology.InstantonClosed.exists_pairHalfLine`: the half-line.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

section Moved

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  {Z P : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {τ : ℝ → ℝ} {L v : ℝ → Form M} {w : ℝ → ℝ → Form M}
  {R C : ℝ}

/-- **Moved corrections move slowly.**  Paths which move slowly away from paths that are on
windows about `2 T` a piece `L` moved, and have there bounded velocity, still do so when they are
moved in time by amounts tending to zero which change slowly with the length. -/
theorem eventually_norm_moved_correction_le
    (hLv : ∀ s a x, HasDerivAt (fun r => L r a x) (v s a x) s)
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2)
    (hP : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R - 1) (R + 1), ∀ a x,
      P (T + Δ) (2 * T + s, x) a = L (s - 2 * Δ) a x)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P (T + Δ) z) - (Z T z - P T z)‖ ≤ ε * Δ)
    (hw : ∀ᶠ T in atTop, ∀ s ∈ Icc (-R - 1) (R + 1), ∀ a x,
      HasDerivAt (fun r => Z T (r, x) a) (w T (2 * T + s) a x) (2 * T + s) ∧
        ‖w T (2 * T + s) a x‖ ≤ C)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hτs : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ) - τ T| ≤ ε * Δ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ x,
      ‖(timeTranslate (τ (T + Δ)) (Z (T + Δ)) (2 * T + s, x) - P (T + Δ) (2 * T + s, x)) -
        (timeTranslate (τ T) (Z T) (2 * T + s, x) - P T (2 * T + s, x))‖ ≤ ε * Δ := by
  obtain ⟨u, hu, huv⟩ : ∃ u : ℝ → C(M, Fin 3 → ℍ[ℝ]), Continuous u ∧ ∀ s x a, u s x a = v s a x :=
    ⟨_, (ContinuousMap.curry ⟨fun p : ℝ × M => fun a => v p.1 a p.2, continuous_pi hv⟩).continuous,
      fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -R - 3) (b := R + 3)).uniformContinuousOn_of_continuous
      hu.continuousOn) (ε / 6) (by positivity)
  have hτ0 : ∀ r > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ)| < r := fun r hr => by
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hτ r hr)
    filter_upwards [eventually_ge_atTop T₀] with T hT Δ hΔ
    simpa [Real.dist_eq] using hT₀ (T + Δ) (by linarith [hΔ.1])
  filter_upwards [hP, hslow (ε / 3) (by positivity), hw,
    hτs (ε / (3 * (|C| + 1))) (by positivity), hτ0 (min δ 1) (lt_min hδ one_pos)]
    with T hT hs hwT hds hsmall Δ hΔ s hsR x
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hΔ.1)).2 fun a => ?_
  set t := 2 * T + s
  set τ' := τ (T + Δ)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hτ'' : |τ'| < min δ 1 := hsmall Δ hΔ
  have hτT : |τ T| < min δ 1 := by simpa using hsmall 0 h0
  have hin : ∀ {r : ℝ}, |r| < min δ 1 → s + r ∈ Icc (-R - 1) (R + 1) := fun {r} hr =>
    ⟨by linarith [hsR.1, (abs_lt.1 hr).1, min_le_right δ 1],
      by linarith [hsR.2, (abs_lt.1 hr).2, min_le_right δ 1]⟩
  -- the correction at the moved time
  have e1 : ‖(Z (T + Δ) (t + τ', x) a - P (T + Δ) (t + τ', x) a) -
      (Z T (t + τ', x) a - P T (t + τ', x) a)‖ ≤ ε / 3 * Δ :=
    (norm_le_pi_norm _ a).trans (hs Δ hΔ (t + τ', x))
  -- the path at nearby times
  have e2 : ‖Z T (t + τ', x) a - Z T (t + τ T, x) a‖ ≤ ε / 3 * Δ := by
    have h := (convex_uIcc (t + τ T) (t + τ')).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => Z T (r, x) a) (f' := fun r => w T r a x) (C := |C| + 1) (fun r hr => ?_)
      (fun r hr => ?_) left_mem_uIcc right_mem_uIcc
    · refine h.trans ((mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (hds Δ hΔ))
        (by positivity)).trans_eq (by field_simp))
      rw [Real.norm_eq_abs]
      congr 1
      ring
    all_goals
      have hr' : r - 2 * T ∈ Icc (-R - 1) (R + 1) := by
        have h1 := hin hτT
        have h2 := hin hτ''
        rcases mem_uIcc.1 hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
      have hwr := hwT (r - 2 * T) hr' a x
      rw [add_sub_cancel] at hwr
    · exact hwr.1.hasDerivWithinAt
    · exact hwr.2.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  -- the piece at nearby lengths and times
  have hPd : ∀ D ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-R - 1) (R + 1),
      P (T + D) (2 * T + r, x) a = L (r - 2 * D) a x := fun D hD r hr => hT D hD r hr a x
  have e3 : ‖(P (T + Δ) (t + τ', x) a - P T (t + τ', x) a) -
      (P (T + Δ) (t, x) a - P T (t, x) a)‖ ≤ ε / 3 * Δ := by
    have hs0 : s ∈ Icc (-R - 1) (R + 1) := by simpa using hin (r := 0) (by simp [hδ])
    have p0 := hPd 0 h0 (s + τ') (hin hτ'')
    have p1 := hPd 0 h0 s hs0
    have p2 := hPd Δ hΔ (s + τ') (hin hτ'')
    simp only [mul_zero, sub_zero, add_zero] at p0 p1
    rw [show t + τ' = 2 * T + (s + τ') by simp only [t]; ring, p2, p0, hPd Δ hΔ s hs0, p1]
    have h := (convex_Icc (0 : ℝ) Δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun D => L (s + τ' - 2 * D) a x - L (s - 2 * D) a x)
      (f' := fun D => (-2 : ℝ) • v (s + τ' - 2 * D) a x - (-2 : ℝ) • v (s - 2 * D) a x)
      (C := ε / 3)
      (fun D _ => ?_) (fun D hD => ?_) (left_mem_Icc.2 hΔ.1) (right_mem_Icc.2 hΔ.1)
    · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hΔ.1] at h
      refine le_of_eq_of_le (congrArg norm ?_) h
      simp only [mul_zero, sub_zero]
      abel
    · have h1 : HasDerivAt (fun D => s + τ' - 2 * D) (-2 : ℝ) D := by
        simpa using ((hasDerivAt_id D).const_mul (2 : ℝ)).const_sub (s + τ')
      have h2 : HasDerivAt (fun D => s - 2 * D) (-2 : ℝ) D := by
        simpa using ((hasDerivAt_id D).const_mul (2 : ℝ)).const_sub s
      exact (((hLv (s + τ' - 2 * D) a x).scomp D h1).sub
        ((hLv (s - 2 * D) a x).scomp D h2)).hasDerivWithinAt
    · have hD1 : D ≤ 1 := hD.2.trans hΔ.2
      have hτ1 := abs_lt.1 (hτ''.trans_le (min_le_right δ 1))
      have hd := hunif (s + τ' - 2 * D)
        ⟨by linarith [hsR.1, hD.1], by linarith [hsR.2, hD.1]⟩
        (s - 2 * D) ⟨by linarith [hsR.1, hD.1], by linarith [hsR.2, hD.1]⟩ (by
          rw [Real.dist_eq, show s + τ' - 2 * D - (s - 2 * D) = τ' by ring]
          exact hτ''.trans_le (min_le_left _ _))
      rw [← smul_sub, norm_smul, ← huv _ x a, ← huv _ x a]
      have h₂ := ((norm_le_pi_norm _ a).trans
        ((u (s + τ' - 2 * D) - u (s - 2 * D)).norm_coe_le_norm x)).trans
          (dist_eq_norm (u (s + τ' - 2 * D)) (u (s - 2 * D)) ▸ hd.le)
      simp only [ContinuousMap.sub_apply, Pi.sub_apply] at h₂
      rw [Real.norm_eq_abs, abs_neg, abs_two]
      linarith
  simp only [Pi.sub_apply, timeTranslate_apply]
  calc ‖(Z (T + Δ) (t + τ', x) a - P (T + Δ) (t, x) a) -
        (Z T (t + τ T, x) a - P T (t, x) a)‖
      = ‖((Z (T + Δ) (t + τ', x) a - P (T + Δ) (t + τ', x) a) -
          (Z T (t + τ', x) a - P T (t + τ', x) a)) +
          (Z T (t + τ', x) a - Z T (t + τ T, x) a) +
          ((P (T + Δ) (t + τ', x) a - P T (t + τ', x) a) -
            (P (T + Δ) (t, x) a - P T (t, x) a))‖ := by congr 1; abel
    _ ≤ ε / 3 * Δ + ε / 3 * Δ + ε / 3 * Δ := norm_add₃_le.trans (by linarith)
    _ = ε * Δ := by ring

omit [CompactSpace M] in
/-- **Moved paths have far out the values of the pieces.**  Paths uniformly near spliced paths,
moved in time by amounts tending to zero, are near the first piece at each time and near the
second uniformly on times after `2 T - K`. -/
theorem eventually_norm_timeTranslate_spliced_sub_le {β : Form M} {A : ℝ → Form M}
    (hP : ∀ T t a x, P T (t, x) a = preglue β A L T (t - T) a x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P T z‖ ≤ ε) (hτ : Tendsto τ atTop (𝓝 0))
    (hA : ∃ K, ∀ t a x, ∀ s, ‖A t a x - A s a x‖ ≤ K * |t - s|)
    (hL : ∃ K, ∀ t a x, ∀ s, ‖L t a x - L s a x‖ ≤ K * |t - s|) {ε : ℝ} (hε : 0 < ε) :
    (∀ t, ∀ᶠ T in atTop, ∀ a x, ‖timeTranslate (τ T) (Z T) (t, x) a - A t a x‖ ≤ ε) ∧
      ∀ K, ∀ᶠ T in atTop, ∀ s, -K ≤ s → ∀ a x,
        ‖timeTranslate (τ T) (Z T) (2 * T + s, x) a - L s a x‖ ≤ ε := by
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨KL, hKL⟩ := hL
  have hev : ∀ᶠ T in atTop, |τ T| < 1 ∧ |KA| * |τ T| ≤ ε / 2 ∧ |KL| * |τ T| ≤ ε / 2 ∧
      ∀ z, ‖Z T z - P T z‖ ≤ ε / 2 := by
    have hk : ∀ K : ℝ, ∀ᶠ T in atTop, |K| * |τ T| ≤ ε / 2 := fun K =>
      (show Tendsto (fun T => |K| * |τ T|) atTop (𝓝 0) by
        simpa using hτ.abs.const_mul |K|).eventually (eventually_le_nhds (half_pos hε))
    filter_upwards [(show Tendsto (fun T => |τ T|) atTop (𝓝 0) by simpa using hτ.abs).eventually
      (eventually_lt_nhds zero_lt_one), hk KA, hk KL, hEP (ε / 2) (half_pos hε)]
      with T h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  have key : ∀ {T t : ℝ} {C : Form M} {y : ℝ → Form M} {K r : ℝ} {a x},
      (∀ z, ‖Z T z - P T z‖ ≤ ε / 2) → |K| * |τ T| ≤ ε / 2 → C = y r →
      P T (t + τ T, x) a = y (r + τ T) a x →
      (∀ s, ‖y (r + τ T) a x - y s a x‖ ≤ K * |r + τ T - s|) →
      ‖timeTranslate (τ T) (Z T) (t, x) a - C a x‖ ≤ ε :=
    fun {T t C y K r a x} hd hk hC hPy hy => by
      subst hC
      have h1 := (norm_le_pi_norm (Z T (t + τ T, x) - P T (t + τ T, x)) a).trans (hd _)
      rw [Pi.sub_apply, hPy] at h1
      have h2 := hy r
      rw [add_sub_cancel_left] at h2
      refine (norm_sub_le_norm_sub_add_norm_sub _ (y (r + τ T) a x) _).trans ?_
      rw [timeTranslate_apply]
      linarith [h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))]
  refine ⟨fun t => ?_, fun K => ?_⟩
  · filter_upwards [hev, eventually_ge_atTop (t + 2)] with T ⟨h1, h2, _, hd⟩ hT a x
    refine key (y := A) (r := t) hd h2 rfl ?_ (hKA _ a x)
    rw [hP, preglue_of_le _ _ _ _ (by linarith [(abs_lt.1 h1).2]), sub_add_cancel]
  · filter_upwards [hev, eventually_ge_atTop (K + 2)] with T ⟨h1, _, h3, hd⟩ hT s hs a x
    refine key (y := L) (r := s) hd h3 rfl ?_ (hKL _ a x)
    rw [hP, preglue_of_ge _ _ _ _ (by linarith [(abs_lt.1 h1).1]),
      show 2 * T + s + τ T - T - T = s + τ T by ring]

end Moved

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {Z P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {τ : ℝ → ℝ}

/-- **The normalising times are small and slow** along trajectories uniformly near spliced paths
whose first piece is normalised, moving slowly away from them and with velocities near that of
the first piece on bounded windows. -/
theorem tendsto_and_slow_pairTime {α β : Form M} {A L : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π α β A) (hne : α ≠ β) {η : ℝ}
    (hA0 : perturbedChernSimons P π α - perturbedChernSimons P π (A 0) = η)
    (hflow : ∀ᶠ T in atTop, ∃ γ, γ ≠ α ∧
      InstantonFloer.Closed.IsFlowLine P π α γ (pathForm (Z T)))
    (hlevel : ∀ᶠ T in atTop,
      perturbedChernSimons P π α - perturbedChernSimons P π (pathForm (Z T) (τ T)) = η)
    (hP : ∀ T t a x, P₀ T (t, x) a = preglue β A L T (t - T) a x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ)
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y - vectorField P π (A t) i y‖ ≤ ε) :
    Tendsto τ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ) - τ T| ≤ ε * Δ := by
  have hwinA : ∀ {T t : ℝ}, t + 1 ≤ T → ∀ i x, P₀ T (t, x) i = A t i x := fun {T t} ht i x => by
    rw [hP, preglue_of_le _ _ _ _ (by linarith), sub_add_cancel]
  have hτ : Tendsto τ atTop (𝓝 0) := by
    refine tendsto_time_lostDrop hA hne hA0 hflow hlevel (fun t => ?_) fun t ε hε => ?_
    · obtain ⟨V, -, hV⟩ := (isConnection_vectorField (P := P) (π := π) (hA.1 t)).exists_norm_le
      refine ⟨V + 1, (hvel |t| 1 one_pos).mono fun T hT i y => ?_⟩
      linarith [norm_le_norm_add_norm_sub' (vectorField P π (pathForm (Z T) t) i y)
        (vectorField P π (A t) i y), hV i y, hT t ⟨neg_abs_le t, le_abs_self t⟩ i y]
    · filter_upwards [hEP ε hε, eventually_ge_atTop (t + 1)] with T hT ht i y
      rw [← hwinA ht]
      exact (norm_le_pi_norm (Z T (t, y) - P₀ T (t, y)) i).trans (hT (t, y))
  refine ⟨hτ, ?_⟩
  obtain ⟨K, hK0, hK⟩ := exists_abs_time_lostDrop_sub_le hA hne hlevel
    (hflow.mono fun T ⟨γ, _, hγ⟩ => ⟨γ, hγ⟩) hτ fun ε hε => hvel 1 ε hε
  rw [prod_atTop_atTop_eq] at hK
  obtain ⟨⟨a₀, b₀⟩, hab⟩ := eventually_atTop.1 hK
  intro ε hε
  set ε' := min 1 (ε / (K + 1))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  filter_upwards [hslow ε' hε', eventually_ge_atTop (max a₀ b₀), eventually_ge_atTop 2,
    (Metric.tendsto_nhds.1 hτ 1 one_pos)] with T hs hT hT2 hτ1 Δ hΔ
  rw [Real.dist_eq, sub_zero] at hτ1
  have hab' := hab (T, T + Δ) ⟨(le_max_left _ _).trans hT,
    show b₀ ≤ T + Δ by linarith [le_max_right a₀ b₀, hΔ.1]⟩ (ε' * Δ) ⟨mul_nonneg hε'.le hΔ.1,
      mul_le_one₀ (min_le_left _ _) hΔ.1 hΔ.2⟩ fun i y => ?_
  · rw [abs_sub_comm]
    refine hab'.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.1
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 := (norm_le_pi_norm _ i).trans (hs Δ hΔ (τ T, y))
    have hlt := (abs_lt.1 hτ1).2
    simp only [Pi.sub_apply, hwinA (show τ T + 1 ≤ T + Δ by linarith [hΔ.1]),
      hwinA (show τ T + 1 ≤ T by linarith)] at h1
    rw [show pathForm (Z T) (τ T) i y - pathForm (Z (T + Δ)) (τ T) i y =
      -((Z (T + Δ) (τ T, y) i - A (τ T) i y) - (Z T (τ T, y) i - A (τ T) i y)) by
      simp [pathForm], norm_neg]
    exact h1

omit [T2Space M] in
/-- **The moved corrections of trajectories** are slow on windows about the second piece, near
whose velocity theirs are there. -/
theorem eventually_norm_moved_correction_le_of_flow {T₁ : ℝ} {α β γ : Form M} {A L : ℝ → Form M}
    (hL : InstantonFloer.Closed.IsFlowLine P π β γ L)
    (hflow : ∀ T, T₁ ≤ T → ∃ γ', InstantonFloer.Closed.IsFlowLine P π α γ' (pathForm (Z T)))
    (hP : ∀ T t a x, P₀ T (t, x) a = preglue β A L T (t - T) a x)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ)
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) (2 * T + t)) i y - vectorField P π (L t) i y‖ ≤ ε)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hτs : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ) - τ T| ≤ ε * Δ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ x,
      ‖(timeTranslate (τ (T + Δ)) (Z (T + Δ)) (2 * T + s, x) - P₀ (T + Δ) (2 * T + s, x)) -
        (timeTranslate (τ T) (Z T) (2 * T + s, x) - P₀ T (2 * T + s, x))‖ ≤ ε * Δ := by
  have hv := fun i => continuous_vectorField_path P π hL.2.1 hL.1 i
  choose Kv hKv using fun i => ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv i).continuousOn
  refine eventually_norm_moved_correction_le (R := R) (L := L) (C := (∑ i, |Kv i|) + 1)
    (v := fun s => vectorField P π (L s)) (w := fun T t => vectorField P π (pathForm (Z T) t))
    (fun s i x => ?_) hv ?_ hslow ?_ hτ hτs hε
  · simpa only [← formVelocity_of_isFlowLine hL] using
      hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine hL) s i x
  · exact (eventually_spliced_window_right 1 (R + 1) hP).mono fun T hT Δ hΔ s hs =>
      hT Δ ⟨by linarith [hΔ.1], hΔ.2⟩ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  filter_upwards [hvel (R + 1) 1 one_pos, eventually_ge_atTop T₁] with T hT hT1 s hs i x
  have hs' : s ∈ Icc (-(R + 1)) (R + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨γ', hflow⟩ := hflow T hT1
    have h := hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine hflow) (2 * T + s) i x
    rwa [formVelocity_of_isFlowLine hflow] at h
  · linarith [norm_le_norm_add_norm_sub' (vectorField P π (pathForm (Z T) (2 * T + s)) i x)
      (vectorField P π (L s) i x), hKv i (s, x) ⟨hs', mem_univ x⟩, hT s hs' i x, le_abs_self (Kv i),
      Finset.single_le_sum (f := fun i => |Kv i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)]

/-- **Short distances of moved trajectories.**  Trajectories moving slowly away from spliced paths
whose second piece `L` moves, with velocities near that of `L` on windows about `2 T`, moved by
small and slow times, differ at nearby lengths. -/
theorem exists_ne_pairHalfLine {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])} {E : ℝ → X} {T₁ : ℝ} {α : Form M}
    {β γ : Form M} {A L : ℝ → Form M} (hL : InstantonFloer.Closed.IsFlowLine P π β γ L)
    (hne : β ≠ γ) (hE : ∀ T, T₁ ≤ T → (E T).1 = timeTranslate (τ T) (Z T))
    (hflow : ∀ T, T₁ ≤ T → ∃ γ', InstantonFloer.Closed.IsFlowLine P π α γ' (pathForm (Z T)))
    (hP : ∀ T t a x, P₀ T (t, x) a = preglue β A L T (t - T) a x)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ)
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) (2 * T + t)) i y - vectorField P π (L t) i y‖ ≤ ε)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hτs : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ) - τ T| ≤ ε * Δ) :
    ∃ η > 0, ∃ T₂, ∀ T, T₂ ≤ T → ∀ T', T < T' → T' ≤ T + η → E T ≠ E T' := by
  obtain ⟨ρ, R, hρ, -, hρs, hpos⟩ := exists_window_pos P π hL hne
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → Form M, ∀ s, v s = vectorField P π (L s) := ⟨_, fun _ => rfl⟩
  have hv : ∀ i, Continuous fun q : ℝ × M => v q.1 i q.2 := fun i => by
    simpa only [hvdef] using continuous_vectorField_path P π hL.2.1 hL.1 i
  have hLv : ∀ s i x, HasDerivAt (fun r => L r i x) (v s i x) s := fun s i x => by
    simpa only [hvdef, ← formVelocity_of_isFlowLine hL] using
      hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine hL) s i x
  simp only [← hvdef] at hpos
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → ℝ → Form M, ∀ T t, V T t = v (t - 2 * T) :=
    ⟨_, fun _ _ => rfl⟩
  have hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2 := fun T i => by
    simp only [hVdef]
    exact (hv i).comp (f := fun q : ℝ × M => (q.1 - 2 * T, q.2))
      ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hVs : ∀ T s, V T (2 * T + s) = v s := fun T s => by rw [hVdef, add_sub_cancel_left]
  choose Kv hKv using fun i => ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv i).continuousOn
  set Kv' := ∑ i, |Kv i|
  have hvK : ∀ s ∈ Icc (-(R + 1)) (R + 1), ∀ i x, ‖v s i x‖ ≤ Kv' := fun s hs i x =>
    ((hKv i (s, x) ⟨hs, mem_univ x⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |Kv i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hKv0 : 0 ≤ Kv' := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hwin : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-(R + 1)) (R + 1), ∀ i x,
      P₀ (T + Δ) (2 * T + s, x) i = L (s - 2 * Δ) i x :=
    eventually_spliced_window_right 1 (R + 1) hP
  obtain ⟨η₀, κ, hη₀, hκ, hmove⟩ := exists_neckPhase_growth (f := e) hρ.continuous hρs hV
    (two_ne_zero : (2 : ℝ) ≠ 0) hLv hv hpos
    (fun ε hε => .of_forall fun T s _ i x => by simp [hVs, hε.le]) one_pos
    (hwin.mono fun T hT Δ hΔ s hs => hT Δ hΔ s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hcorr := eventually_abs_neckPhase_correction_le (f := e) hρ.continuous hρs hV (K := Kv')
    (fun T s hs i x => hVs T s ▸ hvK s ⟨by linarith [(abs_le.1 hs).1], by
      linarith [(abs_le.1 hs).2]⟩ i x) hKv0 (E := fun T => (E T).1) (P := P₀)
    (η₀ := min η₀ 1) hκ fun ε hε => by
      filter_upwards [eventually_norm_moved_correction_le_of_flow hL hflow hP hslow hvel hτ hτs
        R hε,
        eventually_ge_atTop T₁] with T hT hT1 Δ hΔ s hs x
      rw [hE (T + Δ) (by linarith [hΔ.1]), hE T hT1]
      exact hT Δ ⟨hΔ.1, hΔ.2.trans (min_le_right _ _)⟩ s hs x
  exact ⟨_, lt_min hη₀ one_pos, exists_ne_of_phase (E := E) (P := P₀) (ℓ := neckPhase e ρ 2 V) hκ
    (lt_min hη₀ one_pos)
    (hmove.mono fun T hT Δ hΔ => hT Δ (Icc_subset_Icc (neg_le_neg (min_le_left _ _))
      (min_le_left _ _) hΔ)) hcorr⟩

variable (d : OrientationData P π) {a c : IrreducibleCriticalClass P π}

/-- **The half-line at a broken pair.**  Let `A` be the first piece, normalised, `B` the second
and `Z T` trajectories of index two, continuous in `T`, uniformly near the paths spliced from
them, moving slowly away from these and with velocities near those of the pieces on bounded
windows about the times `0` and `2 T`.  Let their translates contain what comes near the pair.
Then the normalised ones are a half-line at the pair, translated by small and slow times. -/
theorem exists_pairHalfLine {η : ℝ} (hη : 0 < η) (p : brokenPairs d a c) (hne : p.1.1 ≠ c)
    {A B : ℝ → Form M} {h k' : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    (hAO : translationOrbit A = p.1.2.1)
    (hA0 : perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A 0) = η)
    (hB : (B, k') ∈ indexOneTrajectories d p.1.1 c) (hBO : translationOrbit B = p.1.2.2)
    {T₁ : ℝ} {Z P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {g : ℝ → M → ℍ[ℝ]}
    (hZ : ContinuousOn Z (Ici T₁)) (hg : ∀ T, T₁ ≤ T → g T ∈ gaugeGroup M)
    (hindex : ∀ T, T₁ ≤ T →
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g T) (d.rep c)) (pathForm (Z T)))
    (hdrop : ∀ T, T₁ ≤ T → η < perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e (g T) (d.rep c)))
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform e h (B s)) T (t - T) i x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε)
    (hslow : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
      ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ)
    (hbound : ∀ T₀ ∈ Ici T₁, ∀ t, ∃ V : ℝ, ∀ᶠ T in 𝓝[Ici T₁] T₀, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y‖ ≤ V)
    (hvel : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y - vectorField P π (A t) i y‖ ≤ ε)
    (hvel' : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
      ‖vectorField P π (pathForm (Z T) (2 * T + t)) i y -
        vectorField P π (gaugeTransform e h (B t)) i y‖ ≤ ε)
    (hsurj : ∀ (u : ℕ → trajectoryModuli d η a c) (B' : ℕ → ℝ → Form M) (S : ℕ → ℝ) (r : ℝ),
      Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B' n t i x) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(u n).1 z - P₀ (S n / 2 + -(r / 2)) z‖ ≤ ε) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x - e.iteratedDeriv w
          (formVelocity^[j] (fun s => preglue (gaugeTransform e h (d.rep p.1.1)) A
            (fun t => gaugeTransform e h (B (t + r))) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∀ T, ∀ᶠ n in atTop, ∃ R, T < R ∧ ∃ s, (u n).1 = timeTranslate s (Z R)) :
    ∃ (E : ℝ → trajectoryModuli d η a c) (τ : ℝ → ℝ) (T₀ : ℝ),
      (∀ T, T₁ ≤ T → (E T).1 = timeTranslate (τ T) (Z T)) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, |τ (T + Δ) - τ T| ≤ ε * Δ) ∧
      ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ t, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem_trajectoryModuli d _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (A t) (hA t)))) ∧
      (∀ hB : ∀ t, IsConnection (B t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e) (pathForm (E T).1 (-1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem_trajectoryModuli d _ (E T).2 _))
          (GaugeSpace.point (B (-t)) (hB (-t))) ≤ ε) ∧
      (∀ (u : ℕ → trajectoryModuli d η a c) (B' : ℕ → ℝ → Form M) (S : ℕ → ℝ)
        (L L₀ : ℝ → Form M) (k k₀ : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
        translationOrbit L = p.1.2.1 → (L₀, k₀) ∈ indexOneTrajectories d p.1.1 c →
        translationOrbit L₀ = p.1.2.2 →
        perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (L 0) = η →
        Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B' n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e k (d.rep p.1.1))
              L (fun t => gaugeTransform e k (L₀ t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) := by
  have ha := isConnection_rep d a
  have hb := isConnection_rep d p.1.1
  have hcr := isConnection_rep d c
  have hβ : IsConnection (gaugeTransform e h (d.rep p.1.1)) :=
    isConnection_gaugeTransform e hA.1 hb
  have hend : IsConnection (gaugeTransform e k' (d.rep c)) :=
    isConnection_gaugeTransform e hB.1 hcr
  have hAflow : InstantonFloer.Closed.IsFlowLine P π (d.rep a)
    (gaugeTransform e h (d.rep p.1.1)) A := hA.2.1
  have hAne : d.rep a ≠ gaugeTransform e h (d.rep p.1.1) := fun heq => by
    have := perturbedChernSimons_lt_of_ne_left hAflow ha hβ ⟨0, fun h0 => by
      rw [h0, sub_self] at hA0
      linarith⟩
    rw [← heq] at this
    exact lt_irrefl _ this
  have hL : InstantonFloer.Closed.IsFlowLine P π (gaugeTransform e h (d.rep p.1.1))
      (gaugeTransform e h (gaugeTransform e k' (d.rep c))) fun s => gaugeTransform e h (B s) :=
    isFlowLine_gaugeTransform hA.1 hb hend hB.2.1
  have hLne : gaugeTransform e h (d.rep p.1.1) ≠
      gaugeTransform e h (gaugeTransform e k' (d.rep c)) := fun heq => by
    rw [← gaugeTransform_mul e hB.1 hA.1] at heq
    exact hne (eq_of_gauge_reps_eq d hA.1 (mul_mem_gaugeGroup hB.1 hA.1) heq)
  obtain ⟨E, τ, hEc, -, hE⟩ := exists_normalised_halfLine d hη hZ hg hindex hdrop hbound
  -- the translation tends to zero and is slow
  have hflow : ∀ᶠ T in atTop, ∃ γ, γ ≠ d.rep a ∧
      InstantonFloer.Closed.IsFlowLine P π (d.rep a) γ (pathForm (Z T)) := by
    filter_upwards [eventually_ge_atTop T₁] with T hT
    refine ⟨_, fun heq => ?_, (hindex T hT).1⟩
    have := hdrop T hT
    rw [heq, sub_self] at this
    linarith
  obtain ⟨hτ, hτs⟩ := tendsto_and_slow_pairTime hAflow hAne hA0 hflow
    ((eventually_ge_atTop T₁).mono fun T hT => ((hE T hT).2 (τ T)).2 rfl) hP hEP hslow hvel
  obtain ⟨KA, -, hKA⟩ := exists_bound_isEndPath (isEndPath_of_isFlowLine hAflow) ha hβ
  obtain ⟨KL, -, hKL⟩ := exists_bound_isEndPath (isEndPath_of_isFlowLine hL) hβ
    (isConnection_gaugeTransform e hA.1 hend)
  have hnear := fun ε hε => eventually_norm_timeTranslate_spliced_sub_le hP hEP hτ
    ⟨KA, fun t i x => (hKA t i x).2⟩ ⟨KL, fun t i x => (hKL t i x).2⟩ (ε := ε) hε
  -- the moving times
  have hmov : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
      (GaugeSpace.point (e := e) (pathForm (E T).1 (-1 * (t + -2 * T)))
        (isConnection_pathForm_of_mem_trajectoryModuli d _ (E T).2 _))
      (GaugeSpace.point (B (-t)) (hB.2.1.1 (-t))) ≤ ε := fun K ε hε => by
    filter_upwards [eventually_ge_atTop T₁, (hnear ε hε).2 K] with T hT hT' t ht
    rw [← GaugeSpace.point_gaugeTransform (hB.2.1.1 (-t)) hA.1]
    refine GaugeSpace.dist_point_le _ _ hε.le fun i x => ?_
    rw [(hE T hT).1, show -1 * (t + -2 * T) = 2 * T + -t by ring]
    exact hT' (-t) (neg_le_neg ht) i x
  -- short distances
  obtain ⟨η₁, hη₁, T₂, hT₂⟩ := exists_ne_pairHalfLine hL hLne (fun T hT => (hE T hT).1)
    (fun T hT => ⟨_, (hindex T hT).1⟩) hP hslow hvel' hτ hτs
  obtain ⟨T₃, hT₃⟩ := exists_injOn_Ici (f := e)
    (fun F hF t => isConnection_pathForm_of_mem_trajectoryModuli d F hF t) E (-1) (κ := -2)
    (by norm_num) hη₁ hT₂ (p := fun t => GaugeSpace.point (e := e) (B (-t)) (hB.2.1.1 (-t)))
    (tendsto_point_flowLine_neg hcr hB.1 hB.2.1) (exists_point_neg_ne d hne hB) hmov
  refine ⟨E, τ, max T₁ T₃, fun T hT => (hE T hT).1, hτ, hτs,
    hEc.mono (Ici_subset_Ici.2 (le_max_left _ _)), hT₃.mono (Ici_subset_Ici.2 (le_max_right _ _)),
    fun hA' t => Metric.tendsto_nhds.2 fun ε hε => ?_,
    fun _ K ε hε => by simpa only [neg_mul] using hmov K ε hε, ?_⟩
  · filter_upwards [eventually_ge_atTop T₁, (hnear (ε / 2) (half_pos hε)).1 t] with T hT hT'
    refine (GaugeSpace.dist_point_le _ _ (half_pos hε).le fun i x => ?_).trans_lt (half_lt_self hε)
    rw [(hE T hT).1]
    exact hT' i x
  intro u B' S L' L₀ k k₀ hL' hLO hL₀ hLO' hlost hS hu hclose T
  obtain ⟨⟨r, hr⟩, hgk⟩ := exists_translate_of_orbit_eq d hA hL' (hLO.trans hAO.symm)
  obtain ⟨⟨r', hr'⟩, -⟩ := exists_translate_of_orbit_eq d hB hL₀ (hLO'.trans hBO.symm)
  subst hr hr'
  have hr0 : r = 0 := (strictAnti_perturbedChernSimons hAflow hAne).injective
    (show perturbedChernSimons P π (A r) = perturbedChernSimons P π (A 0) by
      simp only [zero_add] at hlost
      linarith)
  subst hr0
  simp only [hgk, add_zero] at hclose
  have hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(u n).1 z - P₀ (S n / 2 + -(r' / 2)) z‖ ≤ ε := by
    intro ε hε
    filter_upwards [hclose 0 [] (ε / 2) (half_pos hε), (hS.atTop_div_const two_pos).eventually
      (eventually_norm_preglue_shift_sub_le (β := gaugeTransform e h (d.rep p.1.1)) (A := A)
        (A' := fun s => gaugeTransform e h (B s))
        (fun _ h => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          hAflow.2.2.2.2 h)
        (fun _ h => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
          hL.2.2.2.1 h) (-(r' / 2)) (r' / 2) (half_pos hε))] with n hn hn' ⟨t, x⟩
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
    have h1 := hn t i x
    simp only [Function.iterate_zero, id_eq] at h1
    have h2 := hn' (t - S n / 2) i x
    simp only [add_neg_cancel, sub_neg_eq_add, add_halves, add_zero] at h2
    rw [Pi.sub_apply, hu, hP, show t - (S n / 2 + -(r' / 2)) = t - S n / 2 + r' / 2 by ring]
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  filter_upwards [hsurj u B' S r' hS hu hsup hclose (max T T₁)] with n ⟨R', hR, s, hs⟩
  have hR₁ : T₁ ≤ R' := (le_max_right _ _).trans hR.le
  refine ⟨R', (le_max_left _ _).trans_lt hR, Subtype.ext ?_⟩
  obtain ⟨B₀, g₀, -, -, hB₀η, hB₀⟩ := (u n).2
  rw [show B₀ 0 = pathForm (Z R') (0 + s) from funext fun i => funext fun x =>
    (hB₀ 0 x i).symm.trans (by rw [hs]; rfl), zero_add, (hE R' hR₁).2] at hB₀η
  rw [(hE R' hR₁).1, hs, hB₀η]

end FarTopology.InstantonClosed

end
