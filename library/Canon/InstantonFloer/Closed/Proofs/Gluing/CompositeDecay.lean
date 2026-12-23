/-
Solutions of value at most zero of long composite data decay away from the two interpolations.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeExist
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets
import Canon.InstantonFloer.Closed.Proofs.Trajectory.Continuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.HomotopyContinuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CompositeEscape
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CentredDecay
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SlowSegment

/-!
# Decay of the rigid solutions of long composites

Along sequences of lengths the solutions of value at most zero neither bubble nor escape, so
for large lengths their components in the first frame have bounded velocity everywhere and small
velocity away from the two interpolations.  On the three segments left the velocity decays
exponentially into them, and with it all derivatives of the solutions, in their own gauge.

## Main results

* `FarTopology.InstantonClosed.exists_radius_composite_quiet`: the velocity is small far from the
  interpolations.
* `FarTopology.InstantonClosed.exists_decay_composite_of_value_nonpos`: the decay.
* `FarTopology.InstantonClosed.exists_decay_composite`: that of the rigid solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

section Data

variable (H : Homotopy P π P' π') (K : Homotopy P' π' P π)

/-- A solution of the composite data solves the equation of each interpolation up to the other. -/
theorem flow_of_isPathSolution_concat {T : ℝ} (hT : 4 ≤ T) {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    {α γ : Form M} {u : ℝ → Form M} (hu : IsPathSolution e F (concatGradient H K T) α γ u) :
    (∀ t < T - 1, formVelocity u t = matForm (H.frameVelocity (t + T)) (u t) +
        starCurvature (H.frame (t + T)) (u t) + H.gradient (t + T) (u t)) ∧
      ∀ t > 1 - T, formVelocity u t = matForm (K.frameVelocity (t - T)) (u t) +
        starCurvature (K.frame (t - T)) (u t) + K.gradient (t - T) (u t) := by
  have h := (isPathSolution_contraction_zero_iff H K (F := fun _ => F) (c := fun _ _ _ => 0)
    (show 1 ≤ T by linarith) hl hr rfl α γ u).1
    (by rw [funext (contractionGradient_zero H K (c := fun _ _ _ => 0) rfl)]; exact hu)
  have hH : ∀ t ≤ 0, formVelocity u t = matForm (H.frameVelocity (t + T)) (u t) +
      starCurvature (H.frame (t + T)) (u t) + H.gradient (t + T) (u t) := fun t ht =>
    funext fun a => funext fun x => h.2.2.1 t ht a x
  have hK : ∀ t, 0 ≤ t → formVelocity u t = matForm (K.frameVelocity (t - T)) (u t) +
      starCurvature (K.frame (t - T)) (u t) + K.gradient (t - T) (u t) := fun t ht =>
    funext fun a => funext fun x => h.2.2.2.1 t ht a x
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt t 0 with h0 | h0
    · exact hH t h0
    · rw [hK t h0.le, flowField_of_neg K (by linarith), flowField_of_one_lt H (by linarith)]
  · rcases le_or_gt 0 t with h0 | h0
    · exact hK t h0
    · rw [hH t h0.le, flowField_of_one_lt H (by linarith), flowField_of_neg K (by linarith)]

/-- The components of a solution in the first frame, near a time up to the end of the middle
segment: those of a translate along the first interpolation. -/
theorem fixedComponents_composite_left {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (u : ℝ → Form M) {t : ℝ} (ht : t ≤ T) :
    fixedComponents e F u t = fixedComponents e H.frame (fun s => u (s + -T)) (t + T) := by
  have hF : F t = H.frame (t + T) := by
    rcases le_total t 0 with h | h
    · exact hl t h
    · rw [hr t h, K.frame_left _ (by linarith), H.frame_right _ (by linarith)]
  simp only [fixedComponents, symmMatrix, hF, add_neg_cancel_right]

/-- The components of a solution in the first frame, near a time from the start of the middle
segment: those of a translate along the second interpolation, turned to the first frame. -/
theorem fixedComponents_composite_right {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (u : ℝ → Form M) {t : ℝ} (ht : 1 - T ≤ t) :
    fixedComponents e F u t =
      matForm (e'.transition e) (fixedComponents e' K.frame (fun s => u (s + T)) (t - T)) := by
  have hF : F t = K.frame (t - T) := by
    rcases le_total 0 t with h | h
    · exact hr t h
    · rw [hl t h, H.frame_right _ (by linarith), K.frame_left _ (by linarith)]
  simp only [fixedComponents, symmMatrix, hF, sub_add_cancel, matForm_matForm,
    transition_mul_transition]

/-- Near a time before the end of the middle segment all velocities of the components are those of
the translate along the first interpolation. -/
theorem iterate_formVelocity_composite_left {T : ℝ} (hT : 1 ≤ T) {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (u : ℝ → Form M) {t : ℝ} (ht : t < T) (k : ℕ) :
    formVelocity^[k] (fixedComponents e F u) t =
      formVelocity^[k] (fixedComponents e H.frame fun s => u (s + -T)) (t + T) := by
  rw [(eventually_formVelocity_iterate_eq ((eventually_lt_nhds ht).mono fun r hr' =>
    fixedComponents_composite_left H K hT hl hr u hr'.le) k).self_of_nhds,
    iterate_formVelocity_comp_add]

/-- The components of a solution between the interpolations. -/
theorem fixedComponents_composite_middle {T : ℝ} {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (u : ℝ → Form M) {t : ℝ} (ht : |t| ≤ T - 1) :
    fixedComponents e F u t = matForm (e'.transition e) (u t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have hF : F t = e' := by
    rcases le_total t 0 with h | h
    · rw [hl t h, H.frame_right _ (by linarith)]
    · rw [hr t h, K.frame_left _ (by linarith)]
  simp only [fixedComponents, symmMatrix, hF]

/-- The components of a solution outside the interpolations are its own. -/
theorem fixedComponents_composite_outer {T : ℝ} {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (u : ℝ → Form M) {t : ℝ} (ht : T + 1 ≤ |t|) : fixedComponents e F u t = u t := by
  simp only [fixedComponents, symmMatrix, compositeFrame_eq H K hl hr ht, transition_self_eq_one,
    matForm_one]

variable [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- The velocity of the components is bounded by the field. -/
theorem exists_norm_components_velocity_le :
    ∃ C, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ t V,
      formVelocity A t = matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) +
        H.gradient t (A t) →
      (∀ i x, ‖(starCurvature (H.frame t) (A t) + H.gradient t (A t)) i x‖ ≤ V) →
      ∀ i x, ‖formVelocity (fixedComponents e H.frame A) t i x‖ ≤ C * V := by
  obtain ⟨C₀, hC₀, hF⟩ := exists_isFramePathBounded_homotopy H
  refine ⟨3 * C₀, by positivity, fun A hA hA' t V hflow hV i x => ?_⟩
  rw [formVelocity_fixedComponents, movingVelocity_eq_of_flow H hA hA' hflow, hflow, add_assoc,
    add_sub_cancel_left]
  refine (norm_matForm_le (fun a b => (hF.entries t x a b).2.1) _ i).trans ?_
  calc C₀ * ∑ b, ‖(starCurvature (H.frame t) (A t) + H.gradient t (A t)) b x‖
      ≤ C₀ * ∑ _b : Fin 3, V := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hV b x) hC₀
    _ = 3 * C₀ * V := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The sizes of forms turned from one still frame to another. -/
theorem exists_norm_matForm_transition_le (e e' : OrientedFrame o) :
    ∃ C, 0 ≤ C ∧ ∀ (X : Form M) (x : M) (R : ℝ), (∀ i, ‖X i x‖ ≤ R) →
      ∀ i, ‖matForm (e'.transition e) X i x‖ ≤ C * R := by
  obtain ⟨W, hW, hW'⟩ := exists_bound_transition_apply e' e
  refine ⟨3 * W, by positivity, fun X x R hR i => ?_⟩
  refine (norm_matForm_le (fun a b => hW' a b x) X i).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hR b) hW).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Data

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) (d : OrientationData P π) {f f' : Form M → ℝ}
  (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
    perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
      1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
  (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
    0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
  (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
    0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q))
  {a z : IrreducibleCriticalClass P π} {U : ℝ → (ℝ → OrientedFrame o) → Set (ℝ → Form M)}
  (hU : ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
    (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ U T F, ∃ g ∈ gaugeGroup M,
        IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u ∧
          pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0)

include hπ hπ' hinv hinv' hone hone' hnonneg hnonneg' hU

/-- **No bubbles and no escape of solutions**: along a sequence of lengths a subsequence has
bounded velocity in windows about the interpolations and small velocity at given times far from
both. -/
theorem exists_subseq_rigid_quiet :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T : ℕ → ℝ, (∀ n, T₀ ≤ T n) → Tendsto T atTop atTop →
      ∀ F : ℕ → ℝ → OrientedFrame o, (∀ n, ∀ t ≤ 0, F n t = H.frame (t + T n)) →
        (∀ n t, 0 ≤ t → F n t = K.frame (t - T n)) →
        ∀ u : ℕ → ℝ → Form M,
          (∀ n, u n ∈ U (T n) (F n)) →
          ∀ (s : ℕ → ℝ) {ε : ℝ}, 0 < ε → ∃ φ : ℕ → ℕ, StrictMono φ ∧
            (∀ R : ℝ, ∃ V : ℝ, ∀ᶠ k in atTop, ∀ t, |t| ≤ R → ∀ i x,
              ‖(starCurvature (H.frame t) (u (φ k) (-T (φ k) + t)) +
                  H.gradient t (u (φ k) (-T (φ k) + t))) i x‖ ≤ V ∧
                ‖(starCurvature (K.frame t) (u (φ k) (T (φ k) + t)) +
                  K.gradient t (u (φ k) (T (φ k) + t))) i x‖ ≤ V) ∧
            ∀ᶠ k in atTop, ∀ i x,
              (s (φ k) ≤ -T (φ k) - φ k →
                ‖vectorField P π (u (φ k) (s (φ k))) i x‖ ≤ ε) ∧
              (|s (φ k)| ≤ T (φ k) - φ k →
                ‖vectorField P' π' (u (φ k) (s (φ k))) i x‖ ≤ ε) ∧
              (T (φ k) + φ k ≤ s (φ k) →
                ‖vectorField P π (u (φ k) (s (φ k))) i x‖ ≤ ε) := by
  have := finite_criticalClass P π hπ
  have := finite_criticalClass P' π' hπ'
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hU
  refine ⟨max 4 T₁, le_max_left _ _, fun T hT hTtop F hl hr u hu s ε hε => ?_⟩
  choose g hg hsol hval using fun n =>
    hT₁ (T n) ((le_max_right 4 T₁).trans (hT n)) (F n) (hl n) (hr n) (u n) (hu n)
  have hT4 := fun n => (le_max_left 4 T₁).trans (hT n)
  have hflow := fun n => flow_of_isPathSolution_concat H K (hT4 n) (hl n) (hr n) (hsol n)
  have hz := rep_mem_criticalSet d z
  exact (exists_subseq_composite_quiet H K (hasJetBounds P π) (hasJetBounds P' π')
    (hasFieldJetBounds_continuationField H) (hasFieldJetBounds_continuationField K)
    (hasContinuations P π) (hasContinuations P' π') (hasFieldContinuations_continuationField H)
    (hasFieldContinuations_continuationField K) (exists_gap_of_isGeneric P π hπ.2)
    (exists_gap_of_isGeneric P' π' hπ'.2) hinv hinv' hone hone' hnonneg hnonneg' hT4 hTtop
    (fun n => (hsol n).2.1) (fun n => (hsol n).1) (fun n => (hflow n).1) (fun n => (hflow n).2)
    (α := fun _ => d.rep a) (fun n => (hsol n).2.2.2.1) (fun n => (hsol n).2.2.2.2)
    (fun _ => isConnection_rep d a) (fun n => isConnection_gaugeTransform e (hg n) hz.1)
    (rep_mem_criticalSet d a) hz (fun _ => rfl)
    (fun n => GaugeSpace.point_gaugeTransform hz.1 (hg n)) le_rfl
    (fun n => by
      have h := hval n
      rwa [pathValue, hinv _ (hg n) _ hz.1] at h) s hε).2

/-- **The velocity is small far from the interpolations**, with one radius for all large
lengths. -/
theorem exists_radius_composite_quiet {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ U T F, ∀ s i x,
        (s ≤ -T - R → ‖vectorField P π (u s) i x‖ ≤ ε) ∧
        (|s| ≤ T - R → ‖vectorField P' π' (u s) i x‖ ≤ ε) ∧
        (T + R ≤ s → ‖vectorField P π (u s) i x‖ ≤ ε) := by
  obtain ⟨T₀, -, hq⟩ := exists_subseq_rigid_quiet H K d hπ hπ' hinv hinv' hone hone' hnonneg
    hnonneg' hU
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ T, max T₀ n ≤ T ∧ ∃ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) ∧ (∀ t, 0 ≤ t → F t = K.frame (t - T)) ∧
      ∃ u ∈ U T F, ∃ s i x,
        ¬ ((s ≤ -T - n → ‖vectorField P π (u s) i x‖ ≤ ε) ∧
          (|s| ≤ T - n → ‖vectorField P' π' (u s) i x‖ ≤ ε) ∧
          (T + n ≤ s → ‖vectorField P π (u s) i x‖ ≤ ε)) := fun n => by
    by_contra h
    refine hcon ⟨n, n.cast_nonneg, eventually_atTop.2
      ⟨max T₀ n, fun T hT F hl hr u hu s i x => ?_⟩⟩
    by_contra h'
    exact h ⟨T, hT, F, hl, hr, u, hu, s, i, x, h'⟩
  choose T hT F hl hr u hu s i x hbad using hbad
  obtain ⟨φ, -, -, hφ⟩ := hq T (fun n => (le_max_left _ _).trans (hT n))
    (tendsto_atTop_mono (fun n => (le_max_right T₀ _).trans (hT n)) tendsto_natCast_atTop_atTop)
    F hl hr u hu s hε
  obtain ⟨k, hk⟩ := hφ.exists
  exact hbad (φ k) (hk (i (φ k)) (x (φ k)))

/-- **The velocity is bounded in windows about the interpolations.** -/
theorem exists_bound_composite_window (R : ℝ) :
    ∃ V : ℝ, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ U T F, ∀ t, |t| ≤ R → ∀ i x,
        ‖(starCurvature (H.frame t) (u (-T + t)) + H.gradient t (u (-T + t))) i x‖ ≤ V ∧
          ‖(starCurvature (K.frame t) (u (T + t)) + K.gradient t (u (T + t))) i x‖ ≤ V := by
  obtain ⟨T₀, -, hq⟩ := exists_subseq_rigid_quiet H K d hπ hπ' hinv hinv' hone hone' hnonneg
    hnonneg' hU
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ T, max T₀ n ≤ T ∧ ∃ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) ∧ (∀ t, 0 ≤ t → F t = K.frame (t - T)) ∧
      ∃ u ∈ U T F, ∃ t, |t| ≤ R ∧ ∃ i x,
        ¬ (‖(starCurvature (H.frame t) (u (-T + t)) + H.gradient t (u (-T + t))) i x‖ ≤ n ∧
          ‖(starCurvature (K.frame t) (u (T + t)) + K.gradient t (u (T + t))) i x‖ ≤ n) :=
    fun n => by
    by_contra h
    refine hcon ⟨n, eventually_atTop.2 ⟨max T₀ n, fun T hT F hl hr u hu t ht i x => ?_⟩⟩
    by_contra h'
    exact h ⟨T, hT, F, hl, hr, u, hu, t, ht, i, x, h'⟩
  choose T hT F hl hr u hu t ht i x hbad using hbad
  obtain ⟨φ, hφ, hwin, -⟩ := hq T (fun n => (le_max_left _ _).trans (hT n))
    (tendsto_atTop_mono (fun n => (le_max_right T₀ _).trans (hT n)) tendsto_natCast_atTop_atTop)
    F hl hr u hu (fun _ => 0) one_pos
  obtain ⟨V, hV⟩ := hwin R
  obtain ⟨k, hk, hk'⟩ := (hV.and ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
    (eventually_ge_atTop V))).exists
  have h := hk (t (φ k)) (ht _) (i (φ k)) (x (φ k))
  exact hbad (φ k) ⟨h.1.trans hk', h.2.trans hk'⟩

/-- **The components have bounded velocity everywhere.** -/
theorem exists_bound_composite_velocity :
    ∃ V : ℝ, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ U T F, ∀ t i x,
        ‖formVelocity (fixedComponents e F u) t i x‖ ≤ V := by
  obtain ⟨R₀, hR₀, hquiet⟩ := exists_radius_composite_quiet H K d hπ hπ' hinv hinv' hone hone'
    hnonneg hnonneg' hU one_pos
  obtain ⟨W, hwin⟩ := exists_bound_composite_window H K d hπ hπ' hinv hinv' hone hone'
    hnonneg hnonneg' hU (R₀ + 3)
  obtain ⟨C₁, -, hC₁⟩ := exists_norm_components_velocity_le H
  obtain ⟨C₂, -, hC₂⟩ := exists_norm_components_velocity_le K
  obtain ⟨C, -, hC⟩ := exists_norm_matForm_transition_le e e'
  refine ⟨max (max (C₁ * W) (C * (C₂ * W))) (max 1 C), ?_⟩
  filter_upwards [hquiet, hwin, eventually_ge_atTop (R₀ + 8), hU] with
    T hq hw hT hs₀ F hl hr u hu t i x
  obtain ⟨g, hg, hsol, -⟩ := hs₀ F hl hr u hu
  obtain ⟨hH, hK⟩ := flow_of_isPathSolution_concat H K (by linarith) hl hr hsol
  set D := fixedComponents e F u
  rcases lt_or_ge |t + T| (R₀ + 3) with h1 | h1
  · have h1' := abs_lt.1 h1
    rw [show formVelocity D t = _ from
      iterate_formVelocity_composite_left H K (by linarith) hl hr u (by linarith [h1'.2]) 1]
    refine ((hC₁ _ (isSmoothPath_comp_add hsol.2.1 _) (fun s => hsol.1 _) (t + T) W ?_ ?_ i x).trans
      (le_max_left _ _)).trans (le_max_left _ _)
    · rw [show formVelocity (fun s => u (s + -T)) (t + T) = formVelocity u (t + T + -T) from
        congrFun (iterate_formVelocity_comp_add u (-T) 1) (t + T), add_neg_cancel_right,
        hH t (by linarith [h1'.2])]
    · intro j y
      simp only [add_neg_cancel_right]
      simpa only [neg_add_cancel_comm_assoc] using (hw F hl hr u hu (t + T) h1.le j y).1
  rcases lt_or_ge |t - T| (R₀ + 3) with h2 | h2
  · have h2' := abs_lt.1 h2
    have hev : ∀ᶠ r in 𝓝 t, D r =
        matForm (e'.transition e) (fixedComponents e' K.frame (fun s => u (s + T)) (r + -T)) :=
      (eventually_gt_nhds (show 1 - T < t by linarith [h2'.1])).mono fun r hr' => by
        rw [← sub_eq_add_neg]
        exact fixedComponents_composite_right H K (by linarith) hl hr u hr'.le
    have hsK : IsSmoothPath (fixedComponents e' K.frame fun s => u (s + T)) :=
      isSmoothPath_fixedComponents (isSmoothFramePath_homotopy K)
        (isSmoothPath_comp_add hsol.2.1 _)
    rw [show formVelocity D t = _ from (eventually_formVelocity_iterate_eq hev 1).self_of_nhds,
      formVelocity_iterate_matForm _ (isSmoothPath_comp_add hsK (-T)) 1,
      iterate_formVelocity_comp_add]
    refine ((hC _ x _ (fun j => hC₂ _ (isSmoothPath_comp_add hsol.2.1 _) (fun s => hsol.1 _)
      (t + -T) W ?_ (fun k y => ?_) j x) i).trans (le_max_right _ _)).trans (le_max_left _ _)
    · rw [show formVelocity (fun s => u (s + T)) (t + -T) = formVelocity u (t + -T + T) from
        congrFun (iterate_formVelocity_comp_add u T 1) (t + -T), neg_add_cancel_right,
        hK t (by linarith [h2'.1]), sub_eq_add_neg]
    · simp only [neg_add_cancel_right]
      simpa only [add_add_neg_cancel'_right, add_comm T, neg_add_cancel_right] using
        (hw F hl hr u hu (t + -T) (by rw [← sub_eq_add_neg]; exact h2.le) k y).2
  have hcase : t ≤ -T - (R₀ + 3) ∨ |t| ≤ T - (R₀ + 3) ∨ T + (R₀ + 3) ≤ t := by
    rcases le_abs.1 h1 with h | h <;> rcases le_abs.1 h2 with h' | h'
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩))
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  rcases hcase with h | h | h
  · have hev : ∀ᶠ r in 𝓝 t, D r = u r := (eventually_lt_nhds (show t < -T - 1 by linarith)).mono
      fun r hr' => fixedComponents_composite_outer H K hl hr u
        (by rw [abs_of_neg (by linarith)]; linarith)
    rw [show formVelocity D t = _ from (eventually_formVelocity_iterate_eq hev 1).self_of_nhds,
      Function.iterate_one, hH t (by linarith), flowField_of_neg H (by linarith)]
    exact (((hq F hl hr u hu t i x).1 (by linarith)).trans (le_max_left _ _)).trans
      (le_max_right _ _)
  · have hev : ∀ᶠ r in 𝓝 t, D r = matForm (e'.transition e) (u r) := by
      filter_upwards [(continuous_abs.tendsto t).eventually
        (eventually_lt_nhds (show |t| < T - 1 by linarith))] with r hr'
      exact fixedComponents_composite_middle H K hl hr u hr'.le
    rw [show formVelocity D t = _ from (eventually_formVelocity_iterate_eq hev 1).self_of_nhds,
      formVelocity_iterate_matForm _ hsol.2.1 1]
    beta_reduce
    rw [Function.iterate_one, hH t (by linarith [(abs_le.1 h).2]),
      flowField_of_one_lt H (by linarith [(abs_le.1 h).1])]
    refine ((hC _ x 1 (fun j => (hq F hl hr u hu t j x).2.1 (by linarith)) i).trans
      (mul_one C).le).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hev : ∀ᶠ r in 𝓝 t, D r = u r := (eventually_gt_nhds (show T + 1 < t by linarith)).mono
      fun r hr' => fixedComponents_composite_outer H K hl hr u
        (by rw [abs_of_pos (by linarith)]; linarith)
    rw [show formVelocity D t = _ from (eventually_formVelocity_iterate_eq hev 1).self_of_nhds,
      Function.iterate_one, hK t (by linarith), flowField_of_one_lt K (by linarith)]
    exact (((hq F hl hr u hu t i x).2.2 (by linarith)).trans (le_max_left _ _)).trans
      (le_max_right _ _)

/-- **The components have all derivatives bounded near each time, in some gauge.** -/
theorem exists_windows_composite :
    ∃ B : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ U T F, ∀ t,
        ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k v i x, ‖e.iteratedDeriv v
          (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e F u r)) s i) x‖ ≤
            B k v := by
  obtain ⟨V, hV⟩ := exists_bound_composite_velocity H K d hπ hπ' hinv hinv' hone hone' hnonneg
    hnonneg' hU
  obtain ⟨C, -, hC⟩ := exists_norm_matForm_transition_le e' e
  obtain ⟨B₁, hB₁⟩ := hasFieldJetBounds_continuationField H V 3 1 one_pos
  obtain ⟨B₂, hB₂⟩ := hasFieldJetBounds_continuationField K (C * V) 3 1 one_pos
  obtain ⟨B₃, hB₃⟩ := exists_windows_transition e' e B₂
  refine ⟨fun k v => max (B₁ k v) (B₃ k v), ?_⟩
  filter_upwards [hV, eventually_ge_atTop (4 : ℝ), hU] with T hv hT hs₀ F hl hr u hu t
  obtain ⟨g, hg, hsol, -⟩ := hs₀ F hl hr u hu
  obtain ⟨hH, hK⟩ := flow_of_isPathSolution_concat H K hT hl hr hsol
  rcases le_or_gt t 0 with ht | ht
  · set A := fun s => u (s + -T)
    have hA : IsSmoothPath A := isSmoothPath_comp_add hsol.2.1 _
    set D := fixedComponents e H.frame A
    have hD : IsSmoothPath D := isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hA
    obtain ⟨h, hh, hb⟩ := hB₁ D hD (fun s => isConnection_fixedComponents (fun r => hsol.1 _) s)
      (t + T - 1) (t + T + 2) (by linarith)
      (fun s hs => (formVelocity_fixedComponents_eq_iff H isOpen_univ
        (fun i => (hA i).contMDiffOn) (fun r _ => hsol.1 _) (mem_univ s)).2 (by
          rw [show formVelocity A s = formVelocity u (s + -T) from
            congrFun (iterate_formVelocity_comp_add u (-T) 1) s, hH _ (by linarith [hs.2]),
            neg_add_cancel_right]))
      (fun s hs i x => by
        have h' := hv F hl hr u hu (s + -T) i x
        rwa [show formVelocity (fixedComponents e F u) (s + -T) = _ from
          iterate_formVelocity_composite_left H K (by linarith) hl hr u
            (by linarith [hs.2]) 1, neg_add_cancel_right] at h')
    refine ⟨h, hh, fun s hs k v i x => ?_⟩
    have hev : ∀ᶠ r in 𝓝 s, gaugeTransform e h (fixedComponents e F u r) =
        gaugeTransform e h (D (r + T)) :=
      (eventually_lt_nhds (show s < T by linarith [hs.2])).mono fun r hr' =>
        congrArg _ (fixedComponents_composite_left H K (by linarith) hl hr u hr'.le)
    rw [(eventually_formVelocity_iterate_eq hev k).self_of_nhds,
      iterate_formVelocity_comp_add (fun r => gaugeTransform e h (D r)) T k]
    exact (hb (s + T) ⟨by linarith [hs.1], by linarith [hs.2]⟩ k v i x).trans (le_max_left _ _)
  · set A := fun s => u (s + T)
    have hA : IsSmoothPath A := isSmoothPath_comp_add hsol.2.1 _
    set D := fixedComponents e' K.frame A
    have hD : IsSmoothPath D := isSmoothPath_fixedComponents (isSmoothFramePath_homotopy K) hA
    set Du := fixedComponents e F u
    have hDu : IsSmoothPath Du := isSmoothPath_fixedComponents (isSmoothFramePath_of_smooth
      (isSmoothFamily_compositeFrame H K hl hr (by linarith))) hsol.2.1
    have hrel : ∀ r, 1 - T ≤ r → D (r + -T) = matForm (e.transition e') (Du r) := fun r hr' => by
      rw [show Du r = _ from fixedComponents_composite_right H K (by linarith) hl hr u hr',
        matForm_transition_symm, sub_eq_add_neg]
    obtain ⟨h, hh, hb⟩ := hB₂ D hD (fun s => isConnection_fixedComponents (fun r => hsol.1 _) s)
      (t - T - 1) (t - T + 2) (by linarith)
      (fun s hs => (formVelocity_fixedComponents_eq_iff K isOpen_univ
        (fun i => (hA i).contMDiffOn) (fun r _ => hsol.1 _) (mem_univ s)).2 (by
          rw [show formVelocity A s = formVelocity u (s + T) from
            congrFun (iterate_formVelocity_comp_add u T 1) s, hK _ (by linarith [hs.1]),
            add_sub_cancel_right]))
      (fun s hs i x => by
        have hev : ∀ᶠ r in 𝓝 (s + T), D (r + -T) = matForm (e.transition e') (Du r) :=
          (eventually_gt_nhds (show 1 - T < s + T by linarith [hs.1])).mono fun r hr' =>
            hrel r hr'.le
        have h1 := (eventually_formVelocity_iterate_eq hev 1).self_of_nhds
        rw [formVelocity_iterate_matForm _ hDu 1, iterate_formVelocity_comp_add] at h1
        simp only [Function.iterate_one, add_neg_cancel_right] at h1
        rw [h1]
        exact hC _ x V (fun j => hv F hl hr u hu (s + T) j x) i)
    obtain ⟨h', hh', hb'⟩ := hB₃ Du (fun r => D (r + -T)) hDu (isSmoothPath_comp_add hD _) t
      (fun s hs => (eventually_gt_nhds (show 1 - T < s by linarith [hs.1])).mono fun r hr' =>
        hrel r hr'.le)
      ⟨h, hh, fun s hs k v i x => by
        rw [iterate_formVelocity_comp_add (fun r => gaugeTransform e' h (D r)) (-T) k]
        exact hb (s + -T) ⟨by linarith [hs.1], by linarith [hs.2]⟩ k v i x⟩
    exact ⟨h', hh', fun s hs k v i x => (hb' s hs k v i x).trans (le_max_right _ _)⟩

/-- **The velocity of the components decays away from the interpolations.** -/
theorem exists_velocity_decay_composite :
    ∃ δ > 0, ∃ C : ℝ, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ U T F, ∀ t i x,
        ‖formVelocity (fixedComponents e F u) t i x‖ ≤
          C * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)) := by
  have := finite_criticalClass P π hπ
  have := finite_criticalClass P' π' hπ'
  obtain ⟨B, hB⟩ := exists_windows_composite H K d hπ hπ' hinv hinv' hone hone' hnonneg hnonneg'
    hU
  obtain ⟨B', hB'⟩ := exists_windows_transition e e' B
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, K₁, hK₁⟩ :=
    exists_velocity_decay_of_slow (P := P) (π := π) (exists_gap_of_isGeneric P π hπ.2) B
  obtain ⟨δ₂, hδ₂, ε₂, hε₂, K₂, hK₂⟩ :=
    exists_velocity_decay_of_slow (P := P') (π := π') (exists_gap_of_isGeneric P' π' hπ'.2) B'
  obtain ⟨R₀, hR₀, hquiet⟩ := exists_radius_composite_quiet H K d hπ hπ' hinv hinv' hone hone'
    hnonneg hnonneg' hU (lt_min hε₁ hε₂)
  obtain ⟨V, hV⟩ := exists_bound_composite_velocity H K d hπ hπ' hinv hinv' hone hone' hnonneg
    hnonneg' hU
  obtain ⟨C, hC0, hC⟩ := exists_norm_matForm_transition_le e e'
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set R := R₀ + 3
  set N := max (max (|K₁| * Real.exp (δ * R)) (C * (|K₂| * Real.exp (δ * R))))
    (|V| * Real.exp (δ * R))
  refine ⟨δ, hδ, N, ?_⟩
  filter_upwards [hB, hquiet, hV, eventually_ge_atTop (R + 1), hU] with
    T hb hq hv hT hs₀ F hl hr u hu t i x
  obtain ⟨g, hg, hsol, -⟩ := hs₀ F hl hr u hu
  obtain ⟨hH, hK⟩ := flow_of_isPathSolution_concat H K (by simp only [R] at hT; linarith) hl hr hsol
  set w := Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)
  have hw1 : Real.exp (-δ * |t + T|) ≤ w := le_add_of_nonneg_right (Real.exp_pos _).le
  have hw2 : Real.exp (-δ * |t - T|) ≤ w := le_add_of_nonneg_left (Real.exp_pos _).le
  -- a factor for the radius
  have hfac : ∀ m c δ', δ ≤ δ' → 0 ≤ m → c ≤ R + m →
      Real.exp (-δ' * m) ≤ Real.exp (δ * R) * Real.exp (-δ * c) := fun m c δ' h hm hc => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right h hm, mul_le_mul_of_nonneg_left hc hδ.le]
  rcases lt_or_ge |t + T| R with h1 | h1
  · refine ((hv F hl hr u hu t i x).trans (le_abs_self V)).trans (le_trans ?_
      (mul_le_mul (le_max_right _ _) hw1 (Real.exp_pos _).le (le_max_of_le_right (by positivity))))
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (abs_nonneg V) (Real.one_le_exp (by nlinarith))
  rcases lt_or_ge |t - T| R with h2 | h2
  · refine ((hv F hl hr u hu t i x).trans (le_abs_self V)).trans (le_trans ?_
      (mul_le_mul (le_max_right _ _) hw2 (Real.exp_pos _).le (le_max_of_le_right (by positivity))))
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (abs_nonneg V) (Real.one_le_exp (by nlinarith))
  set D := fixedComponents e F u
  have hD : IsSmoothPath D := isSmoothPath_fixedComponents (isSmoothFramePath_of_smooth
    (isSmoothFamily_compositeFrame H K hl hr (by simp only [R] at hT; linarith))) hsol.2.1
  -- the windows of the solution on the outer segments
  have houter : ∀ s, T + 1 < |s| → ∀ᶠ r in 𝓝 s, D r = u r := fun s hs =>
    ((continuous_abs.tendsto s).eventually (eventually_gt_nhds hs)).mono fun r hr' =>
      fixedComponents_composite_outer H K hl hr u hr'.le
  have hwin : ∀ s, T + 1 < |s| → ∃ h ∈ gaugeGroup M, ∀ k v j y, ‖e.iteratedDeriv v
      (formVelocity^[k] (fun r => gaugeTransform e h (u r)) s j) y‖ ≤ B k v := fun s hs => by
    obtain ⟨h, hh, hb⟩ := hb F hl hr u hu s
    refine ⟨h, hh, fun k v j y => ?_⟩
    rw [(eventually_formVelocity_iterate_eq ((houter s hs).mono fun r hr' =>
      congrArg (gaugeTransform e h) hr'.symm) k).self_of_nhds]
    exact hb s ⟨le_rfl, by linarith⟩ k v j y
  have hcase : t ≤ -T - R ∨ |t| ≤ T - R ∨ T + R ≤ t := by
    rcases le_abs.1 h1 with h | h <;> rcases le_abs.1 h2 with h' | h'
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩))
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  have hN : 0 ≤ N := le_max_of_le_right (by positivity)
  simp only [R] at hT
  rcases hcase with h | h | h
  · have hout : ∀ s ≤ -T - R, T + 1 < |s| := fun s hs => by
      simp only [R] at hs
      rw [abs_of_neg (by linarith)]
      linarith
    rw [show formVelocity D t = _ from
      (eventually_formVelocity_iterate_eq (houter t (hout t h)) 1).self_of_nhds]
    refine (hK₁ u hsol.2.1 hsol.1 (t + (t + T + R)) (-T - R)
      (fun s hs => (hH s (by linarith [hs.2])).trans (flowField_of_neg H (by
        simp only [R] at hs; linarith [hs.2]) _))
      (fun s hs => hwin s (hout s hs.2))
      (fun s hs j y => ?_) t ⟨by linarith, h⟩ i x).trans ?_
    · simp only [R] at hs
      rw [hH s (by linarith [hs.2]), flowField_of_neg H (by linarith [hs.2])]
      exact ((hq F hl hr u hu s j y).1 (by linarith [hs.2])).trans (min_le_left _ _)
    · refine (mul_le_mul_of_nonneg_right (le_abs_self K₁) (Real.exp_pos _).le).trans ?_
      refine (mul_le_mul_of_nonneg_left (hfac _ |t + T| δ₁ (min_le_left _ _)
        (le_min (by linarith) (by linarith)) ?_) (abs_nonneg K₁)).trans ?_
      · rw [min_eq_left (by linarith), abs_of_neg (by linarith)]
        linarith
      · rw [← mul_assoc]
        exact mul_le_mul (le_max_of_le_left (le_max_left _ _)) hw1 (Real.exp_pos _).le hN
  · have hmid : ∀ s, |s| < T - 1 → ∀ᶠ r in 𝓝 s, D r = matForm (e'.transition e) (u r) :=
      fun s hs => ((continuous_abs.tendsto s).eventually (eventually_lt_nhds hs)).mono fun r hr' =>
        fixedComponents_composite_middle H K hl hr u hr'.le
    obtain ⟨h1', h2'⟩ := abs_le.1 h
    rw [show formVelocity D t = _ from (eventually_formVelocity_iterate_eq
      (hmid t (by simp only [R] at h; linarith)) 1).self_of_nhds,
      formVelocity_iterate_matForm _ hsol.2.1 1]
    refine (hC _ x (|K₂| * (Real.exp (δ * R) * w)) (fun j => ?_) i).trans ?_
    · rw [Function.iterate_one]
      refine (hK₂ u hsol.2.1 hsol.1 (-T + R) (T - R)
        (fun s hs => (hK s (by simp only [R] at hs; linarith [hs.1])).trans
          (flowField_of_neg K (by simp only [R] at hs; linarith [hs.2]) _))
        (fun s hs => ?_) (fun s hs k y => ?_) t ⟨by linarith, h2'⟩ j x).trans ?_
      · obtain ⟨h', hh', hb'⟩ := hB' u D hsol.2.1 hD s (fun r hr' => hmid r (abs_lt.2
          ⟨by simp only [R] at hs; linarith [hs.1, hr'.1],
            by simp only [R] at hs; linarith [hs.2, hr'.2]⟩)) (hb F hl hr u hu s)
        exact ⟨h', hh', fun k v j y => hb' s ⟨le_rfl, by linarith⟩ k v j y⟩
      · simp only [R] at hs
        rw [hK s (by linarith [hs.1]), flowField_of_neg K (by linarith [hs.2])]
        exact ((hq F hl hr u hu s k y).2.1
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).trans (min_le_right _ _)
      · refine (mul_le_mul_of_nonneg_right (le_abs_self K₂) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K₂))
        have h0 : 0 ≤ min (t - (-T + R)) (T - R - t) := le_min (by linarith) (by linarith)
        rcases min_choice (t - (-T + R)) (T - R - t) with hmin | hmin
        · exact (hfac _ |t + T| δ₂ (min_le_right _ _) h0 (by
            rw [hmin, abs_of_nonneg (by linarith)]; linarith)).trans
            (mul_le_mul_of_nonneg_left hw1 (Real.exp_pos _).le)
        · exact (hfac _ |t - T| δ₂ (min_le_right _ _) h0 (by
            rw [hmin, abs_of_nonpos (by linarith)]; linarith)).trans
            (mul_le_mul_of_nonneg_left hw2 (Real.exp_pos _).le)
    · rw [← mul_assoc, ← mul_assoc, mul_assoc C]
      exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) (by positivity)
  · have hout : ∀ s, T + R ≤ s → T + 1 < |s| := fun s hs => by
      simp only [R] at hs
      rw [abs_of_pos (by linarith)]
      linarith
    rw [show formVelocity D t = _ from
      (eventually_formVelocity_iterate_eq (houter t (hout t h)) 1).self_of_nhds]
    refine (hK₁ u hsol.2.1 hsol.1 (T + R) (t + (t - T - R))
      (fun s hs => (hK s (by simp only [R] at hs; linarith [hs.1])).trans
        (flowField_of_one_lt K (by simp only [R] at hs; linarith [hs.1]) _))
      (fun s hs => hwin s (hout s hs.1))
      (fun s hs j y => ?_) t ⟨h, by linarith⟩ i x).trans ?_
    · simp only [R] at hs
      rw [hK s (by linarith [hs.1]), flowField_of_one_lt K (by linarith [hs.1])]
      exact ((hq F hl hr u hu s j y).2.2 (by linarith [hs.1])).trans (min_le_left _ _)
    · refine (mul_le_mul_of_nonneg_right (le_abs_self K₁) (Real.exp_pos _).le).trans ?_
      refine (mul_le_mul_of_nonneg_left (hfac _ |t - T| δ₁ (min_le_left _ _)
        (le_min (by linarith) (by linarith)) ?_) (abs_nonneg K₁)).trans ?_
      · rw [min_eq_left (by linarith), abs_of_pos (by simp only [R] at h; linarith)]
        linarith
      · rw [← mul_assoc]
        exact mul_le_mul (le_max_of_le_left (le_max_left _ _)) hw2 (Real.exp_pos _).le hN

/-- **The solutions of value at most zero of long composites decay away from the two
interpolations** with all derivatives. -/
theorem exists_decay_composite_of_value_nonpos :
    ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ U T F, ∀ j w t i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)) := by
  obtain ⟨B, hB⟩ := exists_windows_composite H K d hπ hπ' hinv hinv' hone hone' hnonneg hnonneg'
    hU
  obtain ⟨δ, hδ, N, hN⟩ := exists_velocity_decay_composite H K d hπ hπ' hinv hinv' hone hone'
    hnonneg hnonneg' hU
  obtain ⟨S, U, hSU⟩ :=
    exists_jets_decay_of_velocity_le (e := e) (isConnection_rep d a) B hδ N
  obtain ⟨C₁, hC₁⟩ := exists_jets_le_of_moved H.smooth_frame (R₀ := 1)
    (fun t ht => H.frame_left t (by linarith)) (fun t ht => H.frame_right t (by linarith)) S U
    (Real.exp (δ / 12 * 2))
  obtain ⟨C₂, hC₂⟩ := exists_jets_le_of_moved (isSmoothFamily_reversedFrame K) (R₀ := 1)
    (fun t ht => K.frame_left t (by linarith)) (fun t ht => K.frame_right t (by linarith)) S U
    (Real.exp (δ / 12 * 2))
  refine ⟨δ / 12, by positivity, fun j w => max (C₁ j w) (C₂ j w), ?_⟩
  filter_upwards [hB, hN, eventually_ge_atTop (4 : ℝ), hU] with
    T hb hn hT hs₀ F hl hr u hu j w t i x
  obtain ⟨g, hg, hsol, -⟩ := hs₀ F hl hr u hu
  have hF : IsSmoothFramePath e F :=
    isSmoothFramePath_of_smooth (isSmoothFamily_compositeFrame H K hl hr (by linarith))
  set D := fixedComponents e F u
  have hD : IsSmoothPath D := isSmoothPath_fixedComponents hF hsol.2.1
  have hstart : ∀ v k y, Tendsto (fun s => e.iteratedDeriv v (D s k) y) atBot
      (𝓝 (e.iteratedDeriv v (d.rep a k) y)) := fun v k y =>
    (tendsto_iteratedDeriv_of_isExpSmall (fun s k => (hsol.1 s k).1) (isConnection_rep d a)
      (S := Iic 0) (s := id) (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hsol.2.2.2.1 v k y).congr'
      ((eventually_le_atBot (-T - 1)).mono fun s hs => by
        simp only [id_eq, D, fixedComponents_composite_outer H K hl hr u
          (show T + 1 ≤ |s| by rw [abs_of_neg (by linarith)]; linarith)])
  have hj := fun s k y => hSU D hD (fun r => isConnection_fixedComponents hsol.1 r) hstart
    (hb F hl hr u hu) (-T) T (by linarith)
    (fun s k y => by simpa only [sub_neg_eq_add] using hn F hl hr u hu s k y) s k y
  simp only [sub_neg_eq_add] at hj
  set δ' := δ / 12
  have hδ' : 0 < δ' := by positivity
  set E := Real.exp (-δ' * |t + T|) + Real.exp (-δ' * |t - T|)
  have hE : 0 ≤ E := by positivity
  have he1 : ∀ r : ℝ, Real.exp (-δ' * |r|) ≤ 1 := fun r =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg r))
  have hE2 : E ≤ 2 := by linarith [he1 (t + T), he1 (t - T)]
  have hmid : ∀ r : ℝ, |r| ≤ 1 + 1 → Real.exp (-δ' * |r|) ≤ E →
      1 ≤ Real.exp (δ' * 2) * E := fun r hr' hrE =>
    le_trans (by rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith))
      (mul_le_mul_of_nonneg_left hrE (Real.exp_pos _).le)
  rcases le_or_gt t 0 with ht | ht
  · refine (hC₁ u D T t E hD ?_ hE hE2
      (fun h => hmid _ h (le_add_of_nonneg_right (Real.exp_pos _).le))
      (fun k v k' y => (hj t k' y).1 k v) (fun v k' y => (hj t k' y).2 v) j w i x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
    filter_upwards [eventually_lt_nhds (show t < T - 1 by linarith)] with r hr'
    rw [show D r = _ from fixedComponents_composite_left H K (by linarith) hl hr u (by linarith),
      fixedComponents_symm, add_neg_cancel_right]
  · refine (hC₂ u D (-T) t E hD ?_ hE hE2
      (fun h => hmid _ h (by
        rw [← sub_eq_add_neg]
        exact le_add_of_nonneg_left (Real.exp_pos _).le))
      (fun k v k' y => (hj t k' y).1 k v) (fun v k' y => (hj t k' y).2 v) j w i x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
    filter_upwards [eventually_gt_nhds (show 1 - T < t by linarith)] with r hr'
    have hFr : F r = K.frame (r + -T) := by
      rw [← sub_eq_add_neg]
      rcases le_total 0 r with h | h
      · exact hr r h
      · rw [hl r h, H.frame_right _ (by linarith), K.frame_left _ (by linarith)]
    rw [show D r = matForm ((F r).transition e) (u r) from rfl, pathMatrix, hFr,
      matForm_transition_symm]

omit hU in
/-- **The rigid solutions of long composites decay away from the two interpolations** with all
derivatives: the decay asked for by `eventually_rigidMap_composite`. -/
theorem exists_decay_composite
    (hrigid : ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          (∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0) →
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0) :
    ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ j w t i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)) :=
  exists_decay_composite_of_value_nonpos H K d hπ hπ' hinv hinv' hone hone' hnonneg hnonneg'
    (U := fun T F => rigidSolutions F (concatGradient H K T) d a z)
    (hrigid.mono fun _ h F hl hr u ⟨g, hg, hsol, hker⟩ => ⟨g, hg, hsol, h F hl hr g hg u hsol hker⟩)

end FarTopology.InstantonClosed

end
